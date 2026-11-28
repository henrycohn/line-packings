module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.Bounds

/-! # Gram checks for row 11663 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram49_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_7_gram95_run0 : Option (Grid 12) := box11663_7_gram95_run0Rows.map Grid.ofRows
private theorem box11663_7_gram95_run0_eq : (box11663_7_gram49_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_7_gram95_run0 := by decide +kernel

private theorem box11663_7_gram95_run : box11663_7_gram49_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_7_gram95_run0 :=
  box11663_7_gram95_run0_eq

private def box11663_7_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram95_run0 0 0 3 11 (67545793703079) false).map Grid.toRows)
private def box11663_7_gram95_left : Option (Grid 12) := box11663_7_gram95_leftRows.map Grid.ofRows
private theorem box11663_7_gram95_left_eq : splitChild? row11663Orientation.signs box11663_7_gram95_run0 0 0 3 11 (67545793703079) false = box11663_7_gram95_left := by decide +kernel

private def box11663_7_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram95_run0 0 0 3 11 (67545793703079) true).map Grid.toRows)
private def box11663_7_gram95_right : Option (Grid 12) := box11663_7_gram95_rightRows.map Grid.ofRows
private theorem box11663_7_gram95_right_eq : splitChild? row11663Orientation.signs box11663_7_gram95_run0 0 0 3 11 (67545793703079) true = box11663_7_gram95_right := by decide +kernel

private def box11663_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram95_left.bind (run row11663Orientation.signs 18 0x632032b660b3b0636032b230b32032b6b0636032b230b3203210b0636032213032b6b230))).map Grid.toRows)
private def box11663_7_gram96_run0 : Option (Grid 12) := box11663_7_gram96_run0Rows.map Grid.ofRows
private theorem box11663_7_gram96_run0_eq : (box11663_7_gram95_left.bind (run row11663Orientation.signs 18 0x632032b660b3b0636032b230b32032b6b0636032b230b3203210b0636032213032b6b230)) = box11663_7_gram96_run0 := by decide +kernel

private theorem box11663_7_gram96_run : box11663_7_gram95_left.bind (run row11663Orientation.signs 18 0x632032b660b3b0636032b230b32032b6b0636032b230b3203210b0636032213032b6b230) = box11663_7_gram96_run0 :=
  box11663_7_gram96_run0_eq

def box11663_7_gram96 : Tree 12 := .close 18 0x632032b660b3b0636032b230b32032b6b0636032b230b3203210b0636032213032b6b230
private theorem box11663_7_gram96_checked : box11663_7_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram95_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram96_run (by decide +kernel)

private theorem box11663_7_gram97_run : box11663_7_gram95_right.bind (run row11663Orientation.signs 0 0x0) = box11663_7_gram95_right :=
  run_from_zero row11663Orientation.signs 0 box11663_7_gram95_right

private def box11663_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram95_right 0 0 8 11 (-67545793703079) false).map Grid.toRows)
private def box11663_7_gram97_left : Option (Grid 12) := box11663_7_gram97_leftRows.map Grid.ofRows
private theorem box11663_7_gram97_left_eq : splitChild? row11663Orientation.signs box11663_7_gram95_right 0 0 8 11 (-67545793703079) false = box11663_7_gram97_left := by decide +kernel

private def box11663_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram95_right 0 0 8 11 (-67545793703079) true).map Grid.toRows)
private def box11663_7_gram97_right : Option (Grid 12) := box11663_7_gram97_rightRows.map Grid.ofRows
private theorem box11663_7_gram97_right_eq : splitChild? row11663Orientation.signs box11663_7_gram95_right 0 0 8 11 (-67545793703079) true = box11663_7_gram97_right := by decide +kernel

private def box11663_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram97_left.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_7_gram98_run0 : Option (Grid 12) := box11663_7_gram98_run0Rows.map Grid.ofRows
private theorem box11663_7_gram98_run0_eq : (box11663_7_gram97_left.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_7_gram98_run0 := by decide +kernel

private theorem box11663_7_gram98_run : box11663_7_gram97_left.bind (run row11663Orientation.signs 1 0x82b6) = box11663_7_gram98_run0 :=
  box11663_7_gram98_run0_eq

private def box11663_7_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram98_run0 0 0 0 11 (169868133004790) false).map Grid.toRows)
private def box11663_7_gram98_left : Option (Grid 12) := box11663_7_gram98_leftRows.map Grid.ofRows
private theorem box11663_7_gram98_left_eq : splitChild? row11663Orientation.signs box11663_7_gram98_run0 0 0 0 11 (169868133004790) false = box11663_7_gram98_left := by decide +kernel

private def box11663_7_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram98_run0 0 0 0 11 (169868133004790) true).map Grid.toRows)
private def box11663_7_gram98_right : Option (Grid 12) := box11663_7_gram98_rightRows.map Grid.ofRows
private theorem box11663_7_gram98_right_eq : splitChild? row11663Orientation.signs box11663_7_gram98_run0 0 0 0 11 (169868133004790) true = box11663_7_gram98_right := by decide +kernel

private def box11663_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram98_left.bind (run row11663Orientation.signs 4 0xb26332b0b26332b0))).map Grid.toRows)
private def box11663_7_gram99_run0 : Option (Grid 12) := box11663_7_gram99_run0Rows.map Grid.ofRows
private theorem box11663_7_gram99_run0_eq : (box11663_7_gram98_left.bind (run row11663Orientation.signs 4 0xb26332b0b26332b0)) = box11663_7_gram99_run0 := by decide +kernel

private theorem box11663_7_gram99_run : box11663_7_gram98_left.bind (run row11663Orientation.signs 4 0xb26332b0b26332b0) = box11663_7_gram99_run0 :=
  box11663_7_gram99_run0_eq

private def box11663_7_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram99_run0 0 0 3 11 (90745389818228) false).map Grid.toRows)
private def box11663_7_gram99_left : Option (Grid 12) := box11663_7_gram99_leftRows.map Grid.ofRows
private theorem box11663_7_gram99_left_eq : splitChild? row11663Orientation.signs box11663_7_gram99_run0 0 0 3 11 (90745389818228) false = box11663_7_gram99_left := by decide +kernel

private def box11663_7_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram99_run0 0 0 3 11 (90745389818228) true).map Grid.toRows)
private def box11663_7_gram99_right : Option (Grid 12) := box11663_7_gram99_rightRows.map Grid.ofRows
private theorem box11663_7_gram99_right_eq : splitChild? row11663Orientation.signs box11663_7_gram99_run0 0 0 3 11 (90745389818228) true = box11663_7_gram99_right := by decide +kernel

private def box11663_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram99_left.bind (run row11663Orientation.signs 28 0xb283b8628231b2302130321082b62183b263b2302130321082b621838172873272b032b0b280b2307230213082b687b370b3b26332b0b230))).map Grid.toRows)
private def box11663_7_gram100_run0 : Option (Grid 12) := box11663_7_gram100_run0Rows.map Grid.ofRows
private theorem box11663_7_gram100_run0_eq : (box11663_7_gram99_left.bind (run row11663Orientation.signs 28 0xb283b8628231b2302130321082b62183b263b2302130321082b621838172873272b032b0b280b2307230213082b687b370b3b26332b0b230)) = box11663_7_gram100_run0 := by decide +kernel

private theorem box11663_7_gram100_run : box11663_7_gram99_left.bind (run row11663Orientation.signs 28 0xb283b8628231b2302130321082b62183b263b2302130321082b621838172873272b032b0b280b2307230213082b687b370b3b26332b0b230) = box11663_7_gram100_run0 :=
  box11663_7_gram100_run0_eq

def box11663_7_gram100 : Tree 12 := .close 28 0xb283b8628231b2302130321082b62183b263b2302130321082b621838172873272b032b0b280b2307230213082b687b370b3b26332b0b230
private theorem box11663_7_gram100_checked : box11663_7_gram100.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram99_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram100_run (by decide +kernel)

private def box11663_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram99_right.bind (run row11663Orientation.signs 6 0xb26332b081b3b26332b0b130))).map Grid.toRows)
private def box11663_7_gram101_run0 : Option (Grid 12) := box11663_7_gram101_run0Rows.map Grid.ofRows
private theorem box11663_7_gram101_run0_eq : (box11663_7_gram99_right.bind (run row11663Orientation.signs 6 0xb26332b081b3b26332b0b130)) = box11663_7_gram101_run0 := by decide +kernel

private theorem box11663_7_gram101_run : box11663_7_gram99_right.bind (run row11663Orientation.signs 6 0xb26332b081b3b26332b0b130) = box11663_7_gram101_run0 :=
  box11663_7_gram101_run0_eq

private def box11663_7_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram101_run0 0 0 8 11 (-90745389818229) false).map Grid.toRows)
private def box11663_7_gram101_left : Option (Grid 12) := box11663_7_gram101_leftRows.map Grid.ofRows
private theorem box11663_7_gram101_left_eq : splitChild? row11663Orientation.signs box11663_7_gram101_run0 0 0 8 11 (-90745389818229) false = box11663_7_gram101_left := by decide +kernel

private def box11663_7_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram101_run0 0 0 8 11 (-90745389818229) true).map Grid.toRows)
private def box11663_7_gram101_right : Option (Grid 12) := box11663_7_gram101_rightRows.map Grid.ofRows
private theorem box11663_7_gram101_right_eq : splitChild? row11663Orientation.signs box11663_7_gram101_run0 0 0 8 11 (-90745389818229) true = box11663_7_gram101_right := by decide +kernel

private def box11663_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram101_left.bind (run row11663Orientation.signs 14 0x31828132823121303210218321303210218332b0213082b6b26332b0))).map Grid.toRows)
private def box11663_7_gram102_run0 : Option (Grid 12) := box11663_7_gram102_run0Rows.map Grid.ofRows
private theorem box11663_7_gram102_run0_eq : (box11663_7_gram101_left.bind (run row11663Orientation.signs 14 0x31828132823121303210218321303210218332b0213082b6b26332b0)) = box11663_7_gram102_run0 := by decide +kernel

private theorem box11663_7_gram102_run : box11663_7_gram101_left.bind (run row11663Orientation.signs 14 0x31828132823121303210218321303210218332b0213082b6b26332b0) = box11663_7_gram102_run0 :=
  box11663_7_gram102_run0_eq

def box11663_7_gram102 : Tree 12 := .close 14 0x31828132823121303210218321303210218332b0213082b6b26332b0
private theorem box11663_7_gram102_checked : box11663_7_gram102.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram101_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram102_run (by decide +kernel)

private def box11663_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram101_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8))).map Grid.toRows)
private def box11663_7_gram103_run0 : Option (Grid 12) := box11663_7_gram103_run0Rows.map Grid.ofRows
private theorem box11663_7_gram103_run0_eq : (box11663_7_gram101_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8)) = box11663_7_gram103_run0 := by decide +kernel

private theorem box11663_7_gram103_run : box11663_7_gram101_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8) = box11663_7_gram103_run0 :=
  box11663_7_gram103_run0_eq

private def box11663_7_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram103_run0 0 0 0 11 (151430514310197) false).map Grid.toRows)
private def box11663_7_gram103_left : Option (Grid 12) := box11663_7_gram103_leftRows.map Grid.ofRows
private theorem box11663_7_gram103_left_eq : splitChild? row11663Orientation.signs box11663_7_gram103_run0 0 0 0 11 (151430514310197) false = box11663_7_gram103_left := by decide +kernel

private def box11663_7_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram103_run0 0 0 0 11 (151430514310197) true).map Grid.toRows)
private def box11663_7_gram103_right : Option (Grid 12) := box11663_7_gram103_rightRows.map Grid.ofRows
private theorem box11663_7_gram103_right_eq : splitChild? row11663Orientation.signs box11663_7_gram103_run0 0 0 0 11 (151430514310197) true = box11663_7_gram103_right := by decide +kernel

private def box11663_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram103_left.bind (run row11663Orientation.signs 32 0x42a5a254a2934293a45293419321a49021304320421091b892b690b6b28642939043a392a0928132603290418231403193214321402132b0213092b860b892b690b680b6b28642a54293a283218343918231932132b0213091b860b8b28692862183a273a07391328132603282b072b032b0b2802130b286928670b382b032b0b130))).map Grid.toRows)
private def box11663_7_gram104_run0 : Option (Grid 12) := box11663_7_gram104_run0Rows.map Grid.ofRows
private theorem box11663_7_gram104_run0_eq : (box11663_7_gram103_left.bind (run row11663Orientation.signs 32 0x42a5a254a2934293a45293419321a49021304320421091b892b690b6b28642939043a392a0928132603290418231403193214321402132b0213092b860b892b690b680b6b28642a54293a283218343918231932132b0213091b860b8b28692862183a273a07391328132603282b072b032b0b2802130b286928670b382b032b0b130)) = box11663_7_gram104_run0 := by decide +kernel

private def box11663_7_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram104_run0.bind (run row11663Orientation.signs 32 0x42a5a254a2934293a45293419321a49021304320421091b892b690b6b28642939043a392a0928132603290418231403193214321402132b0213092b860b892b690b6))).map Grid.toRows)
private def box11663_7_gram104_run32 : Option (Grid 12) := box11663_7_gram104_run32Rows.map Grid.ofRows
private theorem box11663_7_gram104_run32_eq : (box11663_7_gram104_run0.bind (run row11663Orientation.signs 32 0x42a5a254a2934293a45293419321a49021304320421091b892b690b6b28642939043a392a0928132603290418231403193214321402132b0213092b860b892b690b6)) = box11663_7_gram104_run32 := by decide +kernel

private def box11663_7_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram104_run32.bind (run row11663Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11663_7_gram104_run64 : Option (Grid 12) := box11663_7_gram104_run64Rows.map Grid.ofRows
private theorem box11663_7_gram104_run64_eq : (box11663_7_gram104_run32.bind (run row11663Orientation.signs 1 0x42a5)) = box11663_7_gram104_run64 := by decide +kernel

private theorem box11663_7_gram104_run : box11663_7_gram103_left.bind (run row11663Orientation.signs 65 0x42a5a254a2934293a45293419321a49021304320421091b892b690b6b28642939043a392a0928132603290418231403193214321402132b0213092b860b892b690b680b6b28642a54293a283218343918231932132b0213091b860b8b28692862183a273a07391328132603282b072b032b0b2802130b286928670b382b032b0b130) = box11663_7_gram104_run64 :=
  run_from_eq row11663Orientation.signs 32 33 0x42a5a254a2934293a45293419321a49021304320421091b892b690b6b28642939043a392a0928132603290418231403193214321402132b0213092b860b892b690b680b6b28642a54293a283218343918231932132b0213091b860b8b28692862183a273a07391328132603282b072b032b0b2802130b286928670b382b032b0b130 box11663_7_gram104_run0_eq (run_from_eq row11663Orientation.signs 32 1 0x42a5a254a2934293a45293419321a49021304320421091b892b690b6b28642939043a392a0928132603290418231403193214321402132b0213092b860b892b690b6 box11663_7_gram104_run32_eq (box11663_7_gram104_run64_eq))

def box11663_7_gram104 : Tree 12 := .close 65 0x42a5a254a2934293a45293419321a49021304320421091b892b690b6b28642939043a392a0928132603290418231403193214321402132b0213092b860b892b690b680b6b28642a54293a283218343918231932132b0213091b860b8b28692862183a273a07391328132603282b072b032b0b2802130b286928670b382b032b0b130
private theorem box11663_7_gram104_checked : box11663_7_gram104.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram103_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram104_run (by decide +kernel)

private def box11663_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram103_right.bind (run row11663Orientation.signs 8 0xb08680b260b2b08282b0b28082b6b230))).map Grid.toRows)
private def box11663_7_gram105_run0 : Option (Grid 12) := box11663_7_gram105_run0Rows.map Grid.ofRows
private theorem box11663_7_gram105_run0_eq : (box11663_7_gram103_right.bind (run row11663Orientation.signs 8 0xb08680b260b2b08282b0b28082b6b230)) = box11663_7_gram105_run0 := by decide +kernel

private theorem box11663_7_gram105_run : box11663_7_gram103_right.bind (run row11663Orientation.signs 8 0xb08680b260b2b08282b0b28082b6b230) = box11663_7_gram105_run0 :=
  box11663_7_gram105_run0_eq

def box11663_7_gram105 : Tree 12 := .close 8 0xb08680b260b2b08282b0b28082b6b230
private theorem box11663_7_gram105_checked : box11663_7_gram105.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram103_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram105_run (by decide +kernel)

def box11663_7_gram103 : Tree 12 := .split 3 0x96b8a3b893b8 0 11 (151430514310197) box11663_7_gram104 box11663_7_gram105
private theorem box11663_7_gram103_checked : box11663_7_gram103.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram101_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram103_run box11663_7_gram103_left_eq box11663_7_gram103_right_eq box11663_7_gram104_checked box11663_7_gram105_checked

def box11663_7_gram101 : Tree 12 := .split 6 0xb26332b081b3b26332b0b130 8 11 (-90745389818229) box11663_7_gram102 box11663_7_gram103
private theorem box11663_7_gram101_checked : box11663_7_gram101.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram99_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram101_run box11663_7_gram101_left_eq box11663_7_gram101_right_eq box11663_7_gram102_checked box11663_7_gram103_checked

def box11663_7_gram99 : Tree 12 := .split 4 0xb26332b0b26332b0 3 11 (90745389818228) box11663_7_gram100 box11663_7_gram101
private theorem box11663_7_gram99_checked : box11663_7_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram98_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram99_run box11663_7_gram99_left_eq box11663_7_gram99_right_eq box11663_7_gram100_checked box11663_7_gram101_checked

private def box11663_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram98_right.bind (run row11663Orientation.signs 2 0x32b0b230))).map Grid.toRows)
private def box11663_7_gram106_run0 : Option (Grid 12) := box11663_7_gram106_run0Rows.map Grid.ofRows
private theorem box11663_7_gram106_run0_eq : (box11663_7_gram98_right.bind (run row11663Orientation.signs 2 0x32b0b230)) = box11663_7_gram106_run0 := by decide +kernel

private theorem box11663_7_gram106_run : box11663_7_gram98_right.bind (run row11663Orientation.signs 2 0x32b0b230) = box11663_7_gram106_run0 :=
  box11663_7_gram106_run0_eq

private def box11663_7_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram106_run0 0 0 3 11 (90745389818228) false).map Grid.toRows)
private def box11663_7_gram106_left : Option (Grid 12) := box11663_7_gram106_leftRows.map Grid.ofRows
private theorem box11663_7_gram106_left_eq : splitChild? row11663Orientation.signs box11663_7_gram106_run0 0 0 3 11 (90745389818228) false = box11663_7_gram106_left := by decide +kernel

private def box11663_7_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram106_run0 0 0 3 11 (90745389818228) true).map Grid.toRows)
private def box11663_7_gram106_right : Option (Grid 12) := box11663_7_gram106_rightRows.map Grid.ofRows
private theorem box11663_7_gram106_right_eq : splitChild? row11663Orientation.signs box11663_7_gram106_run0 0 0 3 11 (90745389818228) true = box11663_7_gram106_right := by decide +kernel

private def box11663_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram106_left.bind (run row11663Orientation.signs 5 0x632032b660b3b263b230))).map Grid.toRows)
private def box11663_7_gram107_run0 : Option (Grid 12) := box11663_7_gram107_run0Rows.map Grid.ofRows
private theorem box11663_7_gram107_run0_eq : (box11663_7_gram106_left.bind (run row11663Orientation.signs 5 0x632032b660b3b263b230)) = box11663_7_gram107_run0 := by decide +kernel

private theorem box11663_7_gram107_run : box11663_7_gram106_left.bind (run row11663Orientation.signs 5 0x632032b660b3b263b230) = box11663_7_gram107_run0 :=
  box11663_7_gram107_run0_eq

def box11663_7_gram107 : Tree 12 := .close 5 0x632032b660b3b263b230
private theorem box11663_7_gram107_checked : box11663_7_gram107.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram106_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram107_run (by decide +kernel)

private def box11663_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram106_right.bind (run row11663Orientation.signs 1 0xb130))).map Grid.toRows)
private def box11663_7_gram108_run0 : Option (Grid 12) := box11663_7_gram108_run0Rows.map Grid.ofRows
private theorem box11663_7_gram108_run0_eq : (box11663_7_gram106_right.bind (run row11663Orientation.signs 1 0xb130)) = box11663_7_gram108_run0 := by decide +kernel

private theorem box11663_7_gram108_run : box11663_7_gram106_right.bind (run row11663Orientation.signs 1 0xb130) = box11663_7_gram108_run0 :=
  box11663_7_gram108_run0_eq

private def box11663_7_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram108_run0 0 0 8 11 (-90745389818229) false).map Grid.toRows)
private def box11663_7_gram108_left : Option (Grid 12) := box11663_7_gram108_leftRows.map Grid.ofRows
private theorem box11663_7_gram108_left_eq : splitChild? row11663Orientation.signs box11663_7_gram108_run0 0 0 8 11 (-90745389818229) false = box11663_7_gram108_left := by decide +kernel

private def box11663_7_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram108_run0 0 0 8 11 (-90745389818229) true).map Grid.toRows)
private def box11663_7_gram108_right : Option (Grid 12) := box11663_7_gram108_rightRows.map Grid.ofRows
private theorem box11663_7_gram108_right_eq : splitChild? row11663Orientation.signs box11663_7_gram108_run0 0 0 8 11 (-90745389818229) true = box11663_7_gram108_right := by decide +kernel

private def box11663_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram108_left.bind (run row11663Orientation.signs 9 0x823121303210218332b0b230213082b681b3))).map Grid.toRows)
private def box11663_7_gram109_run0 : Option (Grid 12) := box11663_7_gram109_run0Rows.map Grid.ofRows
private theorem box11663_7_gram109_run0_eq : (box11663_7_gram108_left.bind (run row11663Orientation.signs 9 0x823121303210218332b0b230213082b681b3)) = box11663_7_gram109_run0 := by decide +kernel

private theorem box11663_7_gram109_run : box11663_7_gram108_left.bind (run row11663Orientation.signs 9 0x823121303210218332b0b230213082b681b3) = box11663_7_gram109_run0 :=
  box11663_7_gram109_run0_eq

def box11663_7_gram109 : Tree 12 := .close 9 0x823121303210218332b0b230213082b681b3
private theorem box11663_7_gram109_checked : box11663_7_gram109.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram108_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram109_run (by decide +kernel)

private def box11663_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram108_right.bind (run row11663Orientation.signs 12 0xb230213082b6b26332b072b6b26332b0b230b26332b0b230))).map Grid.toRows)
private def box11663_7_gram110_run0 : Option (Grid 12) := box11663_7_gram110_run0Rows.map Grid.ofRows
private theorem box11663_7_gram110_run0_eq : (box11663_7_gram108_right.bind (run row11663Orientation.signs 12 0xb230213082b6b26332b072b6b26332b0b230b26332b0b230)) = box11663_7_gram110_run0 := by decide +kernel

private theorem box11663_7_gram110_run : box11663_7_gram108_right.bind (run row11663Orientation.signs 12 0xb230213082b6b26332b072b6b26332b0b230b26332b0b230) = box11663_7_gram110_run0 :=
  box11663_7_gram110_run0_eq

private def box11663_7_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram110_run0 0 0 0 11 (188305751699383) false).map Grid.toRows)
private def box11663_7_gram110_left : Option (Grid 12) := box11663_7_gram110_leftRows.map Grid.ofRows
private theorem box11663_7_gram110_left_eq : splitChild? row11663Orientation.signs box11663_7_gram110_run0 0 0 0 11 (188305751699383) false = box11663_7_gram110_left := by decide +kernel

private def box11663_7_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram110_run0 0 0 0 11 (188305751699383) true).map Grid.toRows)
private def box11663_7_gram110_right : Option (Grid 12) := box11663_7_gram110_rightRows.map Grid.ofRows
private theorem box11663_7_gram110_right_eq : splitChild? row11663Orientation.signs box11663_7_gram110_run0 0 0 0 11 (188305751699383) true = box11663_7_gram110_right := by decide +kernel

private def box11663_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram110_left.bind (run row11663Orientation.signs 1 0xb280))).map Grid.toRows)
private def box11663_7_gram111_run0 : Option (Grid 12) := box11663_7_gram111_run0Rows.map Grid.ofRows
private theorem box11663_7_gram111_run0_eq : (box11663_7_gram110_left.bind (run row11663Orientation.signs 1 0xb280)) = box11663_7_gram111_run0 := by decide +kernel

private theorem box11663_7_gram111_run : box11663_7_gram110_left.bind (run row11663Orientation.signs 1 0xb280) = box11663_7_gram111_run0 :=
  box11663_7_gram111_run0_eq

def box11663_7_gram111 : Tree 12 := .close 1 0xb280
private theorem box11663_7_gram111_checked : box11663_7_gram111.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram110_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram111_run (by decide +kernel)

private def box11663_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram110_right.bind (run row11663Orientation.signs 11 0x321032b7218782b672b6873272b172b032b0b280b230))).map Grid.toRows)
private def box11663_7_gram112_run0 : Option (Grid 12) := box11663_7_gram112_run0Rows.map Grid.ofRows
private theorem box11663_7_gram112_run0_eq : (box11663_7_gram110_right.bind (run row11663Orientation.signs 11 0x321032b7218782b672b6873272b172b032b0b280b230)) = box11663_7_gram112_run0 := by decide +kernel

private theorem box11663_7_gram112_run : box11663_7_gram110_right.bind (run row11663Orientation.signs 11 0x321032b7218782b672b6873272b172b032b0b280b230) = box11663_7_gram112_run0 :=
  box11663_7_gram112_run0_eq

def box11663_7_gram112 : Tree 12 := .close 11 0x321032b7218782b672b6873272b172b032b0b280b230
private theorem box11663_7_gram112_checked : box11663_7_gram112.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram110_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram112_run (by decide +kernel)

def box11663_7_gram110 : Tree 12 := .split 12 0xb230213082b6b26332b072b6b26332b0b230b26332b0b230 0 11 (188305751699383) box11663_7_gram111 box11663_7_gram112
private theorem box11663_7_gram110_checked : box11663_7_gram110.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram108_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram110_run box11663_7_gram110_left_eq box11663_7_gram110_right_eq box11663_7_gram111_checked box11663_7_gram112_checked

def box11663_7_gram108 : Tree 12 := .split 1 0xb130 8 11 (-90745389818229) box11663_7_gram109 box11663_7_gram110
private theorem box11663_7_gram108_checked : box11663_7_gram108.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram106_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram108_run box11663_7_gram108_left_eq box11663_7_gram108_right_eq box11663_7_gram109_checked box11663_7_gram110_checked

def box11663_7_gram106 : Tree 12 := .split 2 0x32b0b230 3 11 (90745389818228) box11663_7_gram107 box11663_7_gram108
private theorem box11663_7_gram106_checked : box11663_7_gram106.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram98_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram106_run box11663_7_gram106_left_eq box11663_7_gram106_right_eq box11663_7_gram107_checked box11663_7_gram108_checked

def box11663_7_gram98 : Tree 12 := .split 1 0x82b6 0 11 (169868133004790) box11663_7_gram99 box11663_7_gram106
private theorem box11663_7_gram98_checked : box11663_7_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram97_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram98_run box11663_7_gram98_left_eq box11663_7_gram98_right_eq box11663_7_gram99_checked box11663_7_gram106_checked

private def box11663_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram97_right.bind (run row11663Orientation.signs 9 0x63b8b89696b8b89696b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_7_gram113_run0 : Option (Grid 12) := box11663_7_gram113_run0Rows.map Grid.ofRows
private theorem box11663_7_gram113_run0_eq : (box11663_7_gram97_right.bind (run row11663Orientation.signs 9 0x63b8b89696b8b89696b8b89696b8b89696b8)) = box11663_7_gram113_run0 := by decide +kernel

private theorem box11663_7_gram113_run : box11663_7_gram97_right.bind (run row11663Orientation.signs 9 0x63b8b89696b8b89696b8b89696b8b89696b8) = box11663_7_gram113_run0 :=
  box11663_7_gram113_run0_eq

private def box11663_7_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram113_run0 0 0 0 11 (169116062399745) false).map Grid.toRows)
private def box11663_7_gram113_left : Option (Grid 12) := box11663_7_gram113_leftRows.map Grid.ofRows
private theorem box11663_7_gram113_left_eq : splitChild? row11663Orientation.signs box11663_7_gram113_run0 0 0 0 11 (169116062399745) false = box11663_7_gram113_left := by decide +kernel

private def box11663_7_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram113_run0 0 0 0 11 (169116062399745) true).map Grid.toRows)
private def box11663_7_gram113_right : Option (Grid 12) := box11663_7_gram113_rightRows.map Grid.ofRows
private theorem box11663_7_gram113_right_eq : splitChild? row11663Orientation.signs box11663_7_gram113_run0 0 0 0 11 (169116062399745) true = box11663_7_gram113_right := by decide +kernel

private def box11663_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram113_left.bind (run row11663Orientation.signs 16 0x93b692b682b6b896b28096b882b680b6b896603232b0b26096b860b860b36032))).map Grid.toRows)
private def box11663_7_gram114_run0 : Option (Grid 12) := box11663_7_gram114_run0Rows.map Grid.ofRows
private theorem box11663_7_gram114_run0_eq : (box11663_7_gram113_left.bind (run row11663Orientation.signs 16 0x93b692b682b6b896b28096b882b680b6b896603232b0b26096b860b860b36032)) = box11663_7_gram114_run0 := by decide +kernel

private theorem box11663_7_gram114_run : box11663_7_gram113_left.bind (run row11663Orientation.signs 16 0x93b692b682b6b896b28096b882b680b6b896603232b0b26096b860b860b36032) = box11663_7_gram114_run0 :=
  box11663_7_gram114_run0_eq

private def box11663_7_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram114_run0 0 0 3 11 (90745389818228) false).map Grid.toRows)
private def box11663_7_gram114_left : Option (Grid 12) := box11663_7_gram114_leftRows.map Grid.ofRows
private theorem box11663_7_gram114_left_eq : splitChild? row11663Orientation.signs box11663_7_gram114_run0 0 0 3 11 (90745389818228) false = box11663_7_gram114_left := by decide +kernel

private def box11663_7_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram114_run0 0 0 3 11 (90745389818228) true).map Grid.toRows)
private def box11663_7_gram114_right : Option (Grid 12) := box11663_7_gram114_rightRows.map Grid.ofRows
private theorem box11663_7_gram114_right_eq : splitChild? row11663Orientation.signs box11663_7_gram114_run0 0 0 3 11 (90745389818228) true = box11663_7_gram114_right := by decide +kernel

private def box11663_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram114_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_7_gram115_run0 : Option (Grid 12) := box11663_7_gram115_run0Rows.map Grid.ofRows
private theorem box11663_7_gram115_run0_eq : (box11663_7_gram114_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_7_gram115_run0 := by decide +kernel

private theorem box11663_7_gram115_run : box11663_7_gram114_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_7_gram115_run0 :=
  box11663_7_gram115_run0_eq

def box11663_7_gram115 : Tree 12 := .close 1 0xb083
private theorem box11663_7_gram115_checked : box11663_7_gram115.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram114_left = true :=
  Tree.checkToFrom_close_eq box11663_7_gram115_run (by decide +kernel)

private def box11663_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram114_right.bind (run row11663Orientation.signs 10 0x20988296906392319130213093b863b890b632b0))).map Grid.toRows)
private def box11663_7_gram116_run0 : Option (Grid 12) := box11663_7_gram116_run0Rows.map Grid.ofRows
private theorem box11663_7_gram116_run0_eq : (box11663_7_gram114_right.bind (run row11663Orientation.signs 10 0x20988296906392319130213093b863b890b632b0)) = box11663_7_gram116_run0 := by decide +kernel

private theorem box11663_7_gram116_run : box11663_7_gram114_right.bind (run row11663Orientation.signs 10 0x20988296906392319130213093b863b890b632b0) = box11663_7_gram116_run0 :=
  box11663_7_gram116_run0_eq

def box11663_7_gram116 : Tree 12 := .close 10 0x20988296906392319130213093b863b890b632b0
private theorem box11663_7_gram116_checked : box11663_7_gram116.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram114_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram116_run (by decide +kernel)

def box11663_7_gram114 : Tree 12 := .split 16 0x93b692b682b6b896b28096b882b680b6b896603232b0b26096b860b860b36032 3 11 (90745389818228) box11663_7_gram115 box11663_7_gram116
private theorem box11663_7_gram114_checked : box11663_7_gram114.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram113_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram114_run box11663_7_gram114_left_eq box11663_7_gram114_right_eq box11663_7_gram115_checked box11663_7_gram116_checked

private def box11663_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram113_right.bind (run row11663Orientation.signs 10 0x632032b882b632b660b3b263b063603232b0b230))).map Grid.toRows)
private def box11663_7_gram117_run0 : Option (Grid 12) := box11663_7_gram117_run0Rows.map Grid.ofRows
private theorem box11663_7_gram117_run0_eq : (box11663_7_gram113_right.bind (run row11663Orientation.signs 10 0x632032b882b632b660b3b263b063603232b0b230)) = box11663_7_gram117_run0 := by decide +kernel

private theorem box11663_7_gram117_run : box11663_7_gram113_right.bind (run row11663Orientation.signs 10 0x632032b882b632b660b3b263b063603232b0b230) = box11663_7_gram117_run0 :=
  box11663_7_gram117_run0_eq

def box11663_7_gram117 : Tree 12 := .close 10 0x632032b882b632b660b3b263b063603232b0b230
private theorem box11663_7_gram117_checked : box11663_7_gram117.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram113_right = true :=
  Tree.checkToFrom_close_eq box11663_7_gram117_run (by decide +kernel)

def box11663_7_gram113 : Tree 12 := .split 9 0x63b8b89696b8b89696b8b89696b8b89696b8 0 11 (169116062399745) box11663_7_gram114 box11663_7_gram117
private theorem box11663_7_gram113_checked : box11663_7_gram113.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram97_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram113_run box11663_7_gram113_left_eq box11663_7_gram113_right_eq box11663_7_gram114_checked box11663_7_gram117_checked

def box11663_7_gram97 : Tree 12 := .split 0 0x0 8 11 (-67545793703079) box11663_7_gram98 box11663_7_gram113
private theorem box11663_7_gram97_checked : box11663_7_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram95_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram97_run box11663_7_gram97_left_eq box11663_7_gram97_right_eq box11663_7_gram98_checked box11663_7_gram113_checked

def box11663_7_gram95 : Tree 12 := .split 1 0xb230 3 11 (67545793703079) box11663_7_gram96 box11663_7_gram97
theorem box11663_7_gram95_checked : box11663_7_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram95_run box11663_7_gram95_left_eq box11663_7_gram95_right_eq box11663_7_gram96_checked box11663_7_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
