module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.Bounds

/-! # Gram checks for row 11663 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram53_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_5_gram91_run0 : Option (Grid 12) := box11663_5_gram91_run0Rows.map Grid.ofRows
private theorem box11663_5_gram91_run0_eq : (box11663_5_gram53_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_5_gram91_run0 := by decide +kernel

private theorem box11663_5_gram91_run : box11663_5_gram53_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_5_gram91_run0 :=
  box11663_5_gram91_run0_eq

private def box11663_5_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram91_run0 0 0 3 11 (65738790323292) false).map Grid.toRows)
private def box11663_5_gram91_left : Option (Grid 12) := box11663_5_gram91_leftRows.map Grid.ofRows
private theorem box11663_5_gram91_left_eq : splitChild? row11663Orientation.signs box11663_5_gram91_run0 0 0 3 11 (65738790323292) false = box11663_5_gram91_left := by decide +kernel

private def box11663_5_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram91_run0 0 0 3 11 (65738790323292) true).map Grid.toRows)
private def box11663_5_gram91_right : Option (Grid 12) := box11663_5_gram91_rightRows.map Grid.ofRows
private theorem box11663_5_gram91_right_eq : splitChild? row11663Orientation.signs box11663_5_gram91_run0 0 0 3 11 (65738790323292) true = box11663_5_gram91_right := by decide +kernel

private def box11663_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram91_left.bind (run row11663Orientation.signs 9 0x632032b660b3b0636032b230b32032b6b230))).map Grid.toRows)
private def box11663_5_gram92_run0 : Option (Grid 12) := box11663_5_gram92_run0Rows.map Grid.ofRows
private theorem box11663_5_gram92_run0_eq : (box11663_5_gram91_left.bind (run row11663Orientation.signs 9 0x632032b660b3b0636032b230b32032b6b230)) = box11663_5_gram92_run0 := by decide +kernel

private theorem box11663_5_gram92_run : box11663_5_gram91_left.bind (run row11663Orientation.signs 9 0x632032b660b3b0636032b230b32032b6b230) = box11663_5_gram92_run0 :=
  box11663_5_gram92_run0_eq

def box11663_5_gram92 : Tree 12 := .close 9 0x632032b660b3b0636032b230b32032b6b230
private theorem box11663_5_gram92_checked : box11663_5_gram92.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram91_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram92_run (by decide +kernel)

private theorem box11663_5_gram93_run : box11663_5_gram91_right.bind (run row11663Orientation.signs 0 0x0) = box11663_5_gram91_right :=
  run_from_zero row11663Orientation.signs 0 box11663_5_gram91_right

private def box11663_5_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram91_right 0 0 8 11 (-65738790323292) false).map Grid.toRows)
private def box11663_5_gram93_left : Option (Grid 12) := box11663_5_gram93_leftRows.map Grid.ofRows
private theorem box11663_5_gram93_left_eq : splitChild? row11663Orientation.signs box11663_5_gram91_right 0 0 8 11 (-65738790323292) false = box11663_5_gram93_left := by decide +kernel

private def box11663_5_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram91_right 0 0 8 11 (-65738790323292) true).map Grid.toRows)
private def box11663_5_gram93_right : Option (Grid 12) := box11663_5_gram93_rightRows.map Grid.ofRows
private theorem box11663_5_gram93_right_eq : splitChild? row11663Orientation.signs box11663_5_gram91_right 0 0 8 11 (-65738790323292) true = box11663_5_gram93_right := by decide +kernel

private def box11663_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram93_left.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_5_gram94_run0 : Option (Grid 12) := box11663_5_gram94_run0Rows.map Grid.ofRows
private theorem box11663_5_gram94_run0_eq : (box11663_5_gram93_left.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_5_gram94_run0 := by decide +kernel

private theorem box11663_5_gram94_run : box11663_5_gram93_left.bind (run row11663Orientation.signs 1 0x82b6) = box11663_5_gram94_run0 :=
  box11663_5_gram94_run0_eq

private def box11663_5_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram94_run0 0 0 0 11 (168389833083592) false).map Grid.toRows)
private def box11663_5_gram94_left : Option (Grid 12) := box11663_5_gram94_leftRows.map Grid.ofRows
private theorem box11663_5_gram94_left_eq : splitChild? row11663Orientation.signs box11663_5_gram94_run0 0 0 0 11 (168389833083592) false = box11663_5_gram94_left := by decide +kernel

private def box11663_5_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram94_run0 0 0 0 11 (168389833083592) true).map Grid.toRows)
private def box11663_5_gram94_right : Option (Grid 12) := box11663_5_gram94_rightRows.map Grid.ofRows
private theorem box11663_5_gram94_right_eq : splitChild? row11663Orientation.signs box11663_5_gram94_run0 0 0 0 11 (168389833083592) true = box11663_5_gram94_right := by decide +kernel

private def box11663_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram94_left.bind (run row11663Orientation.signs 6 0xb26332b0b26332b0b26332b0))).map Grid.toRows)
private def box11663_5_gram95_run0 : Option (Grid 12) := box11663_5_gram95_run0Rows.map Grid.ofRows
private theorem box11663_5_gram95_run0_eq : (box11663_5_gram94_left.bind (run row11663Orientation.signs 6 0xb26332b0b26332b0b26332b0)) = box11663_5_gram95_run0 := by decide +kernel

private theorem box11663_5_gram95_run : box11663_5_gram94_left.bind (run row11663Orientation.signs 6 0xb26332b0b26332b0b26332b0) = box11663_5_gram95_run0 :=
  box11663_5_gram95_run0_eq

private def box11663_5_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram95_run0 0 0 3 11 (89116408366095) false).map Grid.toRows)
private def box11663_5_gram95_left : Option (Grid 12) := box11663_5_gram95_leftRows.map Grid.ofRows
private theorem box11663_5_gram95_left_eq : splitChild? row11663Orientation.signs box11663_5_gram95_run0 0 0 3 11 (89116408366095) false = box11663_5_gram95_left := by decide +kernel

private def box11663_5_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram95_run0 0 0 3 11 (89116408366095) true).map Grid.toRows)
private def box11663_5_gram95_right : Option (Grid 12) := box11663_5_gram95_rightRows.map Grid.ofRows
private theorem box11663_5_gram95_right_eq : splitChild? row11663Orientation.signs box11663_5_gram95_run0 0 0 3 11 (89116408366095) true = box11663_5_gram95_right := by decide +kernel

private def box11663_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram95_left.bind (run row11663Orientation.signs 20 0xb283b8628231b230213032102183817272b032b0b280b2307230213082b687b370b3b26332b0b230))).map Grid.toRows)
private def box11663_5_gram96_run0 : Option (Grid 12) := box11663_5_gram96_run0Rows.map Grid.ofRows
private theorem box11663_5_gram96_run0_eq : (box11663_5_gram95_left.bind (run row11663Orientation.signs 20 0xb283b8628231b230213032102183817272b032b0b280b2307230213082b687b370b3b26332b0b230)) = box11663_5_gram96_run0 := by decide +kernel

private theorem box11663_5_gram96_run : box11663_5_gram95_left.bind (run row11663Orientation.signs 20 0xb283b8628231b230213032102183817272b032b0b280b2307230213082b687b370b3b26332b0b230) = box11663_5_gram96_run0 :=
  box11663_5_gram96_run0_eq

def box11663_5_gram96 : Tree 12 := .close 20 0xb283b8628231b230213032102183817272b032b0b280b2307230213082b687b370b3b26332b0b230
private theorem box11663_5_gram96_checked : box11663_5_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram95_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram96_run (by decide +kernel)

private def box11663_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram95_right.bind (run row11663Orientation.signs 3 0x81b360b3b130))).map Grid.toRows)
private def box11663_5_gram97_run0 : Option (Grid 12) := box11663_5_gram97_run0Rows.map Grid.ofRows
private theorem box11663_5_gram97_run0_eq : (box11663_5_gram95_right.bind (run row11663Orientation.signs 3 0x81b360b3b130)) = box11663_5_gram97_run0 := by decide +kernel

private theorem box11663_5_gram97_run : box11663_5_gram95_right.bind (run row11663Orientation.signs 3 0x81b360b3b130) = box11663_5_gram97_run0 :=
  box11663_5_gram97_run0_eq

private def box11663_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram97_run0 0 0 8 11 (-89116408366095) false).map Grid.toRows)
private def box11663_5_gram97_left : Option (Grid 12) := box11663_5_gram97_leftRows.map Grid.ofRows
private theorem box11663_5_gram97_left_eq : splitChild? row11663Orientation.signs box11663_5_gram97_run0 0 0 8 11 (-89116408366095) false = box11663_5_gram97_left := by decide +kernel

private def box11663_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram97_run0 0 0 8 11 (-89116408366095) true).map Grid.toRows)
private def box11663_5_gram97_right : Option (Grid 12) := box11663_5_gram97_rightRows.map Grid.ofRows
private theorem box11663_5_gram97_right_eq : splitChild? row11663Orientation.signs box11663_5_gram97_run0 0 0 8 11 (-89116408366095) true = box11663_5_gram97_right := by decide +kernel

private def box11663_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram97_left.bind (run row11663Orientation.signs 12 0x31828132823121303210218332b0b28082b6b26332b02130))).map Grid.toRows)
private def box11663_5_gram98_run0 : Option (Grid 12) := box11663_5_gram98_run0Rows.map Grid.ofRows
private theorem box11663_5_gram98_run0_eq : (box11663_5_gram97_left.bind (run row11663Orientation.signs 12 0x31828132823121303210218332b0b28082b6b26332b02130)) = box11663_5_gram98_run0 := by decide +kernel

private theorem box11663_5_gram98_run : box11663_5_gram97_left.bind (run row11663Orientation.signs 12 0x31828132823121303210218332b0b28082b6b26332b02130) = box11663_5_gram98_run0 :=
  box11663_5_gram98_run0_eq

def box11663_5_gram98 : Tree 12 := .close 12 0x31828132823121303210218332b0b28082b6b26332b02130
private theorem box11663_5_gram98_checked : box11663_5_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram97_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram98_run (by decide +kernel)

private def box11663_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram97_right.bind (run row11663Orientation.signs 9 0x213060b892b6b263603232b096b8a3b893b8))).map Grid.toRows)
private def box11663_5_gram99_run0 : Option (Grid 12) := box11663_5_gram99_run0Rows.map Grid.ofRows
private theorem box11663_5_gram99_run0_eq : (box11663_5_gram97_right.bind (run row11663Orientation.signs 9 0x213060b892b6b263603232b096b8a3b893b8)) = box11663_5_gram99_run0 := by decide +kernel

private theorem box11663_5_gram99_run : box11663_5_gram97_right.bind (run row11663Orientation.signs 9 0x213060b892b6b263603232b096b8a3b893b8) = box11663_5_gram99_run0 :=
  box11663_5_gram99_run0_eq

private def box11663_5_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram99_run0 0 0 0 11 (149582500335333) false).map Grid.toRows)
private def box11663_5_gram99_left : Option (Grid 12) := box11663_5_gram99_leftRows.map Grid.ofRows
private theorem box11663_5_gram99_left_eq : splitChild? row11663Orientation.signs box11663_5_gram99_run0 0 0 0 11 (149582500335333) false = box11663_5_gram99_left := by decide +kernel

private def box11663_5_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram99_run0 0 0 0 11 (149582500335333) true).map Grid.toRows)
private def box11663_5_gram99_right : Option (Grid 12) := box11663_5_gram99_rightRows.map Grid.ofRows
private theorem box11663_5_gram99_right_eq : splitChild? row11663Orientation.signs box11663_5_gram99_run0 0 0 0 11 (149582500335333) true = box11663_5_gram99_right := by decide +kernel

private def box11663_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram99_left.bind (run row11663Orientation.signs 32 0x42a5a254a493a2934293a392a452934192419321432191b8928642a5a29342939243a392938281324391934182319321213092b891b892b6b28642a5a2832183a2739132813282b072b032b0b280b260b130))).map Grid.toRows)
private def box11663_5_gram100_run0 : Option (Grid 12) := box11663_5_gram100_run0Rows.map Grid.ofRows
private theorem box11663_5_gram100_run0_eq : (box11663_5_gram99_left.bind (run row11663Orientation.signs 32 0x42a5a254a493a2934293a392a452934192419321432191b8928642a5a29342939243a392938281324391934182319321213092b891b892b6b28642a5a2832183a2739132813282b072b032b0b280b260b130)) = box11663_5_gram100_run0 := by decide +kernel

private def box11663_5_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram100_run0.bind (run row11663Orientation.signs 9 0x42a5a254a493a2934293a392a45293419241))).map Grid.toRows)
private def box11663_5_gram100_run32 : Option (Grid 12) := box11663_5_gram100_run32Rows.map Grid.ofRows
private theorem box11663_5_gram100_run32_eq : (box11663_5_gram100_run0.bind (run row11663Orientation.signs 9 0x42a5a254a493a2934293a392a45293419241)) = box11663_5_gram100_run32 := by decide +kernel

private theorem box11663_5_gram100_run : box11663_5_gram99_left.bind (run row11663Orientation.signs 41 0x42a5a254a493a2934293a392a452934192419321432191b8928642a5a29342939243a392938281324391934182319321213092b891b892b6b28642a5a2832183a2739132813282b072b032b0b280b260b130) = box11663_5_gram100_run32 :=
  run_from_eq row11663Orientation.signs 32 9 0x42a5a254a493a2934293a392a452934192419321432191b8928642a5a29342939243a392938281324391934182319321213092b891b892b6b28642a5a2832183a2739132813282b072b032b0b280b260b130 box11663_5_gram100_run0_eq (box11663_5_gram100_run32_eq)

def box11663_5_gram100 : Tree 12 := .close 41 0x42a5a254a493a2934293a392a452934192419321432191b8928642a5a29342939243a392938281324391934182319321213092b891b892b6b28642a5a2832183a2739132813282b072b032b0b280b260b130
private theorem box11663_5_gram100_checked : box11663_5_gram100.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram99_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram100_run (by decide +kernel)

private def box11663_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram99_right.bind (run row11663Orientation.signs 5 0xb82082b6b28682b0b230))).map Grid.toRows)
private def box11663_5_gram101_run0 : Option (Grid 12) := box11663_5_gram101_run0Rows.map Grid.ofRows
private theorem box11663_5_gram101_run0_eq : (box11663_5_gram99_right.bind (run row11663Orientation.signs 5 0xb82082b6b28682b0b230)) = box11663_5_gram101_run0 := by decide +kernel

private theorem box11663_5_gram101_run : box11663_5_gram99_right.bind (run row11663Orientation.signs 5 0xb82082b6b28682b0b230) = box11663_5_gram101_run0 :=
  box11663_5_gram101_run0_eq

def box11663_5_gram101 : Tree 12 := .close 5 0xb82082b6b28682b0b230
private theorem box11663_5_gram101_checked : box11663_5_gram101.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram99_right = true :=
  Tree.checkToFrom_close_eq box11663_5_gram101_run (by decide +kernel)

def box11663_5_gram99 : Tree 12 := .split 9 0x213060b892b6b263603232b096b8a3b893b8 0 11 (149582500335333) box11663_5_gram100 box11663_5_gram101
private theorem box11663_5_gram99_checked : box11663_5_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram97_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram99_run box11663_5_gram99_left_eq box11663_5_gram99_right_eq box11663_5_gram100_checked box11663_5_gram101_checked

def box11663_5_gram97 : Tree 12 := .split 3 0x81b360b3b130 8 11 (-89116408366095) box11663_5_gram98 box11663_5_gram99
private theorem box11663_5_gram97_checked : box11663_5_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram95_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram97_run box11663_5_gram97_left_eq box11663_5_gram97_right_eq box11663_5_gram98_checked box11663_5_gram99_checked

def box11663_5_gram95 : Tree 12 := .split 6 0xb26332b0b26332b0b26332b0 3 11 (89116408366095) box11663_5_gram96 box11663_5_gram97
private theorem box11663_5_gram95_checked : box11663_5_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram94_left = true :=
  Tree.checkToFrom_split_eq box11663_5_gram95_run box11663_5_gram95_left_eq box11663_5_gram95_right_eq box11663_5_gram96_checked box11663_5_gram97_checked

private def box11663_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram94_right.bind (run row11663Orientation.signs 2 0x32b0b230))).map Grid.toRows)
private def box11663_5_gram102_run0 : Option (Grid 12) := box11663_5_gram102_run0Rows.map Grid.ofRows
private theorem box11663_5_gram102_run0_eq : (box11663_5_gram94_right.bind (run row11663Orientation.signs 2 0x32b0b230)) = box11663_5_gram102_run0 := by decide +kernel

private theorem box11663_5_gram102_run : box11663_5_gram94_right.bind (run row11663Orientation.signs 2 0x32b0b230) = box11663_5_gram102_run0 :=
  box11663_5_gram102_run0_eq

private def box11663_5_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram102_run0 0 0 3 11 (89116408366095) false).map Grid.toRows)
private def box11663_5_gram102_left : Option (Grid 12) := box11663_5_gram102_leftRows.map Grid.ofRows
private theorem box11663_5_gram102_left_eq : splitChild? row11663Orientation.signs box11663_5_gram102_run0 0 0 3 11 (89116408366095) false = box11663_5_gram102_left := by decide +kernel

private def box11663_5_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram102_run0 0 0 3 11 (89116408366095) true).map Grid.toRows)
private def box11663_5_gram102_right : Option (Grid 12) := box11663_5_gram102_rightRows.map Grid.ofRows
private theorem box11663_5_gram102_right_eq : splitChild? row11663Orientation.signs box11663_5_gram102_run0 0 0 3 11 (89116408366095) true = box11663_5_gram102_right := by decide +kernel

private def box11663_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram102_left.bind (run row11663Orientation.signs 6 0x312032b621b3b263b230b130))).map Grid.toRows)
private def box11663_5_gram103_run0 : Option (Grid 12) := box11663_5_gram103_run0Rows.map Grid.ofRows
private theorem box11663_5_gram103_run0_eq : (box11663_5_gram102_left.bind (run row11663Orientation.signs 6 0x312032b621b3b263b230b130)) = box11663_5_gram103_run0 := by decide +kernel

private theorem box11663_5_gram103_run : box11663_5_gram102_left.bind (run row11663Orientation.signs 6 0x312032b621b3b263b230b130) = box11663_5_gram103_run0 :=
  box11663_5_gram103_run0_eq

def box11663_5_gram103 : Tree 12 := .close 6 0x312032b621b3b263b230b130
private theorem box11663_5_gram103_checked : box11663_5_gram103.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram102_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram103_run (by decide +kernel)

private def box11663_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram102_right.bind (run row11663Orientation.signs 25 0x60826032823121308120321082b62183b263817232b0b230213082b672b672b3b263726332b0b23087b376b360b3b26332b0))).map Grid.toRows)
private def box11663_5_gram104_run0 : Option (Grid 12) := box11663_5_gram104_run0Rows.map Grid.ofRows
private theorem box11663_5_gram104_run0_eq : (box11663_5_gram102_right.bind (run row11663Orientation.signs 25 0x60826032823121308120321082b62183b263817232b0b230213082b672b672b3b263726332b0b23087b376b360b3b26332b0)) = box11663_5_gram104_run0 := by decide +kernel

private theorem box11663_5_gram104_run : box11663_5_gram102_right.bind (run row11663Orientation.signs 25 0x60826032823121308120321082b62183b263817232b0b230213082b672b672b3b263726332b0b23087b376b360b3b26332b0) = box11663_5_gram104_run0 :=
  box11663_5_gram104_run0_eq

def box11663_5_gram104 : Tree 12 := .close 25 0x60826032823121308120321082b62183b263817232b0b230213082b672b672b3b263726332b0b23087b376b360b3b26332b0
private theorem box11663_5_gram104_checked : box11663_5_gram104.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram102_right = true :=
  Tree.checkToFrom_close_eq box11663_5_gram104_run (by decide +kernel)

def box11663_5_gram102 : Tree 12 := .split 2 0x32b0b230 3 11 (89116408366095) box11663_5_gram103 box11663_5_gram104
private theorem box11663_5_gram102_checked : box11663_5_gram102.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram94_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram102_run box11663_5_gram102_left_eq box11663_5_gram102_right_eq box11663_5_gram103_checked box11663_5_gram104_checked

def box11663_5_gram94 : Tree 12 := .split 1 0x82b6 0 11 (168389833083592) box11663_5_gram95 box11663_5_gram102
private theorem box11663_5_gram94_checked : box11663_5_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram93_left = true :=
  Tree.checkToFrom_split_eq box11663_5_gram94_run box11663_5_gram94_left_eq box11663_5_gram94_right_eq box11663_5_gram95_checked box11663_5_gram102_checked

private def box11663_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram93_right.bind (run row11663Orientation.signs 32 0x329892b682b62193b263329192319321213093b892b6b8962193b26391323260213096b860b8639892b680b6b896b263b0636032326096b893b860b86398b89660b3b0636032326096b893b86398b89696b893b893b663b8b89696b8b89696b8b89696b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_5_gram105_run0 : Option (Grid 12) := box11663_5_gram105_run0Rows.map Grid.ofRows
private theorem box11663_5_gram105_run0_eq : (box11663_5_gram93_right.bind (run row11663Orientation.signs 32 0x329892b682b62193b263329192319321213093b892b6b8962193b26391323260213096b860b8639892b680b6b896b263b0636032326096b893b860b86398b89660b3b0636032326096b893b86398b89696b893b893b663b8b89696b8b89696b8b89696b8b89696b8b89696b8)) = box11663_5_gram105_run0 := by decide +kernel

private def box11663_5_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram105_run0.bind (run row11663Orientation.signs 22 0x329892b682b62193b263329192319321213093b892b6b8962193b26391323260213096b860b8639892b680b6))).map Grid.toRows)
private def box11663_5_gram105_run32 : Option (Grid 12) := box11663_5_gram105_run32Rows.map Grid.ofRows
private theorem box11663_5_gram105_run32_eq : (box11663_5_gram105_run0.bind (run row11663Orientation.signs 22 0x329892b682b62193b263329192319321213093b892b6b8962193b26391323260213096b860b8639892b680b6)) = box11663_5_gram105_run32 := by decide +kernel

private theorem box11663_5_gram105_run : box11663_5_gram93_right.bind (run row11663Orientation.signs 54 0x329892b682b62193b263329192319321213093b892b6b8962193b26391323260213096b860b8639892b680b6b896b263b0636032326096b893b860b86398b89660b3b0636032326096b893b86398b89696b893b893b663b8b89696b8b89696b8b89696b8b89696b8b89696b8) = box11663_5_gram105_run32 :=
  run_from_eq row11663Orientation.signs 32 22 0x329892b682b62193b263329192319321213093b892b6b8962193b26391323260213096b860b8639892b680b6b896b263b0636032326096b893b860b86398b89660b3b0636032326096b893b86398b89696b893b893b663b8b89696b8b89696b8b89696b8b89696b8b89696b8 box11663_5_gram105_run0_eq (box11663_5_gram105_run32_eq)

private def box11663_5_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram105_run32 0 0 0 11 (152902293799602) false).map Grid.toRows)
private def box11663_5_gram105_left : Option (Grid 12) := box11663_5_gram105_leftRows.map Grid.ofRows
private theorem box11663_5_gram105_left_eq : splitChild? row11663Orientation.signs box11663_5_gram105_run32 0 0 0 11 (152902293799602) false = box11663_5_gram105_left := by decide +kernel

private def box11663_5_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram105_run32 0 0 0 11 (152902293799602) true).map Grid.toRows)
private def box11663_5_gram105_right : Option (Grid 12) := box11663_5_gram105_rightRows.map Grid.ofRows
private theorem box11663_5_gram105_right_eq : splitChild? row11663Orientation.signs box11663_5_gram105_run32 0 0 0 11 (152902293799602) true = box11663_5_gram105_right := by decide +kernel

private def box11663_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram105_left.bind (run row11663Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box11663_5_gram106_run0 : Option (Grid 12) := box11663_5_gram106_run0Rows.map Grid.ofRows
private theorem box11663_5_gram106_run0_eq : (box11663_5_gram105_left.bind (run row11663Orientation.signs 3 0x932121303210)) = box11663_5_gram106_run0 := by decide +kernel

private theorem box11663_5_gram106_run : box11663_5_gram105_left.bind (run row11663Orientation.signs 3 0x932121303210) = box11663_5_gram106_run0 :=
  box11663_5_gram106_run0_eq

def box11663_5_gram106 : Tree 12 := .close 3 0x932121303210
private theorem box11663_5_gram106_checked : box11663_5_gram106.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram105_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram106_run (by decide +kernel)

private def box11663_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram105_right.bind (run row11663Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box11663_5_gram107_run0 : Option (Grid 12) := box11663_5_gram107_run0Rows.map Grid.ofRows
private theorem box11663_5_gram107_run0_eq : (box11663_5_gram105_right.bind (run row11663Orientation.signs 3 0x932121303210)) = box11663_5_gram107_run0 := by decide +kernel

private theorem box11663_5_gram107_run : box11663_5_gram105_right.bind (run row11663Orientation.signs 3 0x932121303210) = box11663_5_gram107_run0 :=
  box11663_5_gram107_run0_eq

def box11663_5_gram107 : Tree 12 := .close 3 0x932121303210
private theorem box11663_5_gram107_checked : box11663_5_gram107.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram105_right = true :=
  Tree.checkToFrom_close_eq box11663_5_gram107_run (by decide +kernel)

def box11663_5_gram105 : Tree 12 := .split 54 0x329892b682b62193b263329192319321213093b892b6b8962193b26391323260213096b860b8639892b680b6b896b263b0636032326096b893b860b86398b89660b3b0636032326096b893b86398b89696b893b893b663b8b89696b8b89696b8b89696b8b89696b8b89696b8 0 11 (152902293799602) box11663_5_gram106 box11663_5_gram107
private theorem box11663_5_gram105_checked : box11663_5_gram105.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram93_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram105_run box11663_5_gram105_left_eq box11663_5_gram105_right_eq box11663_5_gram106_checked box11663_5_gram107_checked

def box11663_5_gram93 : Tree 12 := .split 0 0x0 8 11 (-65738790323292) box11663_5_gram94 box11663_5_gram105
private theorem box11663_5_gram93_checked : box11663_5_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram91_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram93_run box11663_5_gram93_left_eq box11663_5_gram93_right_eq box11663_5_gram94_checked box11663_5_gram105_checked

def box11663_5_gram91 : Tree 12 := .split 1 0xb230 3 11 (65738790323292) box11663_5_gram92 box11663_5_gram93
theorem box11663_5_gram91_checked : box11663_5_gram91.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram53_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram91_run box11663_5_gram91_left_eq box11663_5_gram91_right_eq box11663_5_gram92_checked box11663_5_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
