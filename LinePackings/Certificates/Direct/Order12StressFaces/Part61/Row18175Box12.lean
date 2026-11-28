module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box18175_12_start : Option (Grid 12) := box18175_12_startRows.map Grid.ofRows
private theorem box18175_12_start_eq : (some (angleStart row18175Pattern row18175Cuts (208221114021707, 208590549928640))) = box18175_12_start := by decide +kernel

private def box18175_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_start.bind (run row18175Orientation.signs 11 0x54324231321021534230213032102153804121303210))).map Grid.toRows)
private def box18175_12_gram0_run0 : Option (Grid 12) := box18175_12_gram0_run0Rows.map Grid.ofRows
private theorem box18175_12_gram0_run0_eq : (box18175_12_start.bind (run row18175Orientation.signs 11 0x54324231321021534230213032102153804121303210)) = box18175_12_gram0_run0 := by decide +kernel

private theorem box18175_12_gram0_run : box18175_12_start.bind (run row18175Orientation.signs 11 0x54324231321021534230213032102153804121303210) = box18175_12_gram0_run0 :=
  box18175_12_gram0_run0_eq

private def box18175_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram0_run0 0 0 1 10 (129539707310120) false).map Grid.toRows)
private def box18175_12_gram0_left : Option (Grid 12) := box18175_12_gram0_leftRows.map Grid.ofRows
private theorem box18175_12_gram0_left_eq : splitChild? row18175Orientation.signs box18175_12_gram0_run0 0 0 1 10 (129539707310120) false = box18175_12_gram0_left := by decide +kernel

private def box18175_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram0_run0 0 0 1 10 (129539707310120) true).map Grid.toRows)
private def box18175_12_gram0_right : Option (Grid 12) := box18175_12_gram0_rightRows.map Grid.ofRows
private theorem box18175_12_gram0_right_eq : splitChild? row18175Orientation.signs box18175_12_gram0_run0 0 0 1 10 (129539707310120) true = box18175_12_gram0_right := by decide +kernel

private def box18175_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram0_left.bind (run row18175Orientation.signs 25 0xa3b7ba21b352a132b2a1213054103210a3b7b352a13221303210a3b7b352b2a1ba21502121303210a152b2a12130321021a5))).map Grid.toRows)
private def box18175_12_gram1_run0 : Option (Grid 12) := box18175_12_gram1_run0Rows.map Grid.ofRows
private theorem box18175_12_gram1_run0_eq : (box18175_12_gram0_left.bind (run row18175Orientation.signs 25 0xa3b7ba21b352a132b2a1213054103210a3b7b352a13221303210a3b7b352b2a1ba21502121303210a152b2a12130321021a5)) = box18175_12_gram1_run0 := by decide +kernel

private theorem box18175_12_gram1_run : box18175_12_gram0_left.bind (run row18175Orientation.signs 25 0xa3b7ba21b352a132b2a1213054103210a3b7b352a13221303210a3b7b352b2a1ba21502121303210a152b2a12130321021a5) = box18175_12_gram1_run0 :=
  box18175_12_gram1_run0_eq

private def box18175_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram1_run0 0 0 1 10 (106536182851343) false).map Grid.toRows)
private def box18175_12_gram1_left : Option (Grid 12) := box18175_12_gram1_leftRows.map Grid.ofRows
private theorem box18175_12_gram1_left_eq : splitChild? row18175Orientation.signs box18175_12_gram1_run0 0 0 1 10 (106536182851343) false = box18175_12_gram1_left := by decide +kernel

private def box18175_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram1_run0 0 0 1 10 (106536182851343) true).map Grid.toRows)
private def box18175_12_gram1_right : Option (Grid 12) := box18175_12_gram1_rightRows.map Grid.ofRows
private theorem box18175_12_gram1_right_eq : splitChild? row18175Orientation.signs box18175_12_gram1_run0 0 0 1 10 (106536182851343) true = box18175_12_gram1_right := by decide +kernel

private def box18175_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram1_left.bind (run row18175Orientation.signs 1 0xa231))).map Grid.toRows)
private def box18175_12_gram2_run0 : Option (Grid 12) := box18175_12_gram2_run0Rows.map Grid.ofRows
private theorem box18175_12_gram2_run0_eq : (box18175_12_gram1_left.bind (run row18175Orientation.signs 1 0xa231)) = box18175_12_gram2_run0 := by decide +kernel

private theorem box18175_12_gram2_run : box18175_12_gram1_left.bind (run row18175Orientation.signs 1 0xa231) = box18175_12_gram2_run0 :=
  box18175_12_gram2_run0_eq

def box18175_12_gram2 : Tree 12 := .close 1 0xa231
private theorem box18175_12_gram2_checked : box18175_12_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box18175_12_gram2_run (by decide +kernel)

private def box18175_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram1_right.bind (run row18175Orientation.signs 32 0x42b88296b4a598b3b9a3b2a392a3ba73a273b352a43272b1b2a182a1a251b4314231ba21a321214072302130321042b8a3b783b7b3a7a2b5b4a5b1a521a5ba73b352a43287b170b1b2a182a1b431ba21a321213042103210a3b7b3a7a2b5b9a5b1a521a595a3ba73b352b052a8b1b2a1ba21a321a8b7a3b7b3a7a2b5b1a5ba7387b1a3b7b3a7b1a5b352b2a1ba21a321))).map Grid.toRows)
private def box18175_12_gram3_run0 : Option (Grid 12) := box18175_12_gram3_run0Rows.map Grid.ofRows
private theorem box18175_12_gram3_run0_eq : (box18175_12_gram1_right.bind (run row18175Orientation.signs 32 0x42b88296b4a598b3b9a3b2a392a3ba73a273b352a43272b1b2a182a1a251b4314231ba21a321214072302130321042b8a3b783b7b3a7a2b5b4a5b1a521a5ba73b352a43287b170b1b2a182a1b431ba21a321213042103210a3b7b3a7a2b5b9a5b1a521a595a3ba73b352b052a8b1b2a1ba21a321a8b7a3b7b3a7a2b5b1a5ba7387b1a3b7b3a7b1a5b352b2a1ba21a321)) = box18175_12_gram3_run0 := by decide +kernel

private def box18175_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram3_run0.bind (run row18175Orientation.signs 32 0x42b88296b4a598b3b9a3b2a392a3ba73a273b352a43272b1b2a182a1a251b4314231ba21a321214072302130321042b8a3b783b7b3a7a2b5b4a5b1a521a5ba73b352a43287b170b1b2a182a1b431ba21))).map Grid.toRows)
private def box18175_12_gram3_run32 : Option (Grid 12) := box18175_12_gram3_run32Rows.map Grid.ofRows
private theorem box18175_12_gram3_run32_eq : (box18175_12_gram3_run0.bind (run row18175Orientation.signs 32 0x42b88296b4a598b3b9a3b2a392a3ba73a273b352a43272b1b2a182a1a251b4314231ba21a321214072302130321042b8a3b783b7b3a7a2b5b4a5b1a521a5ba73b352a43287b170b1b2a182a1b431ba21)) = box18175_12_gram3_run32 := by decide +kernel

private def box18175_12_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram3_run32.bind (run row18175Orientation.signs 8 0x42b88296b4a598b3b9a3b2a392a3ba73))).map Grid.toRows)
private def box18175_12_gram3_run64 : Option (Grid 12) := box18175_12_gram3_run64Rows.map Grid.ofRows
private theorem box18175_12_gram3_run64_eq : (box18175_12_gram3_run32.bind (run row18175Orientation.signs 8 0x42b88296b4a598b3b9a3b2a392a3ba73)) = box18175_12_gram3_run64 := by decide +kernel

private theorem box18175_12_gram3_run : box18175_12_gram1_right.bind (run row18175Orientation.signs 72 0x42b88296b4a598b3b9a3b2a392a3ba73a273b352a43272b1b2a182a1a251b4314231ba21a321214072302130321042b8a3b783b7b3a7a2b5b4a5b1a521a5ba73b352a43287b170b1b2a182a1b431ba21a321213042103210a3b7b3a7a2b5b9a5b1a521a595a3ba73b352b052a8b1b2a1ba21a321a8b7a3b7b3a7a2b5b1a5ba7387b1a3b7b3a7b1a5b352b2a1ba21a321) = box18175_12_gram3_run64 :=
  run_from_eq row18175Orientation.signs 32 40 0x42b88296b4a598b3b9a3b2a392a3ba73a273b352a43272b1b2a182a1a251b4314231ba21a321214072302130321042b8a3b783b7b3a7a2b5b4a5b1a521a5ba73b352a43287b170b1b2a182a1b431ba21a321213042103210a3b7b3a7a2b5b9a5b1a521a595a3ba73b352b052a8b1b2a1ba21a321a8b7a3b7b3a7a2b5b1a5ba7387b1a3b7b3a7b1a5b352b2a1ba21a321 box18175_12_gram3_run0_eq (run_from_eq row18175Orientation.signs 32 8 0x42b88296b4a598b3b9a3b2a392a3ba73a273b352a43272b1b2a182a1a251b4314231ba21a321214072302130321042b8a3b783b7b3a7a2b5b4a5b1a521a5ba73b352a43287b170b1b2a182a1b431ba21 box18175_12_gram3_run32_eq (box18175_12_gram3_run64_eq))

def box18175_12_gram3 : Tree 12 := .close 72 0x42b88296b4a598b3b9a3b2a392a3ba73a273b352a43272b1b2a182a1a251b4314231ba21a321214072302130321042b8a3b783b7b3a7a2b5b4a5b1a521a5ba73b352a43287b170b1b2a182a1b431ba21a321213042103210a3b7b3a7a2b5b9a5b1a521a595a3ba73b352b052a8b1b2a1ba21a321a8b7a3b7b3a7a2b5b1a5ba7387b1a3b7b3a7b1a5b352b2a1ba21a321
private theorem box18175_12_gram3_checked : box18175_12_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box18175_12_gram3_run (by decide +kernel)

def box18175_12_gram1 : Tree 12 := .split 25 0xa3b7ba21b352a132b2a1213054103210a3b7b352a13221303210a3b7b352b2a1ba21502121303210a152b2a12130321021a5 1 10 (106536182851343) box18175_12_gram2 box18175_12_gram3
private theorem box18175_12_gram1_checked : box18175_12_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box18175_12_gram1_run box18175_12_gram1_left_eq box18175_12_gram1_right_eq box18175_12_gram2_checked box18175_12_gram3_checked

private def box18175_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram0_right.bind (run row18175Orientation.signs 9 0x321021535021213032102153ba71a3212130))).map Grid.toRows)
private def box18175_12_gram4_run0 : Option (Grid 12) := box18175_12_gram4_run0Rows.map Grid.ofRows
private theorem box18175_12_gram4_run0_eq : (box18175_12_gram0_right.bind (run row18175Orientation.signs 9 0x321021535021213032102153ba71a3212130)) = box18175_12_gram4_run0 := by decide +kernel

private theorem box18175_12_gram4_run : box18175_12_gram0_right.bind (run row18175Orientation.signs 9 0x321021535021213032102153ba71a3212130) = box18175_12_gram4_run0 :=
  box18175_12_gram4_run0_eq

private def box18175_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram4_run0 0 0 3 10 (-69488598731941) false).map Grid.toRows)
private def box18175_12_gram4_left : Option (Grid 12) := box18175_12_gram4_leftRows.map Grid.ofRows
private theorem box18175_12_gram4_left_eq : splitChild? row18175Orientation.signs box18175_12_gram4_run0 0 0 3 10 (-69488598731941) false = box18175_12_gram4_left := by decide +kernel

private def box18175_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram4_run0 0 0 3 10 (-69488598731941) true).map Grid.toRows)
private def box18175_12_gram4_right : Option (Grid 12) := box18175_12_gram4_rightRows.map Grid.ofRows
private theorem box18175_12_gram4_right_eq : splitChild? row18175Orientation.signs box18175_12_gram4_run0 0 0 3 10 (-69488598731941) true = box18175_12_gram4_right := by decide +kernel

private def box18175_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram4_left.bind (run row18175Orientation.signs 25 0x72b17281827172302130b21032b5b1a5b2a372a3b05287b1a341b231b03172a0a130b3a7b0a7b1a570a3a043a132a041a431))).map Grid.toRows)
private def box18175_12_gram5_run0 : Option (Grid 12) := box18175_12_gram5_run0Rows.map Grid.ofRows
private theorem box18175_12_gram5_run0_eq : (box18175_12_gram4_left.bind (run row18175Orientation.signs 25 0x72b17281827172302130b21032b5b1a5b2a372a3b05287b1a341b231b03172a0a130b3a7b0a7b1a570a3a043a132a041a431)) = box18175_12_gram5_run0 := by decide +kernel

private theorem box18175_12_gram5_run : box18175_12_gram4_left.bind (run row18175Orientation.signs 25 0x72b17281827172302130b21032b5b1a5b2a372a3b05287b1a341b231b03172a0a130b3a7b0a7b1a570a3a043a132a041a431) = box18175_12_gram5_run0 :=
  box18175_12_gram5_run0_eq

def box18175_12_gram5 : Tree 12 := .close 25 0x72b17281827172302130b21032b5b1a5b2a372a3b05287b1a341b231b03172a0a130b3a7b0a7b1a570a3a043a132a041a431
private theorem box18175_12_gram5_checked : box18175_12_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box18175_12_gram5_run (by decide +kernel)

private theorem box18175_12_gram6_run : box18175_12_gram4_right.bind (run row18175Orientation.signs 0 0x0) = box18175_12_gram4_right :=
  run_from_zero row18175Orientation.signs 0 box18175_12_gram4_right

private def box18175_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram4_right 0 0 1 10 (169065128619380) false).map Grid.toRows)
private def box18175_12_gram6_left : Option (Grid 12) := box18175_12_gram6_leftRows.map Grid.ofRows
private theorem box18175_12_gram6_left_eq : splitChild? row18175Orientation.signs box18175_12_gram4_right 0 0 1 10 (169065128619380) false = box18175_12_gram6_left := by decide +kernel

private def box18175_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram4_right 0 0 1 10 (169065128619380) true).map Grid.toRows)
private def box18175_12_gram6_right : Option (Grid 12) := box18175_12_gram6_rightRows.map Grid.ofRows
private theorem box18175_12_gram6_right_eq : splitChild? row18175Orientation.signs box18175_12_gram4_right 0 0 1 10 (169065128619380) true = box18175_12_gram6_right := by decide +kernel

private def box18175_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram6_left.bind (run row18175Orientation.signs 2 0xa8b787b1))).map Grid.toRows)
private def box18175_12_gram7_run0 : Option (Grid 12) := box18175_12_gram7_run0Rows.map Grid.ofRows
private theorem box18175_12_gram7_run0_eq : (box18175_12_gram6_left.bind (run row18175Orientation.signs 2 0xa8b787b1)) = box18175_12_gram7_run0 := by decide +kernel

private theorem box18175_12_gram7_run : box18175_12_gram6_left.bind (run row18175Orientation.signs 2 0xa8b787b1) = box18175_12_gram7_run0 :=
  box18175_12_gram7_run0_eq

private def box18175_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram7_run0 0 0 3 10 (-48038380108200) false).map Grid.toRows)
private def box18175_12_gram7_left : Option (Grid 12) := box18175_12_gram7_leftRows.map Grid.ofRows
private theorem box18175_12_gram7_left_eq : splitChild? row18175Orientation.signs box18175_12_gram7_run0 0 0 3 10 (-48038380108200) false = box18175_12_gram7_left := by decide +kernel

private def box18175_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram7_run0 0 0 3 10 (-48038380108200) true).map Grid.toRows)
private def box18175_12_gram7_right : Option (Grid 12) := box18175_12_gram7_rightRows.map Grid.ofRows
private theorem box18175_12_gram7_right_eq : splitChild? row18175Orientation.signs box18175_12_gram7_run0 0 0 3 10 (-48038380108200) true = box18175_12_gram7_right := by decide +kernel

private def box18175_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram7_left.bind (run row18175Orientation.signs 6 0xb2a37043b3a774a372a391a3))).map Grid.toRows)
private def box18175_12_gram8_run0 : Option (Grid 12) := box18175_12_gram8_run0Rows.map Grid.ofRows
private theorem box18175_12_gram8_run0_eq : (box18175_12_gram7_left.bind (run row18175Orientation.signs 6 0xb2a37043b3a774a372a391a3)) = box18175_12_gram8_run0 := by decide +kernel

private theorem box18175_12_gram8_run : box18175_12_gram7_left.bind (run row18175Orientation.signs 6 0xb2a37043b3a774a372a391a3) = box18175_12_gram8_run0 :=
  box18175_12_gram8_run0_eq

private def box18175_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram8_run0 0 0 1 10 (149302417964750) false).map Grid.toRows)
private def box18175_12_gram8_left : Option (Grid 12) := box18175_12_gram8_leftRows.map Grid.ofRows
private theorem box18175_12_gram8_left_eq : splitChild? row18175Orientation.signs box18175_12_gram8_run0 0 0 1 10 (149302417964750) false = box18175_12_gram8_left := by decide +kernel

private def box18175_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram8_run0 0 0 1 10 (149302417964750) true).map Grid.toRows)
private def box18175_12_gram8_right : Option (Grid 12) := box18175_12_gram8_rightRows.map Grid.ofRows
private theorem box18175_12_gram8_right_eq : splitChild? row18175Orientation.signs box18175_12_gram8_run0 0 0 1 10 (149302417964750) true = box18175_12_gram8_right := by decide +kernel

private def box18175_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram8_left.bind (run row18175Orientation.signs 29 0x2130b3103210b05287b1b031b3a7b1a5b2a3b352b052ba21502121303210b3a7b2a3ba2121303210b3a782a1ba2172a02130321021a570a3a051))).map Grid.toRows)
private def box18175_12_gram9_run0 : Option (Grid 12) := box18175_12_gram9_run0Rows.map Grid.ofRows
private theorem box18175_12_gram9_run0_eq : (box18175_12_gram8_left.bind (run row18175Orientation.signs 29 0x2130b3103210b05287b1b031b3a7b1a5b2a3b352b052ba21502121303210b3a7b2a3ba2121303210b3a782a1ba2172a02130321021a570a3a051)) = box18175_12_gram9_run0 := by decide +kernel

private theorem box18175_12_gram9_run : box18175_12_gram8_left.bind (run row18175Orientation.signs 29 0x2130b3103210b05287b1b031b3a7b1a5b2a3b352b052ba21502121303210b3a7b2a3ba2121303210b3a782a1ba2172a02130321021a570a3a051) = box18175_12_gram9_run0 :=
  box18175_12_gram9_run0_eq

private def box18175_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram9_run0 0 0 3 10 (-58763489420071) false).map Grid.toRows)
private def box18175_12_gram9_left : Option (Grid 12) := box18175_12_gram9_leftRows.map Grid.ofRows
private theorem box18175_12_gram9_left_eq : splitChild? row18175Orientation.signs box18175_12_gram9_run0 0 0 3 10 (-58763489420071) false = box18175_12_gram9_left := by decide +kernel

private def box18175_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram9_run0 0 0 3 10 (-58763489420071) true).map Grid.toRows)
private def box18175_12_gram9_right : Option (Grid 12) := box18175_12_gram9_rightRows.map Grid.ofRows
private theorem box18175_12_gram9_right_eq : splitChild? row18175Orientation.signs box18175_12_gram9_run0 0 0 3 10 (-58763489420071) true = box18175_12_gram9_right := by decide +kernel

private def box18175_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram9_left.bind (run row18175Orientation.signs 14 0x321021b8b2a732a772a3a27382b172b17210b1a5b2a372a370a3ba73))).map Grid.toRows)
private def box18175_12_gram10_run0 : Option (Grid 12) := box18175_12_gram10_run0Rows.map Grid.ofRows
private theorem box18175_12_gram10_run0_eq : (box18175_12_gram9_left.bind (run row18175Orientation.signs 14 0x321021b8b2a732a772a3a27382b172b17210b1a5b2a372a370a3ba73)) = box18175_12_gram10_run0 := by decide +kernel

private theorem box18175_12_gram10_run : box18175_12_gram9_left.bind (run row18175Orientation.signs 14 0x321021b8b2a732a772a3a27382b172b17210b1a5b2a372a370a3ba73) = box18175_12_gram10_run0 :=
  box18175_12_gram10_run0_eq

def box18175_12_gram10 : Tree 12 := .close 14 0x321021b8b2a732a772a3a27382b172b17210b1a5b2a372a370a3ba73
private theorem box18175_12_gram10_checked : box18175_12_gram10.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box18175_12_gram10_run (by decide +kernel)

private def box18175_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram9_right.bind (run row18175Orientation.signs 32 0x2187829692a372a37293987287b172b182712130321082969286a2b5b1a521a5b2a392a37293ba739872986287b172b18271ba212130b3103210b3a79286a2b5b1a521a5b2a392a37293ba73b05287b182b172b19871b031ba21b310b3a79286a2b5b1a5b2a3ba73b352b05287b182b19871b031b3a7b1a597a3b2a372a3ba73))).map Grid.toRows)
private def box18175_12_gram11_run0 : Option (Grid 12) := box18175_12_gram11_run0Rows.map Grid.ofRows
private theorem box18175_12_gram11_run0_eq : (box18175_12_gram9_right.bind (run row18175Orientation.signs 32 0x2187829692a372a37293987287b172b182712130321082969286a2b5b1a521a5b2a392a37293ba739872986287b172b18271ba212130b3103210b3a79286a2b5b1a521a5b2a392a37293ba73b05287b182b172b19871b031ba21b310b3a79286a2b5b1a5b2a3ba73b352b05287b182b19871b031b3a7b1a597a3b2a372a3ba73)) = box18175_12_gram11_run0 := by decide +kernel

private def box18175_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram11_run0.bind (run row18175Orientation.signs 32 0x2187829692a372a37293987287b172b182712130321082969286a2b5b1a521a5b2a392a37293ba739872986287b172b18271ba212130b3103210b3a79286a2b5))).map Grid.toRows)
private def box18175_12_gram11_run32 : Option (Grid 12) := box18175_12_gram11_run32Rows.map Grid.ofRows
private theorem box18175_12_gram11_run32_eq : (box18175_12_gram11_run0.bind (run row18175Orientation.signs 32 0x2187829692a372a37293987287b172b182712130321082969286a2b5b1a521a5b2a392a37293ba739872986287b172b18271ba212130b3103210b3a79286a2b5)) = box18175_12_gram11_run32 := by decide +kernel

private theorem box18175_12_gram11_run : box18175_12_gram9_right.bind (run row18175Orientation.signs 64 0x2187829692a372a37293987287b172b182712130321082969286a2b5b1a521a5b2a392a37293ba739872986287b172b18271ba212130b3103210b3a79286a2b5b1a521a5b2a392a37293ba73b05287b182b172b19871b031ba21b310b3a79286a2b5b1a5b2a3ba73b352b05287b182b19871b031b3a7b1a597a3b2a372a3ba73) = box18175_12_gram11_run32 :=
  run_from_eq row18175Orientation.signs 32 32 0x2187829692a372a37293987287b172b182712130321082969286a2b5b1a521a5b2a392a37293ba739872986287b172b18271ba212130b3103210b3a79286a2b5b1a521a5b2a392a37293ba73b05287b182b172b19871b031ba21b310b3a79286a2b5b1a5b2a3ba73b352b05287b182b19871b031b3a7b1a597a3b2a372a3ba73 box18175_12_gram11_run0_eq (box18175_12_gram11_run32_eq)

def box18175_12_gram11 : Tree 12 := .close 64 0x2187829692a372a37293987287b172b182712130321082969286a2b5b1a521a5b2a392a37293ba739872986287b172b18271ba212130b3103210b3a79286a2b5b1a521a5b2a392a37293ba73b05287b182b172b19871b031ba21b310b3a79286a2b5b1a5b2a3ba73b352b05287b182b19871b031b3a7b1a597a3b2a372a3ba73
private theorem box18175_12_gram11_checked : box18175_12_gram11.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box18175_12_gram11_run (by decide +kernel)

def box18175_12_gram9 : Tree 12 := .split 29 0x2130b3103210b05287b1b031b3a7b1a5b2a3b352b052ba21502121303210b3a7b2a3ba2121303210b3a782a1ba2172a02130321021a570a3a051 3 10 (-58763489420071) box18175_12_gram10 box18175_12_gram11
private theorem box18175_12_gram9_checked : box18175_12_gram9.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box18175_12_gram9_run box18175_12_gram9_left_eq box18175_12_gram9_right_eq box18175_12_gram10_checked box18175_12_gram11_checked

private def box18175_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram8_right.bind (run row18175Orientation.signs 32 0x8742743272b172818271b231324021402130b310321042b8b2a7218772b574a372a3ba737543b352b05287b175a1b2718271b431b03172a042a032a074302130b3103210b3a7b0a7b4a5b1a571a370a32153a043b05254a153a1ba71a451a041a431))).map Grid.toRows)
private def box18175_12_gram12_run0 : Option (Grid 12) := box18175_12_gram12_run0Rows.map Grid.ofRows
private theorem box18175_12_gram12_run0_eq : (box18175_12_gram8_right.bind (run row18175Orientation.signs 32 0x8742743272b172818271b231324021402130b310321042b8b2a7218772b574a372a3ba737543b352b05287b175a1b2718271b431b03172a042a032a074302130b3103210b3a7b0a7b4a5b1a571a370a32153a043b05254a153a1ba71a451a041a431)) = box18175_12_gram12_run0 := by decide +kernel

private def box18175_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram12_run0.bind (run row18175Orientation.signs 17 0x8742743272b172818271b231324021402130b310321042b8b2a7218772b574a372a3))).map Grid.toRows)
private def box18175_12_gram12_run32 : Option (Grid 12) := box18175_12_gram12_run32Rows.map Grid.ofRows
private theorem box18175_12_gram12_run32_eq : (box18175_12_gram12_run0.bind (run row18175Orientation.signs 17 0x8742743272b172818271b231324021402130b310321042b8b2a7218772b574a372a3)) = box18175_12_gram12_run32 := by decide +kernel

private theorem box18175_12_gram12_run : box18175_12_gram8_right.bind (run row18175Orientation.signs 49 0x8742743272b172818271b231324021402130b310321042b8b2a7218772b574a372a3ba737543b352b05287b175a1b2718271b431b03172a042a032a074302130b3103210b3a7b0a7b4a5b1a571a370a32153a043b05254a153a1ba71a451a041a431) = box18175_12_gram12_run32 :=
  run_from_eq row18175Orientation.signs 32 17 0x8742743272b172818271b231324021402130b310321042b8b2a7218772b574a372a3ba737543b352b05287b175a1b2718271b431b03172a042a032a074302130b3103210b3a7b0a7b4a5b1a571a370a32153a043b05254a153a1ba71a451a041a431 box18175_12_gram12_run0_eq (box18175_12_gram12_run32_eq)

def box18175_12_gram12 : Tree 12 := .close 49 0x8742743272b172818271b231324021402130b310321042b8b2a7218772b574a372a3ba737543b352b05287b175a1b2718271b431b03172a042a032a074302130b3103210b3a7b0a7b4a5b1a571a370a32153a043b05254a153a1ba71a451a041a431
private theorem box18175_12_gram12_checked : box18175_12_gram12.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box18175_12_gram12_run (by decide +kernel)

def box18175_12_gram8 : Tree 12 := .split 6 0xb2a37043b3a774a372a391a3 1 10 (149302417964750) box18175_12_gram9 box18175_12_gram12
private theorem box18175_12_gram8_checked : box18175_12_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box18175_12_gram8_run box18175_12_gram8_left_eq box18175_12_gram8_right_eq box18175_12_gram9_checked box18175_12_gram12_checked

private def box18175_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram7_right.bind (run row18175Orientation.signs 1 0x95a3))).map Grid.toRows)
private def box18175_12_gram13_run0 : Option (Grid 12) := box18175_12_gram13_run0Rows.map Grid.ofRows
private theorem box18175_12_gram13_run0_eq : (box18175_12_gram7_right.bind (run row18175Orientation.signs 1 0x95a3)) = box18175_12_gram13_run0 := by decide +kernel

private theorem box18175_12_gram13_run : box18175_12_gram7_right.bind (run row18175Orientation.signs 1 0x95a3) = box18175_12_gram13_run0 :=
  box18175_12_gram13_run0_eq

private def box18175_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram13_run0 0 0 1 10 (149302417964750) false).map Grid.toRows)
private def box18175_12_gram13_left : Option (Grid 12) := box18175_12_gram13_leftRows.map Grid.ofRows
private theorem box18175_12_gram13_left_eq : splitChild? row18175Orientation.signs box18175_12_gram13_run0 0 0 1 10 (149302417964750) false = box18175_12_gram13_left := by decide +kernel

private def box18175_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram13_run0 0 0 1 10 (149302417964750) true).map Grid.toRows)
private def box18175_12_gram13_right : Option (Grid 12) := box18175_12_gram13_rightRows.map Grid.ofRows
private theorem box18175_12_gram13_right_eq : splitChild? row18175Orientation.signs box18175_12_gram13_run0 0 0 1 10 (149302417964750) true = box18175_12_gram13_right := by decide +kernel

private def box18175_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram13_left.bind (run row18175Orientation.signs 32 0x2130321092a6b1a521a592a3a25365a2a692a051ba212130321092a6b1a521a592a372a3a253a6922130321092a62130321021a592a3a2532130321091a521a5))).map Grid.toRows)
private def box18175_12_gram14_run0 : Option (Grid 12) := box18175_12_gram14_run0Rows.map Grid.ofRows
private theorem box18175_12_gram14_run0_eq : (box18175_12_gram13_left.bind (run row18175Orientation.signs 32 0x2130321092a6b1a521a592a3a25365a2a692a051ba212130321092a6b1a521a592a372a3a253a6922130321092a62130321021a592a3a2532130321091a521a5)) = box18175_12_gram14_run0 := by decide +kernel

private theorem box18175_12_gram14_run : box18175_12_gram13_left.bind (run row18175Orientation.signs 32 0x2130321092a6b1a521a592a3a25365a2a692a051ba212130321092a6b1a521a592a372a3a253a6922130321092a62130321021a592a3a2532130321091a521a5) = box18175_12_gram14_run0 :=
  box18175_12_gram14_run0_eq

private def box18175_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram14_run0 0 0 3 10 (-37313270796329) false).map Grid.toRows)
private def box18175_12_gram14_left : Option (Grid 12) := box18175_12_gram14_leftRows.map Grid.ofRows
private theorem box18175_12_gram14_left_eq : splitChild? row18175Orientation.signs box18175_12_gram14_run0 0 0 3 10 (-37313270796329) false = box18175_12_gram14_left := by decide +kernel

private def box18175_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram14_run0 0 0 3 10 (-37313270796329) true).map Grid.toRows)
private def box18175_12_gram14_right : Option (Grid 12) := box18175_12_gram14_rightRows.map Grid.ofRows
private theorem box18175_12_gram14_right_eq : splitChild? row18175Orientation.signs box18175_12_gram14_run0 0 0 3 10 (-37313270796329) true = box18175_12_gram14_right := by decide +kernel

private def box18175_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram14_left.bind (run row18175Orientation.signs 32 0x2140213032104296928698402140421064984296928621a5809492a390a3a253986298718271807164a072a02130321021a597a392a370a3a253a6926052a432913287b172b1b2a1a051a03150214210))).map Grid.toRows)
private def box18175_12_gram15_run0 : Option (Grid 12) := box18175_12_gram15_run0Rows.map Grid.ofRows
private theorem box18175_12_gram15_run0_eq : (box18175_12_gram14_left.bind (run row18175Orientation.signs 32 0x2140213032104296928698402140421064984296928621a5809492a390a3a253986298718271807164a072a02130321021a597a392a370a3a253a6926052a432913287b172b1b2a1a051a03150214210)) = box18175_12_gram15_run0 := by decide +kernel

private def box18175_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram15_run0.bind (run row18175Orientation.signs 8 0x21402130321042969286984021404210))).map Grid.toRows)
private def box18175_12_gram15_run32 : Option (Grid 12) := box18175_12_gram15_run32Rows.map Grid.ofRows
private theorem box18175_12_gram15_run32_eq : (box18175_12_gram15_run0.bind (run row18175Orientation.signs 8 0x21402130321042969286984021404210)) = box18175_12_gram15_run32 := by decide +kernel

private theorem box18175_12_gram15_run : box18175_12_gram14_left.bind (run row18175Orientation.signs 40 0x2140213032104296928698402140421064984296928621a5809492a390a3a253986298718271807164a072a02130321021a597a392a370a3a253a6926052a432913287b172b1b2a1a051a03150214210) = box18175_12_gram15_run32 :=
  run_from_eq row18175Orientation.signs 32 8 0x2140213032104296928698402140421064984296928621a5809492a390a3a253986298718271807164a072a02130321021a597a392a370a3a253a6926052a432913287b172b1b2a1a051a03150214210 box18175_12_gram15_run0_eq (box18175_12_gram15_run32_eq)

def box18175_12_gram15 : Tree 12 := .close 40 0x2140213032104296928698402140421064984296928621a5809492a390a3a253986298718271807164a072a02130321021a597a392a370a3a253a6926052a432913287b172b1b2a1a051a03150214210
private theorem box18175_12_gram15_checked : box18175_12_gram15.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box18175_12_gram15_run (by decide +kernel)

private def box18175_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram14_right.bind (run row18175Orientation.signs 5 0xa152a2312130321021a3))).map Grid.toRows)
private def box18175_12_gram16_run0 : Option (Grid 12) := box18175_12_gram16_run0Rows.map Grid.ofRows
private theorem box18175_12_gram16_run0_eq : (box18175_12_gram14_right.bind (run row18175Orientation.signs 5 0xa152a2312130321021a3)) = box18175_12_gram16_run0 := by decide +kernel

private theorem box18175_12_gram16_run : box18175_12_gram14_right.bind (run row18175Orientation.signs 5 0xa152a2312130321021a3) = box18175_12_gram16_run0 :=
  box18175_12_gram16_run0_eq

def box18175_12_gram16 : Tree 12 := .close 5 0xa152a2312130321021a3
private theorem box18175_12_gram16_checked : box18175_12_gram16.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box18175_12_gram16_run (by decide +kernel)

def box18175_12_gram14 : Tree 12 := .split 32 0x2130321092a6b1a521a592a3a25365a2a692a051ba212130321092a6b1a521a592a372a3a253a6922130321092a62130321021a592a3a2532130321091a521a5 3 10 (-37313270796329) box18175_12_gram15 box18175_12_gram16
private theorem box18175_12_gram14_checked : box18175_12_gram14.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box18175_12_gram14_run box18175_12_gram14_left_eq box18175_12_gram14_right_eq box18175_12_gram15_checked box18175_12_gram16_checked

private def box18175_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram13_right.bind (run row18175Orientation.signs 6 0xb25192a687b1b1a571a3a051))).map Grid.toRows)
private def box18175_12_gram17_run0 : Option (Grid 12) := box18175_12_gram17_run0Rows.map Grid.ofRows
private theorem box18175_12_gram17_run0_eq : (box18175_12_gram13_right.bind (run row18175Orientation.signs 6 0xb25192a687b1b1a571a3a051)) = box18175_12_gram17_run0 := by decide +kernel

private theorem box18175_12_gram17_run : box18175_12_gram13_right.bind (run row18175Orientation.signs 6 0xb25192a687b1b1a571a3a051) = box18175_12_gram17_run0 :=
  box18175_12_gram17_run0_eq

private def box18175_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram17_run0 0 0 3 10 (-37313270796329) false).map Grid.toRows)
private def box18175_12_gram17_left : Option (Grid 12) := box18175_12_gram17_leftRows.map Grid.ofRows
private theorem box18175_12_gram17_left_eq : splitChild? row18175Orientation.signs box18175_12_gram17_run0 0 0 3 10 (-37313270796329) false = box18175_12_gram17_left := by decide +kernel

private def box18175_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_12_gram17_run0 0 0 3 10 (-37313270796329) true).map Grid.toRows)
private def box18175_12_gram17_right : Option (Grid 12) := box18175_12_gram17_rightRows.map Grid.ofRows
private theorem box18175_12_gram17_right_eq : splitChild? row18175Orientation.signs box18175_12_gram17_run0 0 0 3 10 (-37313270796329) true = box18175_12_gram17_right := by decide +kernel

private def box18175_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram17_left.bind (run row18175Orientation.signs 21 0x72812130721032102187829692a3a25387b172b1987172a032a097a372a391a371a370a3a253a041a431))).map Grid.toRows)
private def box18175_12_gram18_run0 : Option (Grid 12) := box18175_12_gram18_run0Rows.map Grid.ofRows
private theorem box18175_12_gram18_run0_eq : (box18175_12_gram17_left.bind (run row18175Orientation.signs 21 0x72812130721032102187829692a3a25387b172b1987172a032a097a372a391a371a370a3a253a041a431)) = box18175_12_gram18_run0 := by decide +kernel

private theorem box18175_12_gram18_run : box18175_12_gram17_left.bind (run row18175Orientation.signs 21 0x72812130721032102187829692a3a25387b172b1987172a032a097a372a391a371a370a3a253a041a431) = box18175_12_gram18_run0 :=
  box18175_12_gram18_run0_eq

def box18175_12_gram18 : Tree 12 := .close 21 0x72812130721032102187829692a3a25387b172b1987172a032a097a372a391a371a370a3a253a041a431
private theorem box18175_12_gram18_checked : box18175_12_gram18.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box18175_12_gram18_run (by decide +kernel)

private def box18175_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram17_right.bind (run row18175Orientation.signs 21 0x21404296928692a38271423121306498986287b172b1827132a0213092a372a371a3a2532153a03132a0))).map Grid.toRows)
private def box18175_12_gram19_run0 : Option (Grid 12) := box18175_12_gram19_run0Rows.map Grid.ofRows
private theorem box18175_12_gram19_run0_eq : (box18175_12_gram17_right.bind (run row18175Orientation.signs 21 0x21404296928692a38271423121306498986287b172b1827132a0213092a372a371a3a2532153a03132a0)) = box18175_12_gram19_run0 := by decide +kernel

private theorem box18175_12_gram19_run : box18175_12_gram17_right.bind (run row18175Orientation.signs 21 0x21404296928692a38271423121306498986287b172b1827132a0213092a372a371a3a2532153a03132a0) = box18175_12_gram19_run0 :=
  box18175_12_gram19_run0_eq

def box18175_12_gram19 : Tree 12 := .close 21 0x21404296928692a38271423121306498986287b172b1827132a0213092a372a371a3a2532153a03132a0
private theorem box18175_12_gram19_checked : box18175_12_gram19.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box18175_12_gram19_run (by decide +kernel)

def box18175_12_gram17 : Tree 12 := .split 6 0xb25192a687b1b1a571a3a051 3 10 (-37313270796329) box18175_12_gram18 box18175_12_gram19
private theorem box18175_12_gram17_checked : box18175_12_gram17.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box18175_12_gram17_run box18175_12_gram17_left_eq box18175_12_gram17_right_eq box18175_12_gram18_checked box18175_12_gram19_checked

def box18175_12_gram13 : Tree 12 := .split 1 0x95a3 1 10 (149302417964750) box18175_12_gram14 box18175_12_gram17
private theorem box18175_12_gram13_checked : box18175_12_gram13.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box18175_12_gram13_run box18175_12_gram13_left_eq box18175_12_gram13_right_eq box18175_12_gram14_checked box18175_12_gram17_checked

def box18175_12_gram7 : Tree 12 := .split 2 0xa8b787b1 3 10 (-48038380108200) box18175_12_gram8 box18175_12_gram13
private theorem box18175_12_gram7_checked : box18175_12_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box18175_12_gram7_run box18175_12_gram7_left_eq box18175_12_gram7_right_eq box18175_12_gram8_checked box18175_12_gram13_checked

private def box18175_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_12_gram6_right.bind (run row18175Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18175_12_gram20_run0 : Option (Grid 12) := box18175_12_gram20_run0Rows.map Grid.ofRows
private theorem box18175_12_gram20_run0_eq : (box18175_12_gram6_right.bind (run row18175Orientation.signs 1 0xa031)) = box18175_12_gram20_run0 := by decide +kernel

private theorem box18175_12_gram20_run : box18175_12_gram6_right.bind (run row18175Orientation.signs 1 0xa031) = box18175_12_gram20_run0 :=
  box18175_12_gram20_run0_eq

def box18175_12_gram20 : Tree 12 := .close 1 0xa031
private theorem box18175_12_gram20_checked : box18175_12_gram20.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box18175_12_gram20_run (by decide +kernel)

def box18175_12_gram6 : Tree 12 := .split 0 0x0 1 10 (169065128619380) box18175_12_gram7 box18175_12_gram20
private theorem box18175_12_gram6_checked : box18175_12_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box18175_12_gram6_run box18175_12_gram6_left_eq box18175_12_gram6_right_eq box18175_12_gram7_checked box18175_12_gram20_checked

def box18175_12_gram4 : Tree 12 := .split 9 0x321021535021213032102153ba71a3212130 3 10 (-69488598731941) box18175_12_gram5 box18175_12_gram6
private theorem box18175_12_gram4_checked : box18175_12_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_12_gram4_run box18175_12_gram4_left_eq box18175_12_gram4_right_eq box18175_12_gram5_checked box18175_12_gram6_checked

def box18175_12_gram0 : Tree 12 := .split 11 0x54324231321021534230213032102153804121303210 1 10 (129539707310120) box18175_12_gram1 box18175_12_gram4
private theorem box18175_12_gram0_checked : box18175_12_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_12_start = true :=
  Tree.checkToFrom_split_eq box18175_12_gram0_run box18175_12_gram0_left_eq box18175_12_gram0_right_eq box18175_12_gram1_checked box18175_12_gram4_checked

def box18175_12 : CoherenceTree 12 := .box box18175_12_gram0

theorem box18175_12_checked : box18175_12.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box18175_12_gram0)
    box18175_12_start_eq box18175_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
