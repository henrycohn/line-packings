module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box18175_11_start : Option (Grid 12) := box18175_11_startRows.map Grid.ofRows
private theorem box18175_11_start_eq : (some (angleStart row18175Pattern row18175Cuts (207851678114774, 208221114021707))) = box18175_11_start := by decide +kernel

private def box18175_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_start.bind (run row18175Orientation.signs 14 0x21303210215354324231213032102153423021303210215321303210))).map Grid.toRows)
private def box18175_11_gram0_run0 : Option (Grid 12) := box18175_11_gram0_run0Rows.map Grid.ofRows
private theorem box18175_11_gram0_run0_eq : (box18175_11_start.bind (run row18175Orientation.signs 14 0x21303210215354324231213032102153423021303210215321303210)) = box18175_11_gram0_run0 := by decide +kernel

private theorem box18175_11_gram0_run : box18175_11_start.bind (run row18175Orientation.signs 14 0x21303210215354324231213032102153423021303210215321303210) = box18175_11_gram0_run0 :=
  box18175_11_gram0_run0_eq

private def box18175_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram0_run0 0 0 1 10 (129237282631046) false).map Grid.toRows)
private def box18175_11_gram0_left : Option (Grid 12) := box18175_11_gram0_leftRows.map Grid.ofRows
private theorem box18175_11_gram0_left_eq : splitChild? row18175Orientation.signs box18175_11_gram0_run0 0 0 1 10 (129237282631046) false = box18175_11_gram0_left := by decide +kernel

private def box18175_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram0_run0 0 0 1 10 (129237282631046) true).map Grid.toRows)
private def box18175_11_gram0_right : Option (Grid 12) := box18175_11_gram0_rightRows.map Grid.ofRows
private theorem box18175_11_gram0_right_eq : splitChild? row18175Orientation.signs box18175_11_gram0_run0 0 0 1 10 (129237282631046) true = box18175_11_gram0_right := by decide +kernel

private def box18175_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram0_left.bind (run row18175Orientation.signs 32 0xba31ba21b321a32121402130321042b8a3b7b3a7b4a5b1a521a5ba73b253b352a432a13282b182a1b431ba21a3212130541042103210a8b7a3b7b3a7a2b5b1a521a5b2a3ba73b352a13287b1b2a1ba21a321502121303210a3b7b3a7a2b521a5ba73b352a132b2a1ba21a3213210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b7b352a132b2a1ba2121303210a3b7b352a152b2a1ba212130321021a5a152b2a121303210))).map Grid.toRows)
private def box18175_11_gram1_run0 : Option (Grid 12) := box18175_11_gram1_run0Rows.map Grid.ofRows
private theorem box18175_11_gram1_run0_eq : (box18175_11_gram0_left.bind (run row18175Orientation.signs 32 0xba31ba21b321a32121402130321042b8a3b7b3a7b4a5b1a521a5ba73b253b352a432a13282b182a1b431ba21a3212130541042103210a8b7a3b7b3a7a2b5b1a521a5b2a3ba73b352a13287b1b2a1ba21a321502121303210a3b7b3a7a2b521a5ba73b352a132b2a1ba21a3213210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b7b352a132b2a1ba2121303210a3b7b352a152b2a1ba212130321021a5a152b2a121303210)) = box18175_11_gram1_run0 := by decide +kernel

private def box18175_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram1_run0.bind (run row18175Orientation.signs 32 0xba31ba21b321a32121402130321042b8a3b7b3a7b4a5b1a521a5ba73b253b352a432a13282b182a1b431ba21a3212130541042103210a8b7a3b7b3a7a2b5b1a521a5b2a3ba73b352a13287b1b2a1ba21a321502121303210a3b7b3a7a2b521a5ba73b352a132b2a1ba21a3213210a3b7b3a7a2b5ba73b352a132b2a1))).map Grid.toRows)
private def box18175_11_gram1_run32 : Option (Grid 12) := box18175_11_gram1_run32Rows.map Grid.ofRows
private theorem box18175_11_gram1_run32_eq : (box18175_11_gram1_run0.bind (run row18175Orientation.signs 32 0xba31ba21b321a32121402130321042b8a3b7b3a7b4a5b1a521a5ba73b253b352a432a13282b182a1b431ba21a3212130541042103210a8b7a3b7b3a7a2b5b1a521a5b2a3ba73b352a13287b1b2a1ba21a321502121303210a3b7b3a7a2b521a5ba73b352a132b2a1ba21a3213210a3b7b3a7a2b5ba73b352a132b2a1)) = box18175_11_gram1_run32 := by decide +kernel

private def box18175_11_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram1_run32.bind (run row18175Orientation.signs 30 0xba31ba21b321a32121402130321042b8a3b7b3a7b4a5b1a521a5ba73b253b352a432a13282b182a1b431ba21a3212130541042103210a8b7a3b7b3a7))).map Grid.toRows)
private def box18175_11_gram1_run64 : Option (Grid 12) := box18175_11_gram1_run64Rows.map Grid.ofRows
private theorem box18175_11_gram1_run64_eq : (box18175_11_gram1_run32.bind (run row18175Orientation.signs 30 0xba31ba21b321a32121402130321042b8a3b7b3a7b4a5b1a521a5ba73b253b352a432a13282b182a1b431ba21a3212130541042103210a8b7a3b7b3a7)) = box18175_11_gram1_run64 := by decide +kernel

private theorem box18175_11_gram1_run : box18175_11_gram0_left.bind (run row18175Orientation.signs 94 0xba31ba21b321a32121402130321042b8a3b7b3a7b4a5b1a521a5ba73b253b352a432a13282b182a1b431ba21a3212130541042103210a8b7a3b7b3a7a2b5b1a521a5b2a3ba73b352a13287b1b2a1ba21a321502121303210a3b7b3a7a2b521a5ba73b352a132b2a1ba21a3213210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b7b352a132b2a1ba2121303210a3b7b352a152b2a1ba212130321021a5a152b2a121303210) = box18175_11_gram1_run64 :=
  run_from_eq row18175Orientation.signs 32 62 0xba31ba21b321a32121402130321042b8a3b7b3a7b4a5b1a521a5ba73b253b352a432a13282b182a1b431ba21a3212130541042103210a8b7a3b7b3a7a2b5b1a521a5b2a3ba73b352a13287b1b2a1ba21a321502121303210a3b7b3a7a2b521a5ba73b352a132b2a1ba21a3213210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b7b352a132b2a1ba2121303210a3b7b352a152b2a1ba212130321021a5a152b2a121303210 box18175_11_gram1_run0_eq (run_from_eq row18175Orientation.signs 32 30 0xba31ba21b321a32121402130321042b8a3b7b3a7b4a5b1a521a5ba73b253b352a432a13282b182a1b431ba21a3212130541042103210a8b7a3b7b3a7a2b5b1a521a5b2a3ba73b352a13287b1b2a1ba21a321502121303210a3b7b3a7a2b521a5ba73b352a132b2a1ba21a3213210a3b7b3a7a2b5ba73b352a132b2a1 box18175_11_gram1_run32_eq (box18175_11_gram1_run64_eq))

def box18175_11_gram1 : Tree 12 := .close 94 0xba31ba21b321a32121402130321042b8a3b7b3a7b4a5b1a521a5ba73b253b352a432a13282b182a1b431ba21a3212130541042103210a8b7a3b7b3a7a2b5b1a521a5b2a3ba73b352a13287b1b2a1ba21a321502121303210a3b7b3a7a2b521a5ba73b352a132b2a1ba21a3213210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a132b2a1ba21a32121303210a3b7b352a132b2a1ba2121303210a3b7b352a152b2a1ba212130321021a5a152b2a121303210
private theorem box18175_11_gram1_checked : box18175_11_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box18175_11_gram1_run (by decide +kernel)

private def box18175_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram0_right.bind (run row18175Orientation.signs 15 0x54103210215321303210502121303210215332102153ba71a34121303210))).map Grid.toRows)
private def box18175_11_gram2_run0 : Option (Grid 12) := box18175_11_gram2_run0Rows.map Grid.ofRows
private theorem box18175_11_gram2_run0_eq : (box18175_11_gram0_right.bind (run row18175Orientation.signs 15 0x54103210215321303210502121303210215332102153ba71a34121303210)) = box18175_11_gram2_run0 := by decide +kernel

private theorem box18175_11_gram2_run : box18175_11_gram0_right.bind (run row18175Orientation.signs 15 0x54103210215321303210502121303210215332102153ba71a34121303210) = box18175_11_gram2_run0 :=
  box18175_11_gram2_run0_eq

private def box18175_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram2_run0 0 0 3 10 (-69452869812194) false).map Grid.toRows)
private def box18175_11_gram2_left : Option (Grid 12) := box18175_11_gram2_leftRows.map Grid.ofRows
private theorem box18175_11_gram2_left_eq : splitChild? row18175Orientation.signs box18175_11_gram2_run0 0 0 3 10 (-69452869812194) false = box18175_11_gram2_left := by decide +kernel

private def box18175_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram2_run0 0 0 3 10 (-69452869812194) true).map Grid.toRows)
private def box18175_11_gram2_right : Option (Grid 12) := box18175_11_gram2_rightRows.map Grid.ofRows
private theorem box18175_11_gram2_right_eq : splitChild? row18175Orientation.signs box18175_11_gram2_run0 0 0 3 10 (-69452869812194) true = box18175_11_gram2_right := by decide +kernel

private def box18175_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram2_left.bind (run row18175Orientation.signs 17 0x72b172817230213032b5b1a5b2a372a387b1a34172a0b3a770a3a043a132a041a431))).map Grid.toRows)
private def box18175_11_gram3_run0 : Option (Grid 12) := box18175_11_gram3_run0Rows.map Grid.ofRows
private theorem box18175_11_gram3_run0_eq : (box18175_11_gram2_left.bind (run row18175Orientation.signs 17 0x72b172817230213032b5b1a5b2a372a387b1a34172a0b3a770a3a043a132a041a431)) = box18175_11_gram3_run0 := by decide +kernel

private theorem box18175_11_gram3_run : box18175_11_gram2_left.bind (run row18175Orientation.signs 17 0x72b172817230213032b5b1a5b2a372a387b1a34172a0b3a770a3a043a132a041a431) = box18175_11_gram3_run0 :=
  box18175_11_gram3_run0_eq

def box18175_11_gram3 : Tree 12 := .close 17 0x72b172817230213032b5b1a5b2a372a387b1a34172a0b3a770a3a043a132a041a431
private theorem box18175_11_gram3_checked : box18175_11_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box18175_11_gram3_run (by decide +kernel)

private theorem box18175_11_gram4_run : box18175_11_gram2_right.bind (run row18175Orientation.signs 0 0x0) = box18175_11_gram2_right :=
  run_from_zero row18175Orientation.signs 0 box18175_11_gram2_right

private def box18175_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram2_right 0 0 1 10 (168729198326376) false).map Grid.toRows)
private def box18175_11_gram4_left : Option (Grid 12) := box18175_11_gram4_leftRows.map Grid.ofRows
private theorem box18175_11_gram4_left_eq : splitChild? row18175Orientation.signs box18175_11_gram2_right 0 0 1 10 (168729198326376) false = box18175_11_gram4_left := by decide +kernel

private def box18175_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram2_right 0 0 1 10 (168729198326376) true).map Grid.toRows)
private def box18175_11_gram4_right : Option (Grid 12) := box18175_11_gram4_rightRows.map Grid.ofRows
private theorem box18175_11_gram4_right_eq : splitChild? row18175Orientation.signs box18175_11_gram2_right 0 0 1 10 (168729198326376) true = box18175_11_gram4_right := by decide +kernel

private def box18175_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram4_left.bind (run row18175Orientation.signs 1 0x87b1))).map Grid.toRows)
private def box18175_11_gram5_run0 : Option (Grid 12) := box18175_11_gram5_run0Rows.map Grid.ofRows
private theorem box18175_11_gram5_run0_eq : (box18175_11_gram4_left.bind (run row18175Orientation.signs 1 0x87b1)) = box18175_11_gram5_run0 := by decide +kernel

private theorem box18175_11_gram5_run : box18175_11_gram4_left.bind (run row18175Orientation.signs 1 0x87b1) = box18175_11_gram5_run0 :=
  box18175_11_gram5_run0_eq

private def box18175_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram5_run0 0 0 3 10 (-47474420108646) false).map Grid.toRows)
private def box18175_11_gram5_left : Option (Grid 12) := box18175_11_gram5_leftRows.map Grid.ofRows
private theorem box18175_11_gram5_left_eq : splitChild? row18175Orientation.signs box18175_11_gram5_run0 0 0 3 10 (-47474420108646) false = box18175_11_gram5_left := by decide +kernel

private def box18175_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram5_run0 0 0 3 10 (-47474420108646) true).map Grid.toRows)
private def box18175_11_gram5_right : Option (Grid 12) := box18175_11_gram5_rightRows.map Grid.ofRows
private theorem box18175_11_gram5_right_eq : splitChild? row18175Orientation.signs box18175_11_gram5_run0 0 0 3 10 (-47474420108646) true = box18175_11_gram5_right := by decide +kernel

private def box18175_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram5_left.bind (run row18175Orientation.signs 8 0xb052b2a37043b3a797a374a372a391a3))).map Grid.toRows)
private def box18175_11_gram6_run0 : Option (Grid 12) := box18175_11_gram6_run0Rows.map Grid.ofRows
private theorem box18175_11_gram6_run0_eq : (box18175_11_gram5_left.bind (run row18175Orientation.signs 8 0xb052b2a37043b3a797a374a372a391a3)) = box18175_11_gram6_run0 := by decide +kernel

private theorem box18175_11_gram6_run : box18175_11_gram5_left.bind (run row18175Orientation.signs 8 0xb052b2a37043b3a797a374a372a391a3) = box18175_11_gram6_run0 :=
  box18175_11_gram6_run0_eq

private def box18175_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram6_run0 0 0 1 10 (148983240478711) false).map Grid.toRows)
private def box18175_11_gram6_left : Option (Grid 12) := box18175_11_gram6_leftRows.map Grid.ofRows
private theorem box18175_11_gram6_left_eq : splitChild? row18175Orientation.signs box18175_11_gram6_run0 0 0 1 10 (148983240478711) false = box18175_11_gram6_left := by decide +kernel

private def box18175_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram6_run0 0 0 1 10 (148983240478711) true).map Grid.toRows)
private def box18175_11_gram6_right : Option (Grid 12) := box18175_11_gram6_rightRows.map Grid.ofRows
private theorem box18175_11_gram6_right_eq : splitChild? row18175Orientation.signs box18175_11_gram6_run0 0 0 1 10 (148983240478711) true = box18175_11_gram6_right := by decide +kernel

private def box18175_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram6_left.bind (run row18175Orientation.signs 32 0x21402130321042b821b88296b2a392a3ba73987287b182b172b1b431ba212130b410b31072103210b3a79286a2b5b1a521a5b2a392a370a3ba739862b05282a19871a051b031ba2150212130b3103210b3a7a2b5b1a521a5b2a392a3ba73b052a8b187b1b031ba212130b3103210a8b7b3a7a2b5b1a5b2a3ba73b052b031b310b3a792a6b1a5b2a3ba73b052b031b310b3a7b1a5b2a3b05287b1b031ba2121303210b3a7b1a5b2a3b073b352ba2172a021303210b3a721a570a3a051ba21))).map Grid.toRows)
private def box18175_11_gram7_run0 : Option (Grid 12) := box18175_11_gram7_run0Rows.map Grid.ofRows
private theorem box18175_11_gram7_run0_eq : (box18175_11_gram6_left.bind (run row18175Orientation.signs 32 0x21402130321042b821b88296b2a392a3ba73987287b182b172b1b431ba212130b410b31072103210b3a79286a2b5b1a521a5b2a392a370a3ba739862b05282a19871a051b031ba2150212130b3103210b3a7a2b5b1a521a5b2a392a3ba73b052a8b187b1b031ba212130b3103210a8b7b3a7a2b5b1a5b2a3ba73b052b031b310b3a792a6b1a5b2a3ba73b052b031b310b3a7b1a5b2a3b05287b1b031ba2121303210b3a7b1a5b2a3b073b352ba2172a021303210b3a721a570a3a051ba21)) = box18175_11_gram7_run0 := by decide +kernel

private def box18175_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram7_run0.bind (run row18175Orientation.signs 32 0x21402130321042b821b88296b2a392a3ba73987287b182b172b1b431ba212130b410b31072103210b3a79286a2b5b1a521a5b2a392a370a3ba739862b05282a19871a051b031ba2150212130b3103210b3a7a2b5b1a521a5b2a392a3ba73b052a8b187b1b031ba212130b3103210a8b7b3a7a2b5b1a5b2a3ba73b052b031))).map Grid.toRows)
private def box18175_11_gram7_run32 : Option (Grid 12) := box18175_11_gram7_run32Rows.map Grid.ofRows
private theorem box18175_11_gram7_run32_eq : (box18175_11_gram7_run0.bind (run row18175Orientation.signs 32 0x21402130321042b821b88296b2a392a3ba73987287b182b172b1b431ba212130b410b31072103210b3a79286a2b5b1a521a5b2a392a370a3ba739862b05282a19871a051b031ba2150212130b3103210b3a7a2b5b1a521a5b2a392a3ba73b052a8b187b1b031ba212130b3103210a8b7b3a7a2b5b1a5b2a3ba73b052b031)) = box18175_11_gram7_run32 := by decide +kernel

private def box18175_11_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram7_run32.bind (run row18175Orientation.signs 31 0x21402130321042b821b88296b2a392a3ba73987287b182b172b1b431ba212130b410b31072103210b3a79286a2b5b1a521a5b2a392a370a3ba739862b052))).map Grid.toRows)
private def box18175_11_gram7_run64 : Option (Grid 12) := box18175_11_gram7_run64Rows.map Grid.ofRows
private theorem box18175_11_gram7_run64_eq : (box18175_11_gram7_run32.bind (run row18175Orientation.signs 31 0x21402130321042b821b88296b2a392a3ba73987287b182b172b1b431ba212130b410b31072103210b3a79286a2b5b1a521a5b2a392a370a3ba739862b052)) = box18175_11_gram7_run64 := by decide +kernel

private theorem box18175_11_gram7_run : box18175_11_gram6_left.bind (run row18175Orientation.signs 95 0x21402130321042b821b88296b2a392a3ba73987287b182b172b1b431ba212130b410b31072103210b3a79286a2b5b1a521a5b2a392a370a3ba739862b05282a19871a051b031ba2150212130b3103210b3a7a2b5b1a521a5b2a392a3ba73b052a8b187b1b031ba212130b3103210a8b7b3a7a2b5b1a5b2a3ba73b052b031b310b3a792a6b1a5b2a3ba73b052b031b310b3a7b1a5b2a3b05287b1b031ba2121303210b3a7b1a5b2a3b073b352ba2172a021303210b3a721a570a3a051ba21) = box18175_11_gram7_run64 :=
  run_from_eq row18175Orientation.signs 32 63 0x21402130321042b821b88296b2a392a3ba73987287b182b172b1b431ba212130b410b31072103210b3a79286a2b5b1a521a5b2a392a370a3ba739862b05282a19871a051b031ba2150212130b3103210b3a7a2b5b1a521a5b2a392a3ba73b052a8b187b1b031ba212130b3103210a8b7b3a7a2b5b1a5b2a3ba73b052b031b310b3a792a6b1a5b2a3ba73b052b031b310b3a7b1a5b2a3b05287b1b031ba2121303210b3a7b1a5b2a3b073b352ba2172a021303210b3a721a570a3a051ba21 box18175_11_gram7_run0_eq (run_from_eq row18175Orientation.signs 32 31 0x21402130321042b821b88296b2a392a3ba73987287b182b172b1b431ba212130b410b31072103210b3a79286a2b5b1a521a5b2a392a370a3ba739862b05282a19871a051b031ba2150212130b3103210b3a7a2b5b1a521a5b2a392a3ba73b052a8b187b1b031ba212130b3103210a8b7b3a7a2b5b1a5b2a3ba73b052b031 box18175_11_gram7_run32_eq (box18175_11_gram7_run64_eq))

def box18175_11_gram7 : Tree 12 := .close 95 0x21402130321042b821b88296b2a392a3ba73987287b182b172b1b431ba212130b410b31072103210b3a79286a2b5b1a521a5b2a392a370a3ba739862b05282a19871a051b031ba2150212130b3103210b3a7a2b5b1a521a5b2a392a3ba73b052a8b187b1b031ba212130b3103210a8b7b3a7a2b5b1a5b2a3ba73b052b031b310b3a792a6b1a5b2a3ba73b052b031b310b3a7b1a5b2a3b05287b1b031ba2121303210b3a7b1a5b2a3b073b352ba2172a021303210b3a721a570a3a051ba21
private theorem box18175_11_gram7_checked : box18175_11_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box18175_11_gram7_run (by decide +kernel)

private def box18175_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram6_right.bind (run row18175Orientation.signs 32 0x10b3b372b05272b17281b2718271324021402130b31042b8b2a7218772b572a37543b05287b175a18271b431b231b03172a042a032a07430b310b3a7b0a7b4a5b1a571a370a3a04354a1ba71a451a041a431))).map Grid.toRows)
private def box18175_11_gram8_run0 : Option (Grid 12) := box18175_11_gram8_run0Rows.map Grid.ofRows
private theorem box18175_11_gram8_run0_eq : (box18175_11_gram6_right.bind (run row18175Orientation.signs 32 0x10b3b372b05272b17281b2718271324021402130b31042b8b2a7218772b572a37543b05287b175a18271b431b231b03172a042a032a07430b310b3a7b0a7b4a5b1a571a370a3a04354a1ba71a451a041a431)) = box18175_11_gram8_run0 := by decide +kernel

private def box18175_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram8_run0.bind (run row18175Orientation.signs 9 0x10b3b372b05272b17281b271827132402140))).map Grid.toRows)
private def box18175_11_gram8_run32 : Option (Grid 12) := box18175_11_gram8_run32Rows.map Grid.ofRows
private theorem box18175_11_gram8_run32_eq : (box18175_11_gram8_run0.bind (run row18175Orientation.signs 9 0x10b3b372b05272b17281b271827132402140)) = box18175_11_gram8_run32 := by decide +kernel

private theorem box18175_11_gram8_run : box18175_11_gram6_right.bind (run row18175Orientation.signs 41 0x10b3b372b05272b17281b2718271324021402130b31042b8b2a7218772b572a37543b05287b175a18271b431b231b03172a042a032a07430b310b3a7b0a7b4a5b1a571a370a3a04354a1ba71a451a041a431) = box18175_11_gram8_run32 :=
  run_from_eq row18175Orientation.signs 32 9 0x10b3b372b05272b17281b2718271324021402130b31042b8b2a7218772b572a37543b05287b175a18271b431b231b03172a042a032a07430b310b3a7b0a7b4a5b1a571a370a3a04354a1ba71a451a041a431 box18175_11_gram8_run0_eq (box18175_11_gram8_run32_eq)

def box18175_11_gram8 : Tree 12 := .close 41 0x10b3b372b05272b17281b2718271324021402130b31042b8b2a7218772b572a37543b05287b175a18271b431b231b03172a042a032a07430b310b3a7b0a7b4a5b1a571a370a3a04354a1ba71a451a041a431
private theorem box18175_11_gram8_checked : box18175_11_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box18175_11_gram8_run (by decide +kernel)

def box18175_11_gram6 : Tree 12 := .split 8 0xb052b2a37043b3a797a374a372a391a3 1 10 (148983240478711) box18175_11_gram7 box18175_11_gram8
private theorem box18175_11_gram6_checked : box18175_11_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box18175_11_gram6_run box18175_11_gram6_left_eq box18175_11_gram6_right_eq box18175_11_gram7_checked box18175_11_gram8_checked

private def box18175_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram5_right.bind (run row18175Orientation.signs 10 0x92a6a69292a6a69292a6a69292a692a3a453a253))).map Grid.toRows)
private def box18175_11_gram9_run0 : Option (Grid 12) := box18175_11_gram9_run0Rows.map Grid.ofRows
private theorem box18175_11_gram9_run0_eq : (box18175_11_gram5_right.bind (run row18175Orientation.signs 10 0x92a6a69292a6a69292a6a69292a692a3a453a253)) = box18175_11_gram9_run0 := by decide +kernel

private theorem box18175_11_gram9_run : box18175_11_gram5_right.bind (run row18175Orientation.signs 10 0x92a6a69292a6a69292a6a69292a692a3a453a253) = box18175_11_gram9_run0 :=
  box18175_11_gram9_run0_eq

private def box18175_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram9_run0 0 0 1 10 (148983240478711) false).map Grid.toRows)
private def box18175_11_gram9_left : Option (Grid 12) := box18175_11_gram9_leftRows.map Grid.ofRows
private theorem box18175_11_gram9_left_eq : splitChild? row18175Orientation.signs box18175_11_gram9_run0 0 0 1 10 (148983240478711) false = box18175_11_gram9_left := by decide +kernel

private def box18175_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram9_run0 0 0 1 10 (148983240478711) true).map Grid.toRows)
private def box18175_11_gram9_right : Option (Grid 12) := box18175_11_gram9_rightRows.map Grid.ofRows
private theorem box18175_11_gram9_right_eq : splitChild? row18175Orientation.signs box18175_11_gram9_run0 0 0 1 10 (148983240478711) true = box18175_11_gram9_right := by decide +kernel

private def box18175_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram9_left.bind (run row18175Orientation.signs 32 0xa084a873a853804387428342a4327432803287b172b18271a0514231a3218321502121402130721032104296b1a5839492a370a3a253986287b172b18271a051ba21502164a03240214021304210321092a64296b1a521a592a3a253a6926052a43287b172b1b2a1a051a041ba21502164a021304210321092a6b1a521a592a372a3a25365a2a6926052a432a051a041ba21502121304210321092a621a592a3a25365a2a692a43221304210321021a592a3a2532130321021a5a051a431))).map Grid.toRows)
private def box18175_11_gram10_run0 : Option (Grid 12) := box18175_11_gram10_run0Rows.map Grid.ofRows
private theorem box18175_11_gram10_run0_eq : (box18175_11_gram9_left.bind (run row18175Orientation.signs 32 0xa084a873a853804387428342a4327432803287b172b18271a0514231a3218321502121402130721032104296b1a5839492a370a3a253986287b172b18271a051ba21502164a03240214021304210321092a64296b1a521a592a3a253a6926052a43287b172b1b2a1a051a041ba21502164a021304210321092a6b1a521a592a372a3a25365a2a6926052a432a051a041ba21502121304210321092a621a592a3a25365a2a692a43221304210321021a592a3a2532130321021a5a051a431)) = box18175_11_gram10_run0 := by decide +kernel

private def box18175_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram10_run0.bind (run row18175Orientation.signs 32 0xa084a873a853804387428342a4327432803287b172b18271a0514231a3218321502121402130721032104296b1a5839492a370a3a253986287b172b18271a051ba21502164a03240214021304210321092a64296b1a521a592a3a253a6926052a43287b172b1b2a1a051a041ba21502164a021304210321092a6b1a521a5))).map Grid.toRows)
private def box18175_11_gram10_run32 : Option (Grid 12) := box18175_11_gram10_run32Rows.map Grid.ofRows
private theorem box18175_11_gram10_run32_eq : (box18175_11_gram10_run0.bind (run row18175Orientation.signs 32 0xa084a873a853804387428342a4327432803287b172b18271a0514231a3218321502121402130721032104296b1a5839492a370a3a253986287b172b18271a051ba21502164a03240214021304210321092a64296b1a521a592a3a253a6926052a43287b172b1b2a1a051a041ba21502164a021304210321092a6b1a521a5)) = box18175_11_gram10_run32 := by decide +kernel

private def box18175_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram10_run32.bind (run row18175Orientation.signs 31 0xa084a873a853804387428342a4327432803287b172b18271a0514231a3218321502121402130721032104296b1a5839492a370a3a253986287b172b18271))).map Grid.toRows)
private def box18175_11_gram10_run64 : Option (Grid 12) := box18175_11_gram10_run64Rows.map Grid.ofRows
private theorem box18175_11_gram10_run64_eq : (box18175_11_gram10_run32.bind (run row18175Orientation.signs 31 0xa084a873a853804387428342a4327432803287b172b18271a0514231a3218321502121402130721032104296b1a5839492a370a3a253986287b172b18271)) = box18175_11_gram10_run64 := by decide +kernel

private theorem box18175_11_gram10_run : box18175_11_gram9_left.bind (run row18175Orientation.signs 95 0xa084a873a853804387428342a4327432803287b172b18271a0514231a3218321502121402130721032104296b1a5839492a370a3a253986287b172b18271a051ba21502164a03240214021304210321092a64296b1a521a592a3a253a6926052a43287b172b1b2a1a051a041ba21502164a021304210321092a6b1a521a592a372a3a25365a2a6926052a432a051a041ba21502121304210321092a621a592a3a25365a2a692a43221304210321021a592a3a2532130321021a5a051a431) = box18175_11_gram10_run64 :=
  run_from_eq row18175Orientation.signs 32 63 0xa084a873a853804387428342a4327432803287b172b18271a0514231a3218321502121402130721032104296b1a5839492a370a3a253986287b172b18271a051ba21502164a03240214021304210321092a64296b1a521a592a3a253a6926052a43287b172b1b2a1a051a041ba21502164a021304210321092a6b1a521a592a372a3a25365a2a6926052a432a051a041ba21502121304210321092a621a592a3a25365a2a692a43221304210321021a592a3a2532130321021a5a051a431 box18175_11_gram10_run0_eq (run_from_eq row18175Orientation.signs 32 31 0xa084a873a853804387428342a4327432803287b172b18271a0514231a3218321502121402130721032104296b1a5839492a370a3a253986287b172b18271a051ba21502164a03240214021304210321092a64296b1a521a592a3a253a6926052a43287b172b1b2a1a051a041ba21502164a021304210321092a6b1a521a5 box18175_11_gram10_run32_eq (box18175_11_gram10_run64_eq))

def box18175_11_gram10 : Tree 12 := .close 95 0xa084a873a853804387428342a4327432803287b172b18271a0514231a3218321502121402130721032104296b1a5839492a370a3a253986287b172b18271a051ba21502164a03240214021304210321092a64296b1a521a592a3a253a6926052a43287b172b1b2a1a051a041ba21502164a021304210321092a6b1a521a592a372a3a25365a2a6926052a432a051a041ba21502121304210321092a621a592a3a25365a2a692a43221304210321021a592a3a2532130321021a5a051a431
private theorem box18175_11_gram10_checked : box18175_11_gram10.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box18175_11_gram10_run (by decide +kernel)

private def box18175_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram9_right.bind (run row18175Orientation.signs 16 0xa051502132a0213092a372a3a253215387b132a0b1a554a1a451a051a041a431))).map Grid.toRows)
private def box18175_11_gram11_run0 : Option (Grid 12) := box18175_11_gram11_run0Rows.map Grid.ofRows
private theorem box18175_11_gram11_run0_eq : (box18175_11_gram9_right.bind (run row18175Orientation.signs 16 0xa051502132a0213092a372a3a253215387b132a0b1a554a1a451a051a041a431)) = box18175_11_gram11_run0 := by decide +kernel

private theorem box18175_11_gram11_run : box18175_11_gram9_right.bind (run row18175Orientation.signs 16 0xa051502132a0213092a372a3a253215387b132a0b1a554a1a451a051a041a431) = box18175_11_gram11_run0 :=
  box18175_11_gram11_run0_eq

private def box18175_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram11_run0 0 0 3 10 (-36485195256872) false).map Grid.toRows)
private def box18175_11_gram11_left : Option (Grid 12) := box18175_11_gram11_leftRows.map Grid.ofRows
private theorem box18175_11_gram11_left_eq : splitChild? row18175Orientation.signs box18175_11_gram11_run0 0 0 3 10 (-36485195256872) false = box18175_11_gram11_left := by decide +kernel

private def box18175_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_11_gram11_run0 0 0 3 10 (-36485195256872) true).map Grid.toRows)
private def box18175_11_gram11_right : Option (Grid 12) := box18175_11_gram11_rightRows.map Grid.ofRows
private theorem box18175_11_gram11_right_eq : splitChild? row18175Orientation.signs box18175_11_gram11_run0 0 0 3 10 (-36485195256872) true = box18175_11_gram11_right := by decide +kernel

private def box18175_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram11_left.bind (run row18175Orientation.signs 27 0x92878296928692a3a253986287b172b19871827172a032a0213092a697a392a391a371a370a3a253a69272b1b251a041a43132a02130))).map Grid.toRows)
private def box18175_11_gram12_run0 : Option (Grid 12) := box18175_11_gram12_run0Rows.map Grid.ofRows
private theorem box18175_11_gram12_run0_eq : (box18175_11_gram11_left.bind (run row18175Orientation.signs 27 0x92878296928692a3a253986287b172b19871827172a032a0213092a697a392a391a371a370a3a253a69272b1b251a041a43132a02130)) = box18175_11_gram12_run0 := by decide +kernel

private theorem box18175_11_gram12_run : box18175_11_gram11_left.bind (run row18175Orientation.signs 27 0x92878296928692a3a253986287b172b19871827172a032a0213092a697a392a391a371a370a3a253a69272b1b251a041a43132a02130) = box18175_11_gram12_run0 :=
  box18175_11_gram12_run0_eq

def box18175_11_gram12 : Tree 12 := .close 27 0x92878296928692a3a253986287b172b19871827172a032a0213092a697a392a391a371a370a3a253a69272b1b251a041a43132a02130
private theorem box18175_11_gram12_checked : box18175_11_gram12.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box18175_11_gram12_run (by decide +kernel)

private def box18175_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram11_right.bind (run row18175Orientation.signs 32 0x928692a3a273987298627281827132a0213092a68296935497a395a392a372a3a253a69287b172b154a1b251a051502132a02130935495a392a371a3a453a253215332a0))).map Grid.toRows)
private def box18175_11_gram13_run0 : Option (Grid 12) := box18175_11_gram13_run0Rows.map Grid.ofRows
private theorem box18175_11_gram13_run0_eq : (box18175_11_gram11_right.bind (run row18175Orientation.signs 32 0x928692a3a273987298627281827132a0213092a68296935497a395a392a372a3a253a69287b172b154a1b251a051502132a02130935495a392a371a3a453a253215332a0)) = box18175_11_gram13_run0 := by decide +kernel

private def box18175_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram13_run0.bind (run row18175Orientation.signs 2 0x928692a3))).map Grid.toRows)
private def box18175_11_gram13_run32 : Option (Grid 12) := box18175_11_gram13_run32Rows.map Grid.ofRows
private theorem box18175_11_gram13_run32_eq : (box18175_11_gram13_run0.bind (run row18175Orientation.signs 2 0x928692a3)) = box18175_11_gram13_run32 := by decide +kernel

private theorem box18175_11_gram13_run : box18175_11_gram11_right.bind (run row18175Orientation.signs 34 0x928692a3a273987298627281827132a0213092a68296935497a395a392a372a3a253a69287b172b154a1b251a051502132a02130935495a392a371a3a453a253215332a0) = box18175_11_gram13_run32 :=
  run_from_eq row18175Orientation.signs 32 2 0x928692a3a273987298627281827132a0213092a68296935497a395a392a372a3a253a69287b172b154a1b251a051502132a02130935495a392a371a3a453a253215332a0 box18175_11_gram13_run0_eq (box18175_11_gram13_run32_eq)

def box18175_11_gram13 : Tree 12 := .close 34 0x928692a3a273987298627281827132a0213092a68296935497a395a392a372a3a253a69287b172b154a1b251a051502132a02130935495a392a371a3a453a253215332a0
private theorem box18175_11_gram13_checked : box18175_11_gram13.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box18175_11_gram13_run (by decide +kernel)

def box18175_11_gram11 : Tree 12 := .split 16 0xa051502132a0213092a372a3a253215387b132a0b1a554a1a451a051a041a431 3 10 (-36485195256872) box18175_11_gram12 box18175_11_gram13
private theorem box18175_11_gram11_checked : box18175_11_gram11.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box18175_11_gram11_run box18175_11_gram11_left_eq box18175_11_gram11_right_eq box18175_11_gram12_checked box18175_11_gram13_checked

def box18175_11_gram9 : Tree 12 := .split 10 0x92a6a69292a6a69292a6a69292a692a3a453a253 1 10 (148983240478711) box18175_11_gram10 box18175_11_gram11
private theorem box18175_11_gram9_checked : box18175_11_gram9.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box18175_11_gram9_run box18175_11_gram9_left_eq box18175_11_gram9_right_eq box18175_11_gram10_checked box18175_11_gram11_checked

def box18175_11_gram5 : Tree 12 := .split 1 0x87b1 3 10 (-47474420108646) box18175_11_gram6 box18175_11_gram9
private theorem box18175_11_gram5_checked : box18175_11_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box18175_11_gram5_run box18175_11_gram5_left_eq box18175_11_gram5_right_eq box18175_11_gram6_checked box18175_11_gram9_checked

private def box18175_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_11_gram4_right.bind (run row18175Orientation.signs 25 0x429692a3a253a34164a042a032a0a690a13092a690a46052a451a341a0419041a431a13050a491a390a3a043a451a041a431))).map Grid.toRows)
private def box18175_11_gram14_run0 : Option (Grid 12) := box18175_11_gram14_run0Rows.map Grid.ofRows
private theorem box18175_11_gram14_run0_eq : (box18175_11_gram4_right.bind (run row18175Orientation.signs 25 0x429692a3a253a34164a042a032a0a690a13092a690a46052a451a341a0419041a431a13050a491a390a3a043a451a041a431)) = box18175_11_gram14_run0 := by decide +kernel

private theorem box18175_11_gram14_run : box18175_11_gram4_right.bind (run row18175Orientation.signs 25 0x429692a3a253a34164a042a032a0a690a13092a690a46052a451a341a0419041a431a13050a491a390a3a043a451a041a431) = box18175_11_gram14_run0 :=
  box18175_11_gram14_run0_eq

def box18175_11_gram14 : Tree 12 := .close 25 0x429692a3a253a34164a042a032a0a690a13092a690a46052a451a341a0419041a431a13050a491a390a3a043a451a041a431
private theorem box18175_11_gram14_checked : box18175_11_gram14.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box18175_11_gram14_run (by decide +kernel)

def box18175_11_gram4 : Tree 12 := .split 0 0x0 1 10 (168729198326376) box18175_11_gram5 box18175_11_gram14
private theorem box18175_11_gram4_checked : box18175_11_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box18175_11_gram4_run box18175_11_gram4_left_eq box18175_11_gram4_right_eq box18175_11_gram5_checked box18175_11_gram14_checked

def box18175_11_gram2 : Tree 12 := .split 15 0x54103210215321303210502121303210215332102153ba71a34121303210 3 10 (-69452869812194) box18175_11_gram3 box18175_11_gram4
private theorem box18175_11_gram2_checked : box18175_11_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_11_gram2_run box18175_11_gram2_left_eq box18175_11_gram2_right_eq box18175_11_gram3_checked box18175_11_gram4_checked

def box18175_11_gram0 : Tree 12 := .split 14 0x21303210215354324231213032102153423021303210215321303210 1 10 (129237282631046) box18175_11_gram1 box18175_11_gram2
private theorem box18175_11_gram0_checked : box18175_11_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_11_start = true :=
  Tree.checkToFrom_split_eq box18175_11_gram0_run box18175_11_gram0_left_eq box18175_11_gram0_right_eq box18175_11_gram1_checked box18175_11_gram2_checked

def box18175_11 : CoherenceTree 12 := .box box18175_11_gram0

theorem box18175_11_checked : box18175_11.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box18175_11_gram0)
    box18175_11_start_eq box18175_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
