module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18175 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18175_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18175Pattern row18175Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box18175_8_start : Option (Grid 12) := box18175_8_startRows.map Grid.ofRows
private theorem box18175_8_start_eq : (some (angleStart row18175Pattern row18175Cuts (206743370393976, 207112806300908))) = box18175_8_start := by decide +kernel

private def box18175_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_start.bind (run row18175Orientation.signs 15 0x2130321021534231213032102153423021303210215387b1804121303210))).map Grid.toRows)
private def box18175_8_gram0_run0 : Option (Grid 12) := box18175_8_gram0_run0Rows.map Grid.ofRows
private theorem box18175_8_gram0_run0_eq : (box18175_8_start.bind (run row18175Orientation.signs 15 0x2130321021534231213032102153423021303210215387b1804121303210)) = box18175_8_gram0_run0 := by decide +kernel

private theorem box18175_8_gram0_run : box18175_8_start.bind (run row18175Orientation.signs 15 0x2130321021534231213032102153423021303210215387b1804121303210) = box18175_8_gram0_run0 :=
  box18175_8_gram0_run0_eq

private def box18175_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram0_run0 0 0 1 10 (128326582934016) false).map Grid.toRows)
private def box18175_8_gram0_left : Option (Grid 12) := box18175_8_gram0_leftRows.map Grid.ofRows
private theorem box18175_8_gram0_left_eq : splitChild? row18175Orientation.signs box18175_8_gram0_run0 0 0 1 10 (128326582934016) false = box18175_8_gram0_left := by decide +kernel

private def box18175_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram0_run0 0 0 1 10 (128326582934016) true).map Grid.toRows)
private def box18175_8_gram0_right : Option (Grid 12) := box18175_8_gram0_rightRows.map Grid.ofRows
private theorem box18175_8_gram0_right_eq : splitChild? row18175Orientation.signs box18175_8_gram0_run0 0 0 1 10 (128326582934016) true = box18175_8_gram0_right := by decide +kernel

private def box18175_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram0_left.bind (run row18175Orientation.signs 32 0x21a5a2b3ba73b352ba32b2a1a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5a152b2a1))).map Grid.toRows)
private def box18175_8_gram1_run0 : Option (Grid 12) := box18175_8_gram1_run0Rows.map Grid.ofRows
private theorem box18175_8_gram1_run0_eq : (box18175_8_gram0_left.bind (run row18175Orientation.signs 32 0x21a5a2b3ba73b352ba32b2a1a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5a152b2a1)) = box18175_8_gram1_run0 := by decide +kernel

private theorem box18175_8_gram1_run : box18175_8_gram0_left.bind (run row18175Orientation.signs 32 0x21a5a2b3ba73b352ba32b2a1a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5a152b2a1) = box18175_8_gram1_run0 :=
  box18175_8_gram1_run0_eq

def box18175_8_gram1 : Tree 12 := .close 32 0x21a5a2b3ba73b352ba32b2a1a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5a152b2a1
private theorem box18175_8_gram1_checked : box18175_8_gram1.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box18175_8_gram1_run (by decide +kernel)

private def box18175_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram0_right.bind (run row18175Orientation.signs 17 0x5021213032102153213032102153213032102153213032102153ba71a34121303210))).map Grid.toRows)
private def box18175_8_gram2_run0 : Option (Grid 12) := box18175_8_gram2_run0Rows.map Grid.ofRows
private theorem box18175_8_gram2_run0_eq : (box18175_8_gram0_right.bind (run row18175Orientation.signs 17 0x5021213032102153213032102153213032102153213032102153ba71a34121303210)) = box18175_8_gram2_run0 := by decide +kernel

private theorem box18175_8_gram2_run : box18175_8_gram0_right.bind (run row18175Orientation.signs 17 0x5021213032102153213032102153213032102153213032102153ba71a34121303210) = box18175_8_gram2_run0 :=
  box18175_8_gram2_run0_eq

private def box18175_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram2_run0 0 0 3 10 (-69345233303958) false).map Grid.toRows)
private def box18175_8_gram2_left : Option (Grid 12) := box18175_8_gram2_leftRows.map Grid.ofRows
private theorem box18175_8_gram2_left_eq : splitChild? row18175Orientation.signs box18175_8_gram2_run0 0 0 3 10 (-69345233303958) false = box18175_8_gram2_left := by decide +kernel

private def box18175_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram2_run0 0 0 3 10 (-69345233303958) true).map Grid.toRows)
private def box18175_8_gram2_right : Option (Grid 12) := box18175_8_gram2_rightRows.map Grid.ofRows
private theorem box18175_8_gram2_right_eq : splitChild? row18175Orientation.signs box18175_8_gram2_run0 0 0 3 10 (-69345233303958) true = box18175_8_gram2_right := by decide +kernel

private def box18175_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram2_left.bind (run row18175Orientation.signs 21 0xb281b271827187217230213032b5b2a372a387b18271a34172a07230b3a7b1a570a3a043a132a041a431))).map Grid.toRows)
private def box18175_8_gram3_run0 : Option (Grid 12) := box18175_8_gram3_run0Rows.map Grid.ofRows
private theorem box18175_8_gram3_run0_eq : (box18175_8_gram2_left.bind (run row18175Orientation.signs 21 0xb281b271827187217230213032b5b2a372a387b18271a34172a07230b3a7b1a570a3a043a132a041a431)) = box18175_8_gram3_run0 := by decide +kernel

private theorem box18175_8_gram3_run : box18175_8_gram2_left.bind (run row18175Orientation.signs 21 0xb281b271827187217230213032b5b2a372a387b18271a34172a07230b3a7b1a570a3a043a132a041a431) = box18175_8_gram3_run0 :=
  box18175_8_gram3_run0_eq

def box18175_8_gram3 : Tree 12 := .close 21 0xb281b271827187217230213032b5b2a372a387b18271a34172a07230b3a7b1a570a3a043a132a041a431
private theorem box18175_8_gram3_checked : box18175_8_gram3.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box18175_8_gram3_run (by decide +kernel)

private theorem box18175_8_gram4_run : box18175_8_gram2_right.bind (run row18175Orientation.signs 0 0x0) = box18175_8_gram2_right :=
  run_from_zero row18175Orientation.signs 0 box18175_8_gram2_right

private def box18175_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram2_right 0 0 1 10 (167719694617462) false).map Grid.toRows)
private def box18175_8_gram4_left : Option (Grid 12) := box18175_8_gram4_leftRows.map Grid.ofRows
private theorem box18175_8_gram4_left_eq : splitChild? row18175Orientation.signs box18175_8_gram2_right 0 0 1 10 (167719694617462) false = box18175_8_gram4_left := by decide +kernel

private def box18175_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram2_right 0 0 1 10 (167719694617462) true).map Grid.toRows)
private def box18175_8_gram4_right : Option (Grid 12) := box18175_8_gram4_rightRows.map Grid.ofRows
private theorem box18175_8_gram4_right_eq : splitChild? row18175Orientation.signs box18175_8_gram2_right 0 0 1 10 (167719694617462) true = box18175_8_gram4_right := by decide +kernel

private def box18175_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram4_left.bind (run row18175Orientation.signs 3 0x87b1b1a5ba21))).map Grid.toRows)
private def box18175_8_gram5_run0 : Option (Grid 12) := box18175_8_gram5_run0Rows.map Grid.ofRows
private theorem box18175_8_gram5_run0_eq : (box18175_8_gram4_left.bind (run row18175Orientation.signs 3 0x87b1b1a5ba21)) = box18175_8_gram5_run0 := by decide +kernel

private theorem box18175_8_gram5_run : box18175_8_gram4_left.bind (run row18175Orientation.signs 3 0x87b1b1a5ba21) = box18175_8_gram5_run0 :=
  box18175_8_gram5_run0_eq

private def box18175_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram5_run0 0 0 3 10 (-45788133851025) false).map Grid.toRows)
private def box18175_8_gram5_left : Option (Grid 12) := box18175_8_gram5_leftRows.map Grid.ofRows
private theorem box18175_8_gram5_left_eq : splitChild? row18175Orientation.signs box18175_8_gram5_run0 0 0 3 10 (-45788133851025) false = box18175_8_gram5_left := by decide +kernel

private def box18175_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram5_run0 0 0 3 10 (-45788133851025) true).map Grid.toRows)
private def box18175_8_gram5_right : Option (Grid 12) := box18175_8_gram5_rightRows.map Grid.ofRows
private theorem box18175_8_gram5_right_eq : splitChild? row18175Orientation.signs box18175_8_gram5_run0 0 0 3 10 (-45788133851025) true = box18175_8_gram5_right := by decide +kernel

private def box18175_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram5_left.bind (run row18175Orientation.signs 2 0x97a391a3))).map Grid.toRows)
private def box18175_8_gram6_run0 : Option (Grid 12) := box18175_8_gram6_run0Rows.map Grid.ofRows
private theorem box18175_8_gram6_run0_eq : (box18175_8_gram5_left.bind (run row18175Orientation.signs 2 0x97a391a3)) = box18175_8_gram6_run0 := by decide +kernel

private theorem box18175_8_gram6_run : box18175_8_gram5_left.bind (run row18175Orientation.signs 2 0x97a391a3) = box18175_8_gram6_run0 :=
  box18175_8_gram6_run0_eq

private def box18175_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram6_run0 0 0 1 10 (148023138775739) false).map Grid.toRows)
private def box18175_8_gram6_left : Option (Grid 12) := box18175_8_gram6_leftRows.map Grid.ofRows
private theorem box18175_8_gram6_left_eq : splitChild? row18175Orientation.signs box18175_8_gram6_run0 0 0 1 10 (148023138775739) false = box18175_8_gram6_left := by decide +kernel

private def box18175_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram6_run0 0 0 1 10 (148023138775739) true).map Grid.toRows)
private def box18175_8_gram6_right : Option (Grid 12) := box18175_8_gram6_rightRows.map Grid.ofRows
private theorem box18175_8_gram6_right_eq : splitChild? row18175Orientation.signs box18175_8_gram6_run0 0 0 1 10 (148023138775739) true = box18175_8_gram6_right := by decide +kernel

private def box18175_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram6_left.bind (run row18175Orientation.signs 32 0xa831a821832121402130a8204210321042b821b88296a2b5b2a392a3ba73a8b182b180b182a19871a051b431b3103210b3a7a2b5b1a5b2a3ba73a873b352b05287b1b2a1b031ba21502121303210a8b783b7b3a7b0a7b1a521a570a3b352b2a1a051ba21))).map Grid.toRows)
private def box18175_8_gram7_run0 : Option (Grid 12) := box18175_8_gram7_run0Rows.map Grid.ofRows
private theorem box18175_8_gram7_run0_eq : (box18175_8_gram6_left.bind (run row18175Orientation.signs 32 0xa831a821832121402130a8204210321042b821b88296a2b5b2a392a3ba73a8b182b180b182a19871a051b431b3103210b3a7a2b5b1a5b2a3ba73a873b352b05287b1b2a1b031ba21502121303210a8b783b7b3a7b0a7b1a521a570a3b352b2a1a051ba21)) = box18175_8_gram7_run0 := by decide +kernel

private def box18175_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram7_run0.bind (run row18175Orientation.signs 18 0xa831a821832121402130a8204210321042b821b88296a2b5b2a392a3ba73a8b182b180b1))).map Grid.toRows)
private def box18175_8_gram7_run32 : Option (Grid 12) := box18175_8_gram7_run32Rows.map Grid.ofRows
private theorem box18175_8_gram7_run32_eq : (box18175_8_gram7_run0.bind (run row18175Orientation.signs 18 0xa831a821832121402130a8204210321042b821b88296a2b5b2a392a3ba73a8b182b180b1)) = box18175_8_gram7_run32 := by decide +kernel

private theorem box18175_8_gram7_run : box18175_8_gram6_left.bind (run row18175Orientation.signs 50 0xa831a821832121402130a8204210321042b821b88296a2b5b2a392a3ba73a8b182b180b182a19871a051b431b3103210b3a7a2b5b1a5b2a3ba73a873b352b05287b1b2a1b031ba21502121303210a8b783b7b3a7b0a7b1a521a570a3b352b2a1a051ba21) = box18175_8_gram7_run32 :=
  run_from_eq row18175Orientation.signs 32 18 0xa831a821832121402130a8204210321042b821b88296a2b5b2a392a3ba73a8b182b180b182a19871a051b431b3103210b3a7a2b5b1a5b2a3ba73a873b352b05287b1b2a1b031ba21502121303210a8b783b7b3a7b0a7b1a521a570a3b352b2a1a051ba21 box18175_8_gram7_run0_eq (box18175_8_gram7_run32_eq)

def box18175_8_gram7 : Tree 12 := .close 50 0xa831a821832121402130a8204210321042b821b88296a2b5b2a392a3ba73a8b182b180b182a19871a051b431b3103210b3a7a2b5b1a5b2a3ba73a873b352b05287b1b2a1b031ba21502121303210a8b783b7b3a7b0a7b1a521a570a3b352b2a1a051ba21
private theorem box18175_8_gram7_checked : box18175_8_gram7.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box18175_8_gram7_run (by decide +kernel)

private def box18175_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram6_right.bind (run row18175Orientation.signs 32 0x72b17281827121303210b2a72187829672b5b1a592a372a3ba737543b35287b175b182b198718271b23172a032a07430b3a7b1a574a391a371a370a354a1ba71a451a051a041a431))).map Grid.toRows)
private def box18175_8_gram8_run0 : Option (Grid 12) := box18175_8_gram8_run0Rows.map Grid.ofRows
private theorem box18175_8_gram8_run0_eq : (box18175_8_gram6_right.bind (run row18175Orientation.signs 32 0x72b17281827121303210b2a72187829672b5b1a592a372a3ba737543b35287b175b182b198718271b23172a032a07430b3a7b1a574a391a371a370a354a1ba71a451a051a041a431)) = box18175_8_gram8_run0 := by decide +kernel

private def box18175_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram8_run0.bind (run row18175Orientation.signs 4 0x72b1728182712130))).map Grid.toRows)
private def box18175_8_gram8_run32 : Option (Grid 12) := box18175_8_gram8_run32Rows.map Grid.ofRows
private theorem box18175_8_gram8_run32_eq : (box18175_8_gram8_run0.bind (run row18175Orientation.signs 4 0x72b1728182712130)) = box18175_8_gram8_run32 := by decide +kernel

private theorem box18175_8_gram8_run : box18175_8_gram6_right.bind (run row18175Orientation.signs 36 0x72b17281827121303210b2a72187829672b5b1a592a372a3ba737543b35287b175b182b198718271b23172a032a07430b3a7b1a574a391a371a370a354a1ba71a451a051a041a431) = box18175_8_gram8_run32 :=
  run_from_eq row18175Orientation.signs 32 4 0x72b17281827121303210b2a72187829672b5b1a592a372a3ba737543b35287b175b182b198718271b23172a032a07430b3a7b1a574a391a371a370a354a1ba71a451a051a041a431 box18175_8_gram8_run0_eq (box18175_8_gram8_run32_eq)

def box18175_8_gram8 : Tree 12 := .close 36 0x72b17281827121303210b2a72187829672b5b1a592a372a3ba737543b35287b175b182b198718271b23172a032a07430b3a7b1a574a391a371a370a354a1ba71a451a051a041a431
private theorem box18175_8_gram8_checked : box18175_8_gram8.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box18175_8_gram8_run (by decide +kernel)

def box18175_8_gram6 : Tree 12 := .split 2 0x97a391a3 1 10 (148023138775739) box18175_8_gram7 box18175_8_gram8
private theorem box18175_8_gram6_checked : box18175_8_gram6.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box18175_8_gram6_run box18175_8_gram6_left_eq box18175_8_gram6_right_eq box18175_8_gram7_checked box18175_8_gram8_checked

private def box18175_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram5_right.bind (run row18175Orientation.signs 3 0x92a672a3a253))).map Grid.toRows)
private def box18175_8_gram9_run0 : Option (Grid 12) := box18175_8_gram9_run0Rows.map Grid.ofRows
private theorem box18175_8_gram9_run0_eq : (box18175_8_gram5_right.bind (run row18175Orientation.signs 3 0x92a672a3a253)) = box18175_8_gram9_run0 := by decide +kernel

private theorem box18175_8_gram9_run : box18175_8_gram5_right.bind (run row18175Orientation.signs 3 0x92a672a3a253) = box18175_8_gram9_run0 :=
  box18175_8_gram9_run0_eq

private def box18175_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram9_run0 0 0 1 10 (148023138775739) false).map Grid.toRows)
private def box18175_8_gram9_left : Option (Grid 12) := box18175_8_gram9_leftRows.map Grid.ofRows
private theorem box18175_8_gram9_left_eq : splitChild? row18175Orientation.signs box18175_8_gram9_run0 0 0 1 10 (148023138775739) false = box18175_8_gram9_left := by decide +kernel

private def box18175_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram9_run0 0 0 1 10 (148023138775739) true).map Grid.toRows)
private def box18175_8_gram9_right : Option (Grid 12) := box18175_8_gram9_rightRows.map Grid.ofRows
private theorem box18175_8_gram9_right_eq : splitChild? row18175Orientation.signs box18175_8_gram9_run0 0 0 1 10 (148023138775739) true = box18175_8_gram9_right := by decide +kernel

private def box18175_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram9_left.bind (run row18175Orientation.signs 16 0xa273728121303210829692a321a3a25387b172b1b2a121303210b1a521a5ba21))).map Grid.toRows)
private def box18175_8_gram10_run0 : Option (Grid 12) := box18175_8_gram10_run0Rows.map Grid.ofRows
private theorem box18175_8_gram10_run0_eq : (box18175_8_gram9_left.bind (run row18175Orientation.signs 16 0xa273728121303210829692a321a3a25387b172b1b2a121303210b1a521a5ba21)) = box18175_8_gram10_run0 := by decide +kernel

private theorem box18175_8_gram10_run : box18175_8_gram9_left.bind (run row18175Orientation.signs 16 0xa273728121303210829692a321a3a25387b172b1b2a121303210b1a521a5ba21) = box18175_8_gram10_run0 :=
  box18175_8_gram10_run0_eq

def box18175_8_gram10 : Tree 12 := .close 16 0xa273728121303210829692a321a3a25387b172b1b2a121303210b1a521a5ba21
private theorem box18175_8_gram10_checked : box18175_8_gram10.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box18175_8_gram10_run (by decide +kernel)

private def box18175_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram9_right.bind (run row18175Orientation.signs 16 0x21404210429664982153986282b18271829692a3a253b25132a0b1a5ba71a051))).map Grid.toRows)
private def box18175_8_gram11_run0 : Option (Grid 12) := box18175_8_gram11_run0Rows.map Grid.ofRows
private theorem box18175_8_gram11_run0_eq : (box18175_8_gram9_right.bind (run row18175Orientation.signs 16 0x21404210429664982153986282b18271829692a3a253b25132a0b1a5ba71a051)) = box18175_8_gram11_run0 := by decide +kernel

private theorem box18175_8_gram11_run : box18175_8_gram9_right.bind (run row18175Orientation.signs 16 0x21404210429664982153986282b18271829692a3a253b25132a0b1a5ba71a051) = box18175_8_gram11_run0 :=
  box18175_8_gram11_run0_eq

def box18175_8_gram11 : Tree 12 := .close 16 0x21404210429664982153986282b18271829692a3a253b25132a0b1a5ba71a051
private theorem box18175_8_gram11_checked : box18175_8_gram11.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box18175_8_gram11_run (by decide +kernel)

def box18175_8_gram9 : Tree 12 := .split 3 0x92a672a3a253 1 10 (148023138775739) box18175_8_gram10 box18175_8_gram11
private theorem box18175_8_gram9_checked : box18175_8_gram9.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box18175_8_gram9_run box18175_8_gram9_left_eq box18175_8_gram9_right_eq box18175_8_gram10_checked box18175_8_gram11_checked

def box18175_8_gram5 : Tree 12 := .split 3 0x87b1b1a5ba21 3 10 (-45788133851025) box18175_8_gram6 box18175_8_gram9
private theorem box18175_8_gram5_checked : box18175_8_gram5.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box18175_8_gram5_run box18175_8_gram5_left_eq box18175_8_gram5_right_eq box18175_8_gram6_checked box18175_8_gram9_checked

private def box18175_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram4_right.bind (run row18175Orientation.signs 11 0x807187b171a390a370a3a043ba71a451a351a041a431))).map Grid.toRows)
private def box18175_8_gram12_run0 : Option (Grid 12) := box18175_8_gram12_run0Rows.map Grid.ofRows
private theorem box18175_8_gram12_run0_eq : (box18175_8_gram4_right.bind (run row18175Orientation.signs 11 0x807187b171a390a370a3a043ba71a451a351a041a431)) = box18175_8_gram12_run0 := by decide +kernel

private theorem box18175_8_gram12_run : box18175_8_gram4_right.bind (run row18175Orientation.signs 11 0x807187b171a390a370a3a043ba71a451a351a041a431) = box18175_8_gram12_run0 :=
  box18175_8_gram12_run0_eq

private def box18175_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram12_run0 0 0 1 10 (187416250459185) false).map Grid.toRows)
private def box18175_8_gram12_left : Option (Grid 12) := box18175_8_gram12_leftRows.map Grid.ofRows
private theorem box18175_8_gram12_left_eq : splitChild? row18175Orientation.signs box18175_8_gram12_run0 0 0 1 10 (187416250459185) false = box18175_8_gram12_left := by decide +kernel

private def box18175_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18175Orientation.signs box18175_8_gram12_run0 0 0 1 10 (187416250459185) true).map Grid.toRows)
private def box18175_8_gram12_right : Option (Grid 12) := box18175_8_gram12_rightRows.map Grid.ofRows
private theorem box18175_8_gram12_right_eq : splitChild? row18175Orientation.signs box18175_8_gram12_run0 0 0 1 10 (187416250459185) true = box18175_8_gram12_right := by decide +kernel

private def box18175_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram12_left.bind (run row18175Orientation.signs 32 0xa8212130a820a8b78296807492a3a25387b182718071a34132a098407430b1a59354905495a374a372a371a370a3a25354a170a1a871a451a051a341a041a431))).map Grid.toRows)
private def box18175_8_gram13_run0 : Option (Grid 12) := box18175_8_gram13_run0Rows.map Grid.ofRows
private theorem box18175_8_gram13_run0_eq : (box18175_8_gram12_left.bind (run row18175Orientation.signs 32 0xa8212130a820a8b78296807492a3a25387b182718071a34132a098407430b1a59354905495a374a372a371a370a3a25354a170a1a871a451a051a341a041a431)) = box18175_8_gram13_run0 := by decide +kernel

private theorem box18175_8_gram13_run : box18175_8_gram12_left.bind (run row18175Orientation.signs 32 0xa8212130a820a8b78296807492a3a25387b182718071a34132a098407430b1a59354905495a374a372a371a370a3a25354a170a1a871a451a051a341a041a431) = box18175_8_gram13_run0 :=
  box18175_8_gram13_run0_eq

def box18175_8_gram13 : Tree 12 := .close 32 0xa8212130a820a8b78296807492a3a25387b182718071a34132a098407430b1a59354905495a374a372a371a370a3a25354a170a1a871a451a051a341a041a431
private theorem box18175_8_gram13_checked : box18175_8_gram13.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box18175_8_gram13_run (by decide +kernel)

private def box18175_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18175_8_gram12_right.bind (run row18175Orientation.signs 1 0xa031))).map Grid.toRows)
private def box18175_8_gram14_run0 : Option (Grid 12) := box18175_8_gram14_run0Rows.map Grid.ofRows
private theorem box18175_8_gram14_run0_eq : (box18175_8_gram12_right.bind (run row18175Orientation.signs 1 0xa031)) = box18175_8_gram14_run0 := by decide +kernel

private theorem box18175_8_gram14_run : box18175_8_gram12_right.bind (run row18175Orientation.signs 1 0xa031) = box18175_8_gram14_run0 :=
  box18175_8_gram14_run0_eq

def box18175_8_gram14 : Tree 12 := .close 1 0xa031
private theorem box18175_8_gram14_checked : box18175_8_gram14.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box18175_8_gram14_run (by decide +kernel)

def box18175_8_gram12 : Tree 12 := .split 11 0x807187b171a390a370a3a043ba71a451a351a041a431 1 10 (187416250459185) box18175_8_gram13 box18175_8_gram14
private theorem box18175_8_gram12_checked : box18175_8_gram12.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box18175_8_gram12_run box18175_8_gram12_left_eq box18175_8_gram12_right_eq box18175_8_gram13_checked box18175_8_gram14_checked

def box18175_8_gram4 : Tree 12 := .split 0 0x0 1 10 (167719694617462) box18175_8_gram5 box18175_8_gram12
private theorem box18175_8_gram4_checked : box18175_8_gram4.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box18175_8_gram4_run box18175_8_gram4_left_eq box18175_8_gram4_right_eq box18175_8_gram5_checked box18175_8_gram12_checked

def box18175_8_gram2 : Tree 12 := .split 17 0x5021213032102153213032102153213032102153213032102153ba71a34121303210 3 10 (-69345233303958) box18175_8_gram3 box18175_8_gram4
private theorem box18175_8_gram2_checked : box18175_8_gram2.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box18175_8_gram2_run box18175_8_gram2_left_eq box18175_8_gram2_right_eq box18175_8_gram3_checked box18175_8_gram4_checked

def box18175_8_gram0 : Tree 12 := .split 15 0x2130321021534231213032102153423021303210215387b1804121303210 1 10 (128326582934016) box18175_8_gram1 box18175_8_gram2
private theorem box18175_8_gram0_checked : box18175_8_gram0.checkToFrom row18175Orientation.signs (fun _ => false) box18175_8_start = true :=
  Tree.checkToFrom_split_eq box18175_8_gram0_run box18175_8_gram0_left_eq box18175_8_gram0_right_eq box18175_8_gram1_checked box18175_8_gram2_checked

def box18175_8 : CoherenceTree 12 := .box box18175_8_gram0

theorem box18175_8_checked : box18175_8.withAngles row18175Pattern row18175Orientation.signs row18175Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18175Pattern) (s := row18175Orientation.signs) (cuts := row18175Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box18175_8_gram0)
    box18175_8_start_eq box18175_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
