module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box19025_7_start : Option (Grid 12) := box19025_7_startRows.map Grid.ofRows
private theorem box19025_7_start_eq : (some (angleStart row19025Pattern row19025Cuts (206373934487043, 206743370393976))) = box19025_7_start := by decide +kernel

private def box19025_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_start.bind (run row19025Orientation.signs 10 0x215321303210215321303210a853215321303210))).map Grid.toRows)
private def box19025_7_gram0_run0 : Option (Grid 12) := box19025_7_gram0_run0Rows.map Grid.ofRows
private theorem box19025_7_gram0_run0_eq : (box19025_7_start.bind (run row19025Orientation.signs 10 0x215321303210215321303210a853215321303210)) = box19025_7_gram0_run0 := by decide +kernel

private theorem box19025_7_gram0_run : box19025_7_start.bind (run row19025Orientation.signs 10 0x215321303210215321303210a853215321303210) = box19025_7_gram0_run0 :=
  box19025_7_gram0_run0_eq

private def box19025_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram0_run0 0 0 3 10 (-106739181086636) false).map Grid.toRows)
private def box19025_7_gram0_left : Option (Grid 12) := box19025_7_gram0_leftRows.map Grid.ofRows
private theorem box19025_7_gram0_left_eq : splitChild? row19025Orientation.signs box19025_7_gram0_run0 0 0 3 10 (-106739181086636) false = box19025_7_gram0_left := by decide +kernel

private def box19025_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram0_run0 0 0 3 10 (-106739181086636) true).map Grid.toRows)
private def box19025_7_gram0_right : Option (Grid 12) := box19025_7_gram0_rightRows.map Grid.ofRows
private theorem box19025_7_gram0_right_eq : splitChild? row19025Orientation.signs box19025_7_gram0_run0 0 0 3 10 (-106739181086636) true = box19025_7_gram0_right := by decide +kernel

private def box19025_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram0_left.bind (run row19025Orientation.signs 9 0x52b3b253b352b2313210b3a721a5ba53a132))).map Grid.toRows)
private def box19025_7_gram1_run0 : Option (Grid 12) := box19025_7_gram1_run0Rows.map Grid.ofRows
private theorem box19025_7_gram1_run0_eq : (box19025_7_gram0_left.bind (run row19025Orientation.signs 9 0x52b3b253b352b2313210b3a721a5ba53a132)) = box19025_7_gram1_run0 := by decide +kernel

private theorem box19025_7_gram1_run : box19025_7_gram0_left.bind (run row19025Orientation.signs 9 0x52b3b253b352b2313210b3a721a5ba53a132) = box19025_7_gram1_run0 :=
  box19025_7_gram1_run0_eq

def box19025_7_gram1 : Tree 12 := .close 9 0x52b3b253b352b2313210b3a721a5ba53a132
private theorem box19025_7_gram1_checked : box19025_7_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_7_gram1_run (by decide +kernel)

private def box19025_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram0_right.bind (run row19025Orientation.signs 20 0x60525021823021306120321021536052213032102153213032102153502121303210215321303210))).map Grid.toRows)
private def box19025_7_gram2_run0 : Option (Grid 12) := box19025_7_gram2_run0Rows.map Grid.ofRows
private theorem box19025_7_gram2_run0_eq : (box19025_7_gram0_right.bind (run row19025Orientation.signs 20 0x60525021823021306120321021536052213032102153213032102153502121303210215321303210)) = box19025_7_gram2_run0 := by decide +kernel

private theorem box19025_7_gram2_run : box19025_7_gram0_right.bind (run row19025Orientation.signs 20 0x60525021823021306120321021536052213032102153213032102153502121303210215321303210) = box19025_7_gram2_run0 :=
  box19025_7_gram2_run0_eq

private def box19025_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram2_run0 0 0 1 10 (128022280141410) false).map Grid.toRows)
private def box19025_7_gram2_left : Option (Grid 12) := box19025_7_gram2_leftRows.map Grid.ofRows
private theorem box19025_7_gram2_left_eq : splitChild? row19025Orientation.signs box19025_7_gram2_run0 0 0 1 10 (128022280141410) false = box19025_7_gram2_left := by decide +kernel

private def box19025_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram2_run0 0 0 1 10 (128022280141410) true).map Grid.toRows)
private def box19025_7_gram2_right : Option (Grid 12) := box19025_7_gram2_rightRows.map Grid.ofRows
private theorem box19025_7_gram2_right_eq : splitChild? row19025Orientation.signs box19025_7_gram2_run0 0 0 1 10 (128022280141410) true = box19025_7_gram2_right := by decide +kernel

private def box19025_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram2_left.bind (run row19025Orientation.signs 20 0xa152a231a3b7ba73b352b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5))).map Grid.toRows)
private def box19025_7_gram3_run0 : Option (Grid 12) := box19025_7_gram3_run0Rows.map Grid.ofRows
private theorem box19025_7_gram3_run0_eq : (box19025_7_gram2_left.bind (run row19025Orientation.signs 20 0xa152a231a3b7ba73b352b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5)) = box19025_7_gram3_run0 := by decide +kernel

private theorem box19025_7_gram3_run : box19025_7_gram2_left.bind (run row19025Orientation.signs 20 0xa152a231a3b7ba73b352b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5) = box19025_7_gram3_run0 :=
  box19025_7_gram3_run0_eq

def box19025_7_gram3 : Tree 12 := .close 20 0xa152a231a3b7ba73b352b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5
private theorem box19025_7_gram3_checked : box19025_7_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box19025_7_gram3_run (by decide +kernel)

private def box19025_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051))).map Grid.toRows)
private def box19025_7_gram4_run0 : Option (Grid 12) := box19025_7_gram4_run0Rows.map Grid.ofRows
private theorem box19025_7_gram4_run0_eq : (box19025_7_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051)) = box19025_7_gram4_run0 := by decide +kernel

private theorem box19025_7_gram4_run : box19025_7_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051) = box19025_7_gram4_run0 :=
  box19025_7_gram4_run0_eq

private def box19025_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram4_run0 0 0 3 10 (-63942891279708) false).map Grid.toRows)
private def box19025_7_gram4_left : Option (Grid 12) := box19025_7_gram4_leftRows.map Grid.ofRows
private theorem box19025_7_gram4_left_eq : splitChild? row19025Orientation.signs box19025_7_gram4_run0 0 0 3 10 (-63942891279708) false = box19025_7_gram4_left := by decide +kernel

private def box19025_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram4_run0 0 0 3 10 (-63942891279708) true).map Grid.toRows)
private def box19025_7_gram4_right : Option (Grid 12) := box19025_7_gram4_rightRows.map Grid.ofRows
private theorem box19025_7_gram4_right_eq : splitChild? row19025Orientation.signs box19025_7_gram4_run0 0 0 3 10 (-63942891279708) true = box19025_7_gram4_right := by decide +kernel

private def box19025_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram4_left.bind (run row19025Orientation.signs 20 0x10b3b052b3a7b1a5b253ba32b310b2a3ba73b352b052b031b2a3b073b352b231b3a7b1a570a3a132))).map Grid.toRows)
private def box19025_7_gram5_run0 : Option (Grid 12) := box19025_7_gram5_run0Rows.map Grid.ofRows
private theorem box19025_7_gram5_run0_eq : (box19025_7_gram4_left.bind (run row19025Orientation.signs 20 0x10b3b052b3a7b1a5b253ba32b310b2a3ba73b352b052b031b2a3b073b352b231b3a7b1a570a3a132)) = box19025_7_gram5_run0 := by decide +kernel

private theorem box19025_7_gram5_run : box19025_7_gram4_left.bind (run row19025Orientation.signs 20 0x10b3b052b3a7b1a5b253ba32b310b2a3ba73b352b052b031b2a3b073b352b231b3a7b1a570a3a132) = box19025_7_gram5_run0 :=
  box19025_7_gram5_run0_eq

def box19025_7_gram5 : Tree 12 := .close 20 0x10b3b052b3a7b1a5b253ba32b310b2a3ba73b352b052b031b2a3b073b352b231b3a7b1a570a3a132
private theorem box19025_7_gram5_checked : box19025_7_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box19025_7_gram5_run (by decide +kernel)

private def box19025_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram4_right.bind (run row19025Orientation.signs 4 0x825363a782a3a873))).map Grid.toRows)
private def box19025_7_gram6_run0 : Option (Grid 12) := box19025_7_gram6_run0Rows.map Grid.ofRows
private theorem box19025_7_gram6_run0_eq : (box19025_7_gram4_right.bind (run row19025Orientation.signs 4 0x825363a782a3a873)) = box19025_7_gram6_run0 := by decide +kernel

private theorem box19025_7_gram6_run : box19025_7_gram4_right.bind (run row19025Orientation.signs 4 0x825363a782a3a873) = box19025_7_gram6_run0 :=
  box19025_7_gram6_run0_eq

private def box19025_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram6_run0 0 0 1 10 (167382825267693) false).map Grid.toRows)
private def box19025_7_gram6_left : Option (Grid 12) := box19025_7_gram6_leftRows.map Grid.ofRows
private theorem box19025_7_gram6_left_eq : splitChild? row19025Orientation.signs box19025_7_gram6_run0 0 0 1 10 (167382825267693) false = box19025_7_gram6_left := by decide +kernel

private def box19025_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram6_run0 0 0 1 10 (167382825267693) true).map Grid.toRows)
private def box19025_7_gram6_right : Option (Grid 12) := box19025_7_gram6_rightRows.map Grid.ofRows
private theorem box19025_7_gram6_right_eq : splitChild? row19025Orientation.signs box19025_7_gram6_run0 0 0 1 10 (167382825267693) true = box19025_7_gram6_right := by decide +kernel

private def box19025_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram6_left.bind (run row19025Orientation.signs 4 0x425154a1a051ba21))).map Grid.toRows)
private def box19025_7_gram7_run0 : Option (Grid 12) := box19025_7_gram7_run0Rows.map Grid.ofRows
private theorem box19025_7_gram7_run0_eq : (box19025_7_gram6_left.bind (run row19025Orientation.signs 4 0x425154a1a051ba21)) = box19025_7_gram7_run0 := by decide +kernel

private theorem box19025_7_gram7_run : box19025_7_gram6_left.bind (run row19025Orientation.signs 4 0x425154a1a051ba21) = box19025_7_gram7_run0 :=
  box19025_7_gram7_run0_eq

private def box19025_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram7_run0 0 0 3 10 (-42544746376244) false).map Grid.toRows)
private def box19025_7_gram7_left : Option (Grid 12) := box19025_7_gram7_leftRows.map Grid.ofRows
private theorem box19025_7_gram7_left_eq : splitChild? row19025Orientation.signs box19025_7_gram7_run0 0 0 3 10 (-42544746376244) false = box19025_7_gram7_left := by decide +kernel

private def box19025_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram7_run0 0 0 3 10 (-42544746376244) true).map Grid.toRows)
private def box19025_7_gram7_right : Option (Grid 12) := box19025_7_gram7_rightRows.map Grid.ofRows
private theorem box19025_7_gram7_right_eq : splitChild? row19025Orientation.signs box19025_7_gram7_run0 0 0 3 10 (-42544746376244) true = box19025_7_gram7_right := by decide +kernel

private def box19025_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram7_left.bind (run row19025Orientation.signs 7 0xa87387b3b352b052b2a3b3a7a853))).map Grid.toRows)
private def box19025_7_gram8_run0 : Option (Grid 12) := box19025_7_gram8_run0Rows.map Grid.ofRows
private theorem box19025_7_gram8_run0_eq : (box19025_7_gram7_left.bind (run row19025Orientation.signs 7 0xa87387b3b352b052b2a3b3a7a853)) = box19025_7_gram8_run0 := by decide +kernel

private theorem box19025_7_gram8_run : box19025_7_gram7_left.bind (run row19025Orientation.signs 7 0xa87387b3b352b052b2a3b3a7a853) = box19025_7_gram8_run0 :=
  box19025_7_gram8_run0_eq

private def box19025_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram8_run0 0 0 1 10 (147702552704551) false).map Grid.toRows)
private def box19025_7_gram8_left : Option (Grid 12) := box19025_7_gram8_leftRows.map Grid.ofRows
private theorem box19025_7_gram8_left_eq : splitChild? row19025Orientation.signs box19025_7_gram8_run0 0 0 1 10 (147702552704551) false = box19025_7_gram8_left := by decide +kernel

private def box19025_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram8_run0 0 0 1 10 (147702552704551) true).map Grid.toRows)
private def box19025_7_gram8_right : Option (Grid 12) := box19025_7_gram8_rightRows.map Grid.ofRows
private theorem box19025_7_gram8_right_eq : splitChild? row19025Orientation.signs box19025_7_gram8_run0 0 0 1 10 (147702552704551) true = box19025_7_gram8_right := by decide +kernel

private def box19025_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram8_left.bind (run row19025Orientation.signs 32 0x618481b3867381a2647263726172763272b142a174802130b310b210321064a963b8b3a782b681a521a587b372a370a37483ba73a8737263b352b052a63274b170b1a051b031ba21502186a063a0a4802130321063b8a6b7b3a74296a2b5b1a587b3b2a3ba73b352b0526052b2a14351a051ba21502186a021303210a6b7b3a792a621a554a1a051ba21))).map Grid.toRows)
private def box19025_7_gram9_run0 : Option (Grid 12) := box19025_7_gram9_run0Rows.map Grid.ofRows
private theorem box19025_7_gram9_run0_eq : (box19025_7_gram8_left.bind (run row19025Orientation.signs 32 0x618481b3867381a2647263726172763272b142a174802130b310b210321064a963b8b3a782b681a521a587b372a370a37483ba73a8737263b352b052a63274b170b1a051b031ba21502186a063a0a4802130321063b8a6b7b3a74296a2b5b1a587b3b2a3ba73b352b0526052b2a14351a051ba21502186a021303210a6b7b3a792a621a554a1a051ba21)) = box19025_7_gram9_run0 := by decide +kernel

private def box19025_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram9_run0.bind (run row19025Orientation.signs 32 0x618481b3867381a2647263726172763272b142a174802130b310b210321064a963b8b3a782b681a521a587b372a370a37483ba73a8737263b352b052a63274b170b1a051b031ba215021))).map Grid.toRows)
private def box19025_7_gram9_run32 : Option (Grid 12) := box19025_7_gram9_run32Rows.map Grid.ofRows
private theorem box19025_7_gram9_run32_eq : (box19025_7_gram9_run0.bind (run row19025Orientation.signs 32 0x618481b3867381a2647263726172763272b142a174802130b310b210321064a963b8b3a782b681a521a587b372a370a37483ba73a8737263b352b052a63274b170b1a051b031ba215021)) = box19025_7_gram9_run32 := by decide +kernel

private def box19025_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram9_run32.bind (run row19025Orientation.signs 5 0x618481b3867381a26472))).map Grid.toRows)
private def box19025_7_gram9_run64 : Option (Grid 12) := box19025_7_gram9_run64Rows.map Grid.ofRows
private theorem box19025_7_gram9_run64_eq : (box19025_7_gram9_run32.bind (run row19025Orientation.signs 5 0x618481b3867381a26472)) = box19025_7_gram9_run64 := by decide +kernel

private theorem box19025_7_gram9_run : box19025_7_gram8_left.bind (run row19025Orientation.signs 69 0x618481b3867381a2647263726172763272b142a174802130b310b210321064a963b8b3a782b681a521a587b372a370a37483ba73a8737263b352b052a63274b170b1a051b031ba21502186a063a0a4802130321063b8a6b7b3a74296a2b5b1a587b3b2a3ba73b352b0526052b2a14351a051ba21502186a021303210a6b7b3a792a621a554a1a051ba21) = box19025_7_gram9_run64 :=
  run_from_eq row19025Orientation.signs 32 37 0x618481b3867381a2647263726172763272b142a174802130b310b210321064a963b8b3a782b681a521a587b372a370a37483ba73a8737263b352b052a63274b170b1a051b031ba21502186a063a0a4802130321063b8a6b7b3a74296a2b5b1a587b3b2a3ba73b352b0526052b2a14351a051ba21502186a021303210a6b7b3a792a621a554a1a051ba21 box19025_7_gram9_run0_eq (run_from_eq row19025Orientation.signs 32 5 0x618481b3867381a2647263726172763272b142a174802130b310b210321064a963b8b3a782b681a521a587b372a370a37483ba73a8737263b352b052a63274b170b1a051b031ba215021 box19025_7_gram9_run32_eq (box19025_7_gram9_run64_eq))

def box19025_7_gram9 : Tree 12 := .close 69 0x618481b3867381a2647263726172763272b142a174802130b310b210321064a963b8b3a782b681a521a587b372a370a37483ba73a8737263b352b052a63274b170b1a051b031ba21502186a063a0a4802130321063b8a6b7b3a74296a2b5b1a587b3b2a3ba73b352b0526052b2a14351a051ba21502186a021303210a6b7b3a792a621a554a1a051ba21
private theorem box19025_7_gram9_checked : box19025_7_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box19025_7_gram9_run (by decide +kernel)

private def box19025_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram8_right.bind (run row19025Orientation.signs 32 0xa821a2802130a82032b8b3a782b686b5a2b581a5b265ba73653263b16170b31063b8b1a5ba73b352b05270b1b03182a032a08670a840b3a7b0a7b1a5b2a370a3ba71a051a031))).map Grid.toRows)
private def box19025_7_gram10_run0 : Option (Grid 12) := box19025_7_gram10_run0Rows.map Grid.ofRows
private theorem box19025_7_gram10_run0_eq : (box19025_7_gram8_right.bind (run row19025Orientation.signs 32 0xa821a2802130a82032b8b3a782b686b5a2b581a5b265ba73653263b16170b31063b8b1a5ba73b352b05270b1b03182a032a08670a840b3a7b0a7b1a5b2a370a3ba71a051a031)) = box19025_7_gram10_run0 := by decide +kernel

private def box19025_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram10_run0.bind (run row19025Orientation.signs 3 0xa821a2802130))).map Grid.toRows)
private def box19025_7_gram10_run32 : Option (Grid 12) := box19025_7_gram10_run32Rows.map Grid.ofRows
private theorem box19025_7_gram10_run32_eq : (box19025_7_gram10_run0.bind (run row19025Orientation.signs 3 0xa821a2802130)) = box19025_7_gram10_run32 := by decide +kernel

private theorem box19025_7_gram10_run : box19025_7_gram8_right.bind (run row19025Orientation.signs 35 0xa821a2802130a82032b8b3a782b686b5a2b581a5b265ba73653263b16170b31063b8b1a5ba73b352b05270b1b03182a032a08670a840b3a7b0a7b1a5b2a370a3ba71a051a031) = box19025_7_gram10_run32 :=
  run_from_eq row19025Orientation.signs 32 3 0xa821a2802130a82032b8b3a782b686b5a2b581a5b265ba73653263b16170b31063b8b1a5ba73b352b05270b1b03182a032a08670a840b3a7b0a7b1a5b2a370a3ba71a051a031 box19025_7_gram10_run0_eq (box19025_7_gram10_run32_eq)

def box19025_7_gram10 : Tree 12 := .close 35 0xa821a2802130a82032b8b3a782b686b5a2b581a5b265ba73653263b16170b31063b8b1a5ba73b352b05270b1b03182a032a08670a840b3a7b0a7b1a5b2a370a3ba71a051a031
private theorem box19025_7_gram10_checked : box19025_7_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box19025_7_gram10_run (by decide +kernel)

def box19025_7_gram8 : Tree 12 := .split 7 0xa87387b3b352b052b2a3b3a7a853 1 10 (147702552704551) box19025_7_gram9 box19025_7_gram10
private theorem box19025_7_gram8_checked : box19025_7_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box19025_7_gram8_run box19025_7_gram8_left_eq box19025_7_gram8_right_eq box19025_7_gram9_checked box19025_7_gram10_checked

private def box19025_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram7_right.bind (run row19025Orientation.signs 3 0xa853a873a253))).map Grid.toRows)
private def box19025_7_gram11_run0 : Option (Grid 12) := box19025_7_gram11_run0Rows.map Grid.ofRows
private theorem box19025_7_gram11_run0_eq : (box19025_7_gram7_right.bind (run row19025Orientation.signs 3 0xa853a873a253)) = box19025_7_gram11_run0 := by decide +kernel

private theorem box19025_7_gram11_run : box19025_7_gram7_right.bind (run row19025Orientation.signs 3 0xa853a873a253) = box19025_7_gram11_run0 :=
  box19025_7_gram11_run0_eq

private def box19025_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram11_run0 0 0 1 10 (147702552704551) false).map Grid.toRows)
private def box19025_7_gram11_left : Option (Grid 12) := box19025_7_gram11_leftRows.map Grid.ofRows
private theorem box19025_7_gram11_left_eq : splitChild? row19025Orientation.signs box19025_7_gram11_run0 0 0 1 10 (147702552704551) false = box19025_7_gram11_left := by decide +kernel

private def box19025_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_7_gram11_run0 0 0 1 10 (147702552704551) true).map Grid.toRows)
private def box19025_7_gram11_right : Option (Grid 12) := box19025_7_gram11_rightRows.map Grid.ofRows
private theorem box19025_7_gram11_right_eq : splitChild? row19025Orientation.signs box19025_7_gram11_run0 0 0 1 10 (147702552704551) true = box19025_7_gram11_right := by decide +kernel

private def box19025_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram11_left.bind (run row19025Orientation.signs 18 0x852082b680a350a2b2a1a051a231a031a321502186a0a84021303210a6b721a3a031ba21))).map Grid.toRows)
private def box19025_7_gram12_run0 : Option (Grid 12) := box19025_7_gram12_run0Rows.map Grid.ofRows
private theorem box19025_7_gram12_run0_eq : (box19025_7_gram11_left.bind (run row19025Orientation.signs 18 0x852082b680a350a2b2a1a051a231a031a321502186a0a84021303210a6b721a3a031ba21)) = box19025_7_gram12_run0 := by decide +kernel

private theorem box19025_7_gram12_run : box19025_7_gram11_left.bind (run row19025Orientation.signs 18 0x852082b680a350a2b2a1a051a231a031a321502186a0a84021303210a6b721a3a031ba21) = box19025_7_gram12_run0 :=
  box19025_7_gram12_run0_eq

def box19025_7_gram12 : Tree 12 := .close 18 0x852082b680a350a2b2a1a051a231a031a321502186a0a84021303210a6b721a3a031ba21
private theorem box19025_7_gram12_checked : box19025_7_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box19025_7_gram12_run (by decide +kernel)

private def box19025_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram11_right.bind (run row19025Orientation.signs 32 0x312032a882b686a3a2532153a68253826372a832853272b132a063b882b682a372a3a253b35286a032a0a8406052a832b251a051502132a0213082b6a2532153b25186a032a0a840a6b7b1a5ba71a051))).map Grid.toRows)
private def box19025_7_gram13_run0 : Option (Grid 12) := box19025_7_gram13_run0Rows.map Grid.ofRows
private theorem box19025_7_gram13_run0_eq : (box19025_7_gram11_right.bind (run row19025Orientation.signs 32 0x312032a882b686a3a2532153a68253826372a832853272b132a063b882b682a372a3a253b35286a032a0a8406052a832b251a051502132a0213082b6a2532153b25186a032a0a840a6b7b1a5ba71a051)) = box19025_7_gram13_run0 := by decide +kernel

private def box19025_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram13_run0.bind (run row19025Orientation.signs 8 0x312032a882b686a3a2532153a6825382))).map Grid.toRows)
private def box19025_7_gram13_run32 : Option (Grid 12) := box19025_7_gram13_run32Rows.map Grid.ofRows
private theorem box19025_7_gram13_run32_eq : (box19025_7_gram13_run0.bind (run row19025Orientation.signs 8 0x312032a882b686a3a2532153a6825382)) = box19025_7_gram13_run32 := by decide +kernel

private theorem box19025_7_gram13_run : box19025_7_gram11_right.bind (run row19025Orientation.signs 40 0x312032a882b686a3a2532153a68253826372a832853272b132a063b882b682a372a3a253b35286a032a0a8406052a832b251a051502132a0213082b6a2532153b25186a032a0a840a6b7b1a5ba71a051) = box19025_7_gram13_run32 :=
  run_from_eq row19025Orientation.signs 32 8 0x312032a882b686a3a2532153a68253826372a832853272b132a063b882b682a372a3a253b35286a032a0a8406052a832b251a051502132a0213082b6a2532153b25186a032a0a840a6b7b1a5ba71a051 box19025_7_gram13_run0_eq (box19025_7_gram13_run32_eq)

def box19025_7_gram13 : Tree 12 := .close 40 0x312032a882b686a3a2532153a68253826372a832853272b132a063b882b682a372a3a253b35286a032a0a8406052a832b251a051502132a0213082b6a2532153b25186a032a0a840a6b7b1a5ba71a051
private theorem box19025_7_gram13_checked : box19025_7_gram13.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box19025_7_gram13_run (by decide +kernel)

def box19025_7_gram11 : Tree 12 := .split 3 0xa853a873a253 1 10 (147702552704551) box19025_7_gram12 box19025_7_gram13
private theorem box19025_7_gram11_checked : box19025_7_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box19025_7_gram11_run box19025_7_gram11_left_eq box19025_7_gram11_right_eq box19025_7_gram12_checked box19025_7_gram13_checked

def box19025_7_gram7 : Tree 12 := .split 4 0x425154a1a051ba21 3 10 (-42544746376244) box19025_7_gram8 box19025_7_gram11
private theorem box19025_7_gram7_checked : box19025_7_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box19025_7_gram7_run box19025_7_gram7_left_eq box19025_7_gram7_right_eq box19025_7_gram8_checked box19025_7_gram11_checked

private def box19025_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_7_gram6_right.bind (run row19025Orientation.signs 21 0x508282b6b2658653653263b886a363b886a0a84065a363a260a2a031a6b7b3a7b3a5ba71a451a351a051))).map Grid.toRows)
private def box19025_7_gram14_run0 : Option (Grid 12) := box19025_7_gram14_run0Rows.map Grid.ofRows
private theorem box19025_7_gram14_run0_eq : (box19025_7_gram6_right.bind (run row19025Orientation.signs 21 0x508282b6b2658653653263b886a363b886a0a84065a363a260a2a031a6b7b3a7b3a5ba71a451a351a051)) = box19025_7_gram14_run0 := by decide +kernel

private theorem box19025_7_gram14_run : box19025_7_gram6_right.bind (run row19025Orientation.signs 21 0x508282b6b2658653653263b886a363b886a0a84065a363a260a2a031a6b7b3a7b3a5ba71a451a351a051) = box19025_7_gram14_run0 :=
  box19025_7_gram14_run0_eq

def box19025_7_gram14 : Tree 12 := .close 21 0x508282b6b2658653653263b886a363b886a0a84065a363a260a2a031a6b7b3a7b3a5ba71a451a351a051
private theorem box19025_7_gram14_checked : box19025_7_gram14.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box19025_7_gram14_run (by decide +kernel)

def box19025_7_gram6 : Tree 12 := .split 4 0x825363a782a3a873 1 10 (167382825267693) box19025_7_gram7 box19025_7_gram14
private theorem box19025_7_gram6_checked : box19025_7_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box19025_7_gram6_run box19025_7_gram6_left_eq box19025_7_gram6_right_eq box19025_7_gram7_checked box19025_7_gram14_checked

def box19025_7_gram4 : Tree 12 := .split 2 0xba71a051 3 10 (-63942891279708) box19025_7_gram5 box19025_7_gram6
private theorem box19025_7_gram4_checked : box19025_7_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_7_gram4_run box19025_7_gram4_left_eq box19025_7_gram4_right_eq box19025_7_gram5_checked box19025_7_gram6_checked

def box19025_7_gram2 : Tree 12 := .split 20 0x60525021823021306120321021536052213032102153213032102153502121303210215321303210 1 10 (128022280141410) box19025_7_gram3 box19025_7_gram4
private theorem box19025_7_gram2_checked : box19025_7_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_7_gram2_run box19025_7_gram2_left_eq box19025_7_gram2_right_eq box19025_7_gram3_checked box19025_7_gram4_checked

def box19025_7_gram0 : Tree 12 := .split 10 0x215321303210215321303210a853215321303210 3 10 (-106739181086636) box19025_7_gram1 box19025_7_gram2
private theorem box19025_7_gram0_checked : box19025_7_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_7_start = true :=
  Tree.checkToFrom_split_eq box19025_7_gram0_run box19025_7_gram0_left_eq box19025_7_gram0_right_eq box19025_7_gram1_checked box19025_7_gram2_checked

def box19025_7 : CoherenceTree 12 := .box box19025_7_gram0

theorem box19025_7_checked : box19025_7.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box19025_7_gram0)
    box19025_7_start_eq box19025_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
