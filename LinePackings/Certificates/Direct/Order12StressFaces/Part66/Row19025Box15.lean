module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box19025_15_start : Option (Grid 12) := box19025_15_startRows.map Grid.ofRows
private theorem box19025_15_start_eq : (some (angleStart row19025Pattern row19025Cuts (209329421742506, 209698857649439))) = box19025_15_start := by decide +kernel

private def box19025_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_start.bind (run row19025Orientation.signs 14 0x21303210215321303210215332108153215365a287b1814021303210))).map Grid.toRows)
private def box19025_15_gram0_run0 : Option (Grid 12) := box19025_15_gram0_run0Rows.map Grid.ofRows
private theorem box19025_15_gram0_run0_eq : (box19025_15_start.bind (run row19025Orientation.signs 14 0x21303210215321303210215332108153215365a287b1814021303210)) = box19025_15_gram0_run0 := by decide +kernel

private theorem box19025_15_gram0_run : box19025_15_start.bind (run row19025Orientation.signs 14 0x21303210215321303210215332108153215365a287b1814021303210) = box19025_15_gram0_run0 :=
  box19025_15_gram0_run0_eq

private def box19025_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram0_run0 0 0 3 10 (-109630847119598) false).map Grid.toRows)
private def box19025_15_gram0_left : Option (Grid 12) := box19025_15_gram0_leftRows.map Grid.ofRows
private theorem box19025_15_gram0_left_eq : splitChild? row19025Orientation.signs box19025_15_gram0_run0 0 0 3 10 (-109630847119598) false = box19025_15_gram0_left := by decide +kernel

private def box19025_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram0_run0 0 0 3 10 (-109630847119598) true).map Grid.toRows)
private def box19025_15_gram0_right : Option (Grid 12) := box19025_15_gram0_rightRows.map Grid.ofRows
private theorem box19025_15_gram0_right_eq : splitChild? row19025Orientation.signs box19025_15_gram0_run0 0 0 3 10 (-109630847119598) true = box19025_15_gram0_right := by decide +kernel

private def box19025_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram0_left.bind (run row19025Orientation.signs 13 0xb253b352b2313210b3a721a5a183a873ba53a853a35221303210))).map Grid.toRows)
private def box19025_15_gram1_run0 : Option (Grid 12) := box19025_15_gram1_run0Rows.map Grid.ofRows
private theorem box19025_15_gram1_run0_eq : (box19025_15_gram0_left.bind (run row19025Orientation.signs 13 0xb253b352b2313210b3a721a5a183a873ba53a853a35221303210)) = box19025_15_gram1_run0 := by decide +kernel

private theorem box19025_15_gram1_run : box19025_15_gram0_left.bind (run row19025Orientation.signs 13 0xb253b352b2313210b3a721a5a183a873ba53a853a35221303210) = box19025_15_gram1_run0 :=
  box19025_15_gram1_run0_eq

def box19025_15_gram1 : Tree 12 := .close 13 0xb253b352b2313210b3a721a5a183a873ba53a853a35221303210
private theorem box19025_15_gram1_checked : box19025_15_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_15_gram1_run (by decide +kernel)

private def box19025_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram0_right.bind (run row19025Orientation.signs 8 0x50212130321021303210215382303210))).map Grid.toRows)
private def box19025_15_gram2_run0 : Option (Grid 12) := box19025_15_gram2_run0Rows.map Grid.ofRows
private theorem box19025_15_gram2_run0_eq : (box19025_15_gram0_right.bind (run row19025Orientation.signs 8 0x50212130321021303210215382303210)) = box19025_15_gram2_run0 := by decide +kernel

private theorem box19025_15_gram2_run : box19025_15_gram0_right.bind (run row19025Orientation.signs 8 0x50212130321021303210215382303210) = box19025_15_gram2_run0 :=
  box19025_15_gram2_run0_eq

private def box19025_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram2_run0 0 0 1 10 (130443188618542) false).map Grid.toRows)
private def box19025_15_gram2_left : Option (Grid 12) := box19025_15_gram2_leftRows.map Grid.ofRows
private theorem box19025_15_gram2_left_eq : splitChild? row19025Orientation.signs box19025_15_gram2_run0 0 0 1 10 (130443188618542) false = box19025_15_gram2_left := by decide +kernel

private def box19025_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram2_run0 0 0 1 10 (130443188618542) true).map Grid.toRows)
private def box19025_15_gram2_right : Option (Grid 12) := box19025_15_gram2_rightRows.map Grid.ofRows
private theorem box19025_15_gram2_right_eq : splitChild? row19025Orientation.signs box19025_15_gram2_run0 0 0 1 10 (130443188618542) true = box19025_15_gram2_right := by decide +kernel

private def box19025_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram2_left.bind (run row19025Orientation.signs 18 0xa3b7b3a7b352b2a1ba21a32121303210a152b2a1502121303210605250212130321021a5))).map Grid.toRows)
private def box19025_15_gram3_run0 : Option (Grid 12) := box19025_15_gram3_run0Rows.map Grid.ofRows
private theorem box19025_15_gram3_run0_eq : (box19025_15_gram2_left.bind (run row19025Orientation.signs 18 0xa3b7b3a7b352b2a1ba21a32121303210a152b2a1502121303210605250212130321021a5)) = box19025_15_gram3_run0 := by decide +kernel

private theorem box19025_15_gram3_run : box19025_15_gram2_left.bind (run row19025Orientation.signs 18 0xa3b7b3a7b352b2a1ba21a32121303210a152b2a1502121303210605250212130321021a5) = box19025_15_gram3_run0 :=
  box19025_15_gram3_run0_eq

private def box19025_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram3_run0 0 0 1 10 (99632115139944) false).map Grid.toRows)
private def box19025_15_gram3_left : Option (Grid 12) := box19025_15_gram3_leftRows.map Grid.ofRows
private theorem box19025_15_gram3_left_eq : splitChild? row19025Orientation.signs box19025_15_gram3_run0 0 0 1 10 (99632115139944) false = box19025_15_gram3_left := by decide +kernel

private def box19025_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram3_run0 0 0 1 10 (99632115139944) true).map Grid.toRows)
private def box19025_15_gram3_right : Option (Grid 12) := box19025_15_gram3_rightRows.map Grid.ofRows
private theorem box19025_15_gram3_right_eq : splitChild? row19025Orientation.signs box19025_15_gram3_run0 0 0 1 10 (99632115139944) true = box19025_15_gram3_right := by decide +kernel

private def box19025_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram3_left.bind (run row19025Orientation.signs 2 0xa152a231))).map Grid.toRows)
private def box19025_15_gram4_run0 : Option (Grid 12) := box19025_15_gram4_run0Rows.map Grid.ofRows
private theorem box19025_15_gram4_run0_eq : (box19025_15_gram3_left.bind (run row19025Orientation.signs 2 0xa152a231)) = box19025_15_gram4_run0 := by decide +kernel

private theorem box19025_15_gram4_run : box19025_15_gram3_left.bind (run row19025Orientation.signs 2 0xa152a231) = box19025_15_gram4_run0 :=
  box19025_15_gram4_run0_eq

def box19025_15_gram4 : Tree 12 := .close 2 0xa152a231
private theorem box19025_15_gram4_checked : box19025_15_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box19025_15_gram4_run (by decide +kernel)

private def box19025_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram3_right.bind (run row19025Orientation.signs 23 0xb265653263b163b886b56152653263b886a063a063a7a873a6b7a3b7b3a7b1a587b3a853b352b2a1a051ba21a321))).map Grid.toRows)
private def box19025_15_gram5_run0 : Option (Grid 12) := box19025_15_gram5_run0Rows.map Grid.ofRows
private theorem box19025_15_gram5_run0_eq : (box19025_15_gram3_right.bind (run row19025Orientation.signs 23 0xb265653263b163b886b56152653263b886a063a063a7a873a6b7a3b7b3a7b1a587b3a853b352b2a1a051ba21a321)) = box19025_15_gram5_run0 := by decide +kernel

private theorem box19025_15_gram5_run : box19025_15_gram3_right.bind (run row19025Orientation.signs 23 0xb265653263b163b886b56152653263b886a063a063a7a873a6b7a3b7b3a7b1a587b3a853b352b2a1a051ba21a321) = box19025_15_gram5_run0 :=
  box19025_15_gram5_run0_eq

def box19025_15_gram5 : Tree 12 := .close 23 0xb265653263b163b886b56152653263b886a063a063a7a873a6b7a3b7b3a7b1a587b3a853b352b2a1a051ba21a321
private theorem box19025_15_gram5_checked : box19025_15_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box19025_15_gram5_run (by decide +kernel)

def box19025_15_gram3 : Tree 12 := .split 18 0xa3b7b3a7b352b2a1ba21a32121303210a152b2a1502121303210605250212130321021a5 1 10 (99632115139944) box19025_15_gram4 box19025_15_gram5
private theorem box19025_15_gram3_checked : box19025_15_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box19025_15_gram3_run box19025_15_gram3_left_eq box19025_15_gram3_right_eq box19025_15_gram4_checked box19025_15_gram5_checked

private def box19025_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram2_right.bind (run row19025Orientation.signs 2 0xa6b7ba71))).map Grid.toRows)
private def box19025_15_gram6_run0 : Option (Grid 12) := box19025_15_gram6_run0Rows.map Grid.ofRows
private theorem box19025_15_gram6_run0_eq : (box19025_15_gram2_right.bind (run row19025Orientation.signs 2 0xa6b7ba71)) = box19025_15_gram6_run0 := by decide +kernel

private theorem box19025_15_gram6_run : box19025_15_gram2_right.bind (run row19025Orientation.signs 2 0xa6b7ba71) = box19025_15_gram6_run0 :=
  box19025_15_gram6_run0_eq

private def box19025_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram6_run0 0 0 3 10 (-69753609536600) false).map Grid.toRows)
private def box19025_15_gram6_left : Option (Grid 12) := box19025_15_gram6_leftRows.map Grid.ofRows
private theorem box19025_15_gram6_left_eq : splitChild? row19025Orientation.signs box19025_15_gram6_run0 0 0 3 10 (-69753609536600) false = box19025_15_gram6_left := by decide +kernel

private def box19025_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram6_run0 0 0 3 10 (-69753609536600) true).map Grid.toRows)
private def box19025_15_gram6_right : Option (Grid 12) := box19025_15_gram6_rightRows.map Grid.ofRows
private theorem box19025_15_gram6_right_eq : splitChild? row19025Orientation.signs box19025_15_gram6_run0 0 0 3 10 (-69753609536600) true = box19025_15_gram6_right := by decide +kernel

private def box19025_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram6_left.bind (run row19025Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19025_15_gram7_run0 : Option (Grid 12) := box19025_15_gram7_run0Rows.map Grid.ofRows
private theorem box19025_15_gram7_run0_eq : (box19025_15_gram6_left.bind (run row19025Orientation.signs 1 0xa031)) = box19025_15_gram7_run0 := by decide +kernel

private theorem box19025_15_gram7_run : box19025_15_gram6_left.bind (run row19025Orientation.signs 1 0xa031) = box19025_15_gram7_run0 :=
  box19025_15_gram7_run0_eq

def box19025_15_gram7 : Tree 12 := .close 1 0xa031
private theorem box19025_15_gram7_checked : box19025_15_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box19025_15_gram7_run (by decide +kernel)

private def box19025_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram6_right.bind (run row19025Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box19025_15_gram8_run0 : Option (Grid 12) := box19025_15_gram8_run0Rows.map Grid.ofRows
private theorem box19025_15_gram8_run0_eq : (box19025_15_gram6_right.bind (run row19025Orientation.signs 1 0x63a7)) = box19025_15_gram8_run0 := by decide +kernel

private theorem box19025_15_gram8_run : box19025_15_gram6_right.bind (run row19025Orientation.signs 1 0x63a7) = box19025_15_gram8_run0 :=
  box19025_15_gram8_run0_eq

private def box19025_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram8_run0 0 0 1 10 (170071023133990) false).map Grid.toRows)
private def box19025_15_gram8_left : Option (Grid 12) := box19025_15_gram8_leftRows.map Grid.ofRows
private theorem box19025_15_gram8_left_eq : splitChild? row19025Orientation.signs box19025_15_gram8_run0 0 0 1 10 (170071023133990) false = box19025_15_gram8_left := by decide +kernel

private def box19025_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram8_run0 0 0 1 10 (170071023133990) true).map Grid.toRows)
private def box19025_15_gram8_right : Option (Grid 12) := box19025_15_gram8_rightRows.map Grid.ofRows
private theorem box19025_15_gram8_right_eq : splitChild? row19025Orientation.signs box19025_15_gram8_run0 0 0 1 10 (170071023133990) true = box19025_15_gram8_right := by decide +kernel

private def box19025_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram8_left.bind (run row19025Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box19025_15_gram9_run0 : Option (Grid 12) := box19025_15_gram9_run0Rows.map Grid.ofRows
private theorem box19025_15_gram9_run0_eq : (box19025_15_gram8_left.bind (run row19025Orientation.signs 1 0xb1a5)) = box19025_15_gram9_run0 := by decide +kernel

private theorem box19025_15_gram9_run : box19025_15_gram8_left.bind (run row19025Orientation.signs 1 0xb1a5) = box19025_15_gram9_run0 :=
  box19025_15_gram9_run0_eq

private def box19025_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram9_run0 0 0 3 10 (-49814990745101) false).map Grid.toRows)
private def box19025_15_gram9_left : Option (Grid 12) := box19025_15_gram9_leftRows.map Grid.ofRows
private theorem box19025_15_gram9_left_eq : splitChild? row19025Orientation.signs box19025_15_gram9_run0 0 0 3 10 (-49814990745101) false = box19025_15_gram9_left := by decide +kernel

private def box19025_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram9_run0 0 0 3 10 (-49814990745101) true).map Grid.toRows)
private def box19025_15_gram9_right : Option (Grid 12) := box19025_15_gram9_rightRows.map Grid.ofRows
private theorem box19025_15_gram9_right_eq : splitChild? row19025Orientation.signs box19025_15_gram9_run0 0 0 3 10 (-49814990745101) true = box19025_15_gram9_right := by decide +kernel

private def box19025_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram9_left.bind (run row19025Orientation.signs 4 0xa87387b3b3a7a853))).map Grid.toRows)
private def box19025_15_gram10_run0 : Option (Grid 12) := box19025_15_gram10_run0Rows.map Grid.ofRows
private theorem box19025_15_gram10_run0_eq : (box19025_15_gram9_left.bind (run row19025Orientation.signs 4 0xa87387b3b3a7a853)) = box19025_15_gram10_run0 := by decide +kernel

private theorem box19025_15_gram10_run : box19025_15_gram9_left.bind (run row19025Orientation.signs 4 0xa87387b3b3a7a853) = box19025_15_gram10_run0 :=
  box19025_15_gram10_run0_eq

private def box19025_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram10_run0 0 0 1 10 (149312675883333) false).map Grid.toRows)
private def box19025_15_gram10_left : Option (Grid 12) := box19025_15_gram10_leftRows.map Grid.ofRows
private theorem box19025_15_gram10_left_eq : splitChild? row19025Orientation.signs box19025_15_gram10_run0 0 0 1 10 (149312675883333) false = box19025_15_gram10_left := by decide +kernel

private def box19025_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram10_run0 0 0 1 10 (149312675883333) true).map Grid.toRows)
private def box19025_15_gram10_right : Option (Grid 12) := box19025_15_gram10_rightRows.map Grid.ofRows
private theorem box19025_15_gram10_right_eq : splitChild? row19025Orientation.signs box19025_15_gram10_run0 0 0 1 10 (149312675883333) true = box19025_15_gram10_right := by decide +kernel

private def box19025_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram10_left.bind (run row19025Orientation.signs 14 0x726363b8b3523210b2a386a0213032106052a05150212130321021a5))).map Grid.toRows)
private def box19025_15_gram11_run0 : Option (Grid 12) := box19025_15_gram11_run0Rows.map Grid.ofRows
private theorem box19025_15_gram11_run0_eq : (box19025_15_gram10_left.bind (run row19025Orientation.signs 14 0x726363b8b3523210b2a386a0213032106052a05150212130321021a5)) = box19025_15_gram11_run0 := by decide +kernel

private theorem box19025_15_gram11_run : box19025_15_gram10_left.bind (run row19025Orientation.signs 14 0x726363b8b3523210b2a386a0213032106052a05150212130321021a5) = box19025_15_gram11_run0 :=
  box19025_15_gram11_run0_eq

private def box19025_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram11_run0 0 0 3 10 (-59784300140851) false).map Grid.toRows)
private def box19025_15_gram11_left : Option (Grid 12) := box19025_15_gram11_leftRows.map Grid.ofRows
private theorem box19025_15_gram11_left_eq : splitChild? row19025Orientation.signs box19025_15_gram11_run0 0 0 3 10 (-59784300140851) false = box19025_15_gram11_left := by decide +kernel

private def box19025_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram11_run0 0 0 3 10 (-59784300140851) true).map Grid.toRows)
private def box19025_15_gram11_right : Option (Grid 12) := box19025_15_gram11_rightRows.map Grid.ofRows
private theorem box19025_15_gram11_right_eq : splitChild? row19025Orientation.signs box19025_15_gram11_run0 0 0 3 10 (-59784300140851) true = box19025_15_gram11_right := by decide +kernel

private def box19025_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram11_left.bind (run row19025Orientation.signs 32 0x321032a821b7b2a782b62176a2b5b1a572a37183ba7386736372b35272b163b8b26587b3b35261526532721063b861b7b3a781a565a3b2a372a381a371a370a3a873a853a031))).map Grid.toRows)
private def box19025_15_gram12_run0 : Option (Grid 12) := box19025_15_gram12_run0Rows.map Grid.ofRows
private theorem box19025_15_gram12_run0_eq : (box19025_15_gram11_left.bind (run row19025Orientation.signs 32 0x321032a821b7b2a782b62176a2b5b1a572a37183ba7386736372b35272b163b8b26587b3b35261526532721063b861b7b3a781a565a3b2a372a381a371a370a3a873a853a031)) = box19025_15_gram12_run0 := by decide +kernel

private def box19025_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram12_run0.bind (run row19025Orientation.signs 3 0x321032a821b7))).map Grid.toRows)
private def box19025_15_gram12_run32 : Option (Grid 12) := box19025_15_gram12_run32Rows.map Grid.ofRows
private theorem box19025_15_gram12_run32_eq : (box19025_15_gram12_run0.bind (run row19025Orientation.signs 3 0x321032a821b7)) = box19025_15_gram12_run32 := by decide +kernel

private theorem box19025_15_gram12_run : box19025_15_gram11_left.bind (run row19025Orientation.signs 35 0x321032a821b7b2a782b62176a2b5b1a572a37183ba7386736372b35272b163b8b26587b3b35261526532721063b861b7b3a781a565a3b2a372a381a371a370a3a873a853a031) = box19025_15_gram12_run32 :=
  run_from_eq row19025Orientation.signs 32 3 0x321032a821b7b2a782b62176a2b5b1a572a37183ba7386736372b35272b163b8b26587b3b35261526532721063b861b7b3a781a565a3b2a372a381a371a370a3a873a853a031 box19025_15_gram12_run0_eq (box19025_15_gram12_run32_eq)

def box19025_15_gram12 : Tree 12 := .close 35 0x321032a821b7b2a782b62176a2b5b1a572a37183ba7386736372b35272b163b8b26587b3b35261526532721063b861b7b3a781a565a3b2a372a381a371a370a3a873a853a031
private theorem box19025_15_gram12_checked : box19025_15_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box19025_15_gram12_run (by decide +kernel)

private def box19025_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram11_right.bind (run row19025Orientation.signs 16 0x108381a28052a83282b68673637272b163b886b5b265653281a565a382a372a3))).map Grid.toRows)
private def box19025_15_gram13_run0 : Option (Grid 12) := box19025_15_gram13_run0Rows.map Grid.ofRows
private theorem box19025_15_gram13_run0_eq : (box19025_15_gram11_right.bind (run row19025Orientation.signs 16 0x108381a28052a83282b68673637272b163b886b5b265653281a565a382a372a3)) = box19025_15_gram13_run0 := by decide +kernel

private theorem box19025_15_gram13_run : box19025_15_gram11_right.bind (run row19025Orientation.signs 16 0x108381a28052a83282b68673637272b163b886b5b265653281a565a382a372a3) = box19025_15_gram13_run0 :=
  box19025_15_gram13_run0_eq

def box19025_15_gram13 : Tree 12 := .close 16 0x108381a28052a83282b68673637272b163b886b5b265653281a565a382a372a3
private theorem box19025_15_gram13_checked : box19025_15_gram13.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box19025_15_gram13_run (by decide +kernel)

def box19025_15_gram11 : Tree 12 := .split 14 0x726363b8b3523210b2a386a0213032106052a05150212130321021a5 3 10 (-59784300140851) box19025_15_gram12 box19025_15_gram13
private theorem box19025_15_gram11_checked : box19025_15_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box19025_15_gram11_run box19025_15_gram11_left_eq box19025_15_gram11_right_eq box19025_15_gram12_checked box19025_15_gram13_checked

private def box19025_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram10_right.bind (run row19025Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19025_15_gram14_run0 : Option (Grid 12) := box19025_15_gram14_run0Rows.map Grid.ofRows
private theorem box19025_15_gram14_run0_eq : (box19025_15_gram10_right.bind (run row19025Orientation.signs 1 0xa031)) = box19025_15_gram14_run0 := by decide +kernel

private theorem box19025_15_gram14_run : box19025_15_gram10_right.bind (run row19025Orientation.signs 1 0xa031) = box19025_15_gram14_run0 :=
  box19025_15_gram14_run0_eq

def box19025_15_gram14 : Tree 12 := .close 1 0xa031
private theorem box19025_15_gram14_checked : box19025_15_gram14.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box19025_15_gram14_run (by decide +kernel)

def box19025_15_gram10 : Tree 12 := .split 4 0xa87387b3b3a7a853 1 10 (149312675883333) box19025_15_gram11 box19025_15_gram14
private theorem box19025_15_gram10_checked : box19025_15_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box19025_15_gram10_run box19025_15_gram10_left_eq box19025_15_gram10_right_eq box19025_15_gram11_checked box19025_15_gram14_checked

private def box19025_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram9_right.bind (run row19025Orientation.signs 5 0xa853603263a772a3a873))).map Grid.toRows)
private def box19025_15_gram15_run0 : Option (Grid 12) := box19025_15_gram15_run0Rows.map Grid.ofRows
private theorem box19025_15_gram15_run0_eq : (box19025_15_gram9_right.bind (run row19025Orientation.signs 5 0xa853603263a772a3a873)) = box19025_15_gram15_run0 := by decide +kernel

private theorem box19025_15_gram15_run : box19025_15_gram9_right.bind (run row19025Orientation.signs 5 0xa853603263a772a3a873) = box19025_15_gram15_run0 :=
  box19025_15_gram15_run0_eq

private def box19025_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram15_run0 0 0 1 10 (150257105876266) false).map Grid.toRows)
private def box19025_15_gram15_left : Option (Grid 12) := box19025_15_gram15_leftRows.map Grid.ofRows
private theorem box19025_15_gram15_left_eq : splitChild? row19025Orientation.signs box19025_15_gram15_run0 0 0 1 10 (150257105876266) false = box19025_15_gram15_left := by decide +kernel

private def box19025_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram15_run0 0 0 1 10 (150257105876266) true).map Grid.toRows)
private def box19025_15_gram15_right : Option (Grid 12) := box19025_15_gram15_rightRows.map Grid.ofRows
private theorem box19025_15_gram15_right_eq : splitChild? row19025Orientation.signs box19025_15_gram15_run0 0 0 1 10 (150257105876266) true = box19025_15_gram15_right := by decide +kernel

private def box19025_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram15_left.bind (run row19025Orientation.signs 20 0x2130321021a5a2536052a05150212130321021a5a2532130321021a5a253213032102130321021a5))).map Grid.toRows)
private def box19025_15_gram16_run0 : Option (Grid 12) := box19025_15_gram16_run0Rows.map Grid.ofRows
private theorem box19025_15_gram16_run0_eq : (box19025_15_gram15_left.bind (run row19025Orientation.signs 20 0x2130321021a5a2536052a05150212130321021a5a2532130321021a5a253213032102130321021a5)) = box19025_15_gram16_run0 := by decide +kernel

private theorem box19025_15_gram16_run : box19025_15_gram15_left.bind (run row19025Orientation.signs 20 0x2130321021a5a2536052a05150212130321021a5a2532130321021a5a253213032102130321021a5) = box19025_15_gram16_run0 :=
  box19025_15_gram16_run0_eq

private def box19025_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram16_run0 0 0 3 10 (-39845681349352) false).map Grid.toRows)
private def box19025_15_gram16_left : Option (Grid 12) := box19025_15_gram16_leftRows.map Grid.ofRows
private theorem box19025_15_gram16_left_eq : splitChild? row19025Orientation.signs box19025_15_gram16_run0 0 0 3 10 (-39845681349352) false = box19025_15_gram16_left := by decide +kernel

private def box19025_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_15_gram16_run0 0 0 3 10 (-39845681349352) true).map Grid.toRows)
private def box19025_15_gram16_right : Option (Grid 12) := box19025_15_gram16_rightRows.map Grid.ofRows
private theorem box19025_15_gram16_right_eq : splitChild? row19025Orientation.signs box19025_15_gram16_run0 0 0 3 10 (-39845681349352) true = box19025_15_gram16_right := by decide +kernel

private def box19025_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram16_left.bind (run row19025Orientation.signs 32 0x80528231803181302130321032a882b681a586a3a25381a263728052a83276b172b150212130321063b8a6b7b3a782b6b1a521a5b26582a372638653a25363726172b352653276b172b1b2a1ba2121307210321063b8b3a7b1a521a586a365a370a3a873a25363726172b35287b172b1b2a1a051ba215021213061207210321063b8b3a781a521a572a370a3a853a253b352b2a1a051502186a021303210))).map Grid.toRows)
private def box19025_15_gram17_run0 : Option (Grid 12) := box19025_15_gram17_run0Rows.map Grid.ofRows
private theorem box19025_15_gram17_run0_eq : (box19025_15_gram16_left.bind (run row19025Orientation.signs 32 0x80528231803181302130321032a882b681a586a3a25381a263728052a83276b172b150212130321063b8a6b7b3a782b6b1a521a5b26582a372638653a25363726172b352653276b172b1b2a1ba2121307210321063b8b3a7b1a521a586a365a370a3a873a25363726172b35287b172b1b2a1a051ba215021213061207210321063b8b3a781a521a572a370a3a853a253b352b2a1a051502186a021303210)) = box19025_15_gram17_run0 := by decide +kernel

private def box19025_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram17_run0.bind (run row19025Orientation.signs 32 0x80528231803181302130321032a882b681a586a3a25381a263728052a83276b172b150212130321063b8a6b7b3a782b6b1a521a5b26582a372638653a25363726172b352653276b172b1b2a1ba2121307210321063b8b3a7b1a521a586a3))).map Grid.toRows)
private def box19025_15_gram17_run32 : Option (Grid 12) := box19025_15_gram17_run32Rows.map Grid.ofRows
private theorem box19025_15_gram17_run32_eq : (box19025_15_gram17_run0.bind (run row19025Orientation.signs 32 0x80528231803181302130321032a882b681a586a3a25381a263728052a83276b172b150212130321063b8a6b7b3a782b6b1a521a5b26582a372638653a25363726172b352653276b172b1b2a1ba2121307210321063b8b3a7b1a521a586a3)) = box19025_15_gram17_run32 := by decide +kernel

private def box19025_15_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram17_run32.bind (run row19025Orientation.signs 15 0x80528231803181302130321032a882b681a586a3a25381a263728052a832))).map Grid.toRows)
private def box19025_15_gram17_run64 : Option (Grid 12) := box19025_15_gram17_run64Rows.map Grid.ofRows
private theorem box19025_15_gram17_run64_eq : (box19025_15_gram17_run32.bind (run row19025Orientation.signs 15 0x80528231803181302130321032a882b681a586a3a25381a263728052a832)) = box19025_15_gram17_run64 := by decide +kernel

private theorem box19025_15_gram17_run : box19025_15_gram16_left.bind (run row19025Orientation.signs 79 0x80528231803181302130321032a882b681a586a3a25381a263728052a83276b172b150212130321063b8a6b7b3a782b6b1a521a5b26582a372638653a25363726172b352653276b172b1b2a1ba2121307210321063b8b3a7b1a521a586a365a370a3a873a25363726172b35287b172b1b2a1a051ba215021213061207210321063b8b3a781a521a572a370a3a853a253b352b2a1a051502186a021303210) = box19025_15_gram17_run64 :=
  run_from_eq row19025Orientation.signs 32 47 0x80528231803181302130321032a882b681a586a3a25381a263728052a83276b172b150212130321063b8a6b7b3a782b6b1a521a5b26582a372638653a25363726172b352653276b172b1b2a1ba2121307210321063b8b3a7b1a521a586a365a370a3a873a25363726172b35287b172b1b2a1a051ba215021213061207210321063b8b3a781a521a572a370a3a853a253b352b2a1a051502186a021303210 box19025_15_gram17_run0_eq (run_from_eq row19025Orientation.signs 32 15 0x80528231803181302130321032a882b681a586a3a25381a263728052a83276b172b150212130321063b8a6b7b3a782b6b1a521a5b26582a372638653a25363726172b352653276b172b1b2a1ba2121307210321063b8b3a7b1a521a586a3 box19025_15_gram17_run32_eq (box19025_15_gram17_run64_eq))

def box19025_15_gram17 : Tree 12 := .close 79 0x80528231803181302130321032a882b681a586a3a25381a263728052a83276b172b150212130321063b8a6b7b3a782b6b1a521a5b26582a372638653a25363726172b352653276b172b1b2a1ba2121307210321063b8b3a7b1a521a586a365a370a3a873a25363726172b35287b172b1b2a1a051ba215021213061207210321063b8b3a781a521a572a370a3a853a253b352b2a1a051502186a021303210
private theorem box19025_15_gram17_checked : box19025_15_gram17.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box19025_15_gram17_run (by decide +kernel)

private def box19025_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram16_right.bind (run row19025Orientation.signs 15 0x8532321082b686a02130321082a321a380a3a853a2536052b2a1a0315021))).map Grid.toRows)
private def box19025_15_gram18_run0 : Option (Grid 12) := box19025_15_gram18_run0Rows.map Grid.ofRows
private theorem box19025_15_gram18_run0_eq : (box19025_15_gram16_right.bind (run row19025Orientation.signs 15 0x8532321082b686a02130321082a321a380a3a853a2536052b2a1a0315021)) = box19025_15_gram18_run0 := by decide +kernel

private theorem box19025_15_gram18_run : box19025_15_gram16_right.bind (run row19025Orientation.signs 15 0x8532321082b686a02130321082a321a380a3a853a2536052b2a1a0315021) = box19025_15_gram18_run0 :=
  box19025_15_gram18_run0_eq

def box19025_15_gram18 : Tree 12 := .close 15 0x8532321082b686a02130321082a321a380a3a853a2536052b2a1a0315021
private theorem box19025_15_gram18_checked : box19025_15_gram18.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box19025_15_gram18_run (by decide +kernel)

def box19025_15_gram16 : Tree 12 := .split 20 0x2130321021a5a2536052a05150212130321021a5a2532130321021a5a253213032102130321021a5 3 10 (-39845681349352) box19025_15_gram17 box19025_15_gram18
private theorem box19025_15_gram16_checked : box19025_15_gram16.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box19025_15_gram16_run box19025_15_gram16_left_eq box19025_15_gram16_right_eq box19025_15_gram17_checked box19025_15_gram18_checked

private def box19025_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram15_right.bind (run row19025Orientation.signs 32 0x853285b18130321082b6217681a586a3726363a261728052a83276b172b163b8a6b782b62176b26586a3726363a26172653276b163b8a6b772a686a3617276b172b1213063b8b2a672a686a365a382a3215363a2617272b186a032a0a6b761b7b3a761a7b2a672a6a6b5b3a5b1a571a3ba71a051a031))).map Grid.toRows)
private def box19025_15_gram19_run0 : Option (Grid 12) := box19025_15_gram19_run0Rows.map Grid.ofRows
private theorem box19025_15_gram19_run0_eq : (box19025_15_gram15_right.bind (run row19025Orientation.signs 32 0x853285b18130321082b6217681a586a3726363a261728052a83276b172b163b8a6b782b62176b26586a3726363a26172653276b163b8a6b772a686a3617276b172b1213063b8b2a672a686a365a382a3215363a2617272b186a032a0a6b761b7b3a761a7b2a672a6a6b5b3a5b1a571a3ba71a051a031)) = box19025_15_gram19_run0 := by decide +kernel

private def box19025_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram19_run0.bind (run row19025Orientation.signs 27 0x853285b18130321082b6217681a586a3726363a261728052a83276b172b163b8a6b782b62176b26586a3726363a26172653276b163b8))).map Grid.toRows)
private def box19025_15_gram19_run32 : Option (Grid 12) := box19025_15_gram19_run32Rows.map Grid.ofRows
private theorem box19025_15_gram19_run32_eq : (box19025_15_gram19_run0.bind (run row19025Orientation.signs 27 0x853285b18130321082b6217681a586a3726363a261728052a83276b172b163b8a6b782b62176b26586a3726363a26172653276b163b8)) = box19025_15_gram19_run32 := by decide +kernel

private theorem box19025_15_gram19_run : box19025_15_gram15_right.bind (run row19025Orientation.signs 59 0x853285b18130321082b6217681a586a3726363a261728052a83276b172b163b8a6b782b62176b26586a3726363a26172653276b163b8a6b772a686a3617276b172b1213063b8b2a672a686a365a382a3215363a2617272b186a032a0a6b761b7b3a761a7b2a672a6a6b5b3a5b1a571a3ba71a051a031) = box19025_15_gram19_run32 :=
  run_from_eq row19025Orientation.signs 32 27 0x853285b18130321082b6217681a586a3726363a261728052a83276b172b163b8a6b782b62176b26586a3726363a26172653276b163b8a6b772a686a3617276b172b1213063b8b2a672a686a365a382a3215363a2617272b186a032a0a6b761b7b3a761a7b2a672a6a6b5b3a5b1a571a3ba71a051a031 box19025_15_gram19_run0_eq (box19025_15_gram19_run32_eq)

def box19025_15_gram19 : Tree 12 := .close 59 0x853285b18130321082b6217681a586a3726363a261728052a83276b172b163b8a6b782b62176b26586a3726363a26172653276b163b8a6b772a686a3617276b172b1213063b8b2a672a686a365a382a3215363a2617272b186a032a0a6b761b7b3a761a7b2a672a6a6b5b3a5b1a571a3ba71a051a031
private theorem box19025_15_gram19_checked : box19025_15_gram19.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box19025_15_gram19_run (by decide +kernel)

def box19025_15_gram15 : Tree 12 := .split 5 0xa853603263a772a3a873 1 10 (150257105876266) box19025_15_gram16 box19025_15_gram19
private theorem box19025_15_gram15_checked : box19025_15_gram15.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box19025_15_gram15_run box19025_15_gram15_left_eq box19025_15_gram15_right_eq box19025_15_gram16_checked box19025_15_gram19_checked

def box19025_15_gram9 : Tree 12 := .split 1 0xb1a5 3 10 (-49814990745101) box19025_15_gram10 box19025_15_gram15
private theorem box19025_15_gram9_checked : box19025_15_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box19025_15_gram9_run box19025_15_gram9_left_eq box19025_15_gram9_right_eq box19025_15_gram10_checked box19025_15_gram15_checked

private def box19025_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_15_gram8_right.bind (run row19025Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19025_15_gram20_run0 : Option (Grid 12) := box19025_15_gram20_run0Rows.map Grid.ofRows
private theorem box19025_15_gram20_run0_eq : (box19025_15_gram8_right.bind (run row19025Orientation.signs 1 0xa031)) = box19025_15_gram20_run0 := by decide +kernel

private theorem box19025_15_gram20_run : box19025_15_gram8_right.bind (run row19025Orientation.signs 1 0xa031) = box19025_15_gram20_run0 :=
  box19025_15_gram20_run0_eq

def box19025_15_gram20 : Tree 12 := .close 1 0xa031
private theorem box19025_15_gram20_checked : box19025_15_gram20.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box19025_15_gram20_run (by decide +kernel)

def box19025_15_gram8 : Tree 12 := .split 1 0x63a7 1 10 (170071023133990) box19025_15_gram9 box19025_15_gram20
private theorem box19025_15_gram8_checked : box19025_15_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box19025_15_gram8_run box19025_15_gram8_left_eq box19025_15_gram8_right_eq box19025_15_gram9_checked box19025_15_gram20_checked

def box19025_15_gram6 : Tree 12 := .split 2 0xa6b7ba71 3 10 (-69753609536600) box19025_15_gram7 box19025_15_gram8
private theorem box19025_15_gram6_checked : box19025_15_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_15_gram6_run box19025_15_gram6_left_eq box19025_15_gram6_right_eq box19025_15_gram7_checked box19025_15_gram8_checked

def box19025_15_gram2 : Tree 12 := .split 8 0x50212130321021303210215382303210 1 10 (130443188618542) box19025_15_gram3 box19025_15_gram6
private theorem box19025_15_gram2_checked : box19025_15_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_15_gram2_run box19025_15_gram2_left_eq box19025_15_gram2_right_eq box19025_15_gram3_checked box19025_15_gram6_checked

def box19025_15_gram0 : Tree 12 := .split 14 0x21303210215321303210215332108153215365a287b1814021303210 3 10 (-109630847119598) box19025_15_gram1 box19025_15_gram2
private theorem box19025_15_gram0_checked : box19025_15_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_15_start = true :=
  Tree.checkToFrom_split_eq box19025_15_gram0_run box19025_15_gram0_left_eq box19025_15_gram0_right_eq box19025_15_gram1_checked box19025_15_gram2_checked

def box19025_15 : CoherenceTree 12 := .box box19025_15_gram0

theorem box19025_15_checked : box19025_15.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box19025_15_gram0)
    box19025_15_start_eq box19025_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
