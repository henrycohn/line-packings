module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box19025_14_start : Option (Grid 12) := box19025_14_startRows.map Grid.ofRows
private theorem box19025_14_start_eq : (some (angleStart row19025Pattern row19025Cuts (208959985835573, 209329421742506))) = box19025_14_start := by decide +kernel

private def box19025_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_start.bind (run row19025Orientation.signs 17 0x21303210215321303210213032102153213032108153215365a287b1814021303210))).map Grid.toRows)
private def box19025_14_gram0_run0 : Option (Grid 12) := box19025_14_gram0_run0Rows.map Grid.ofRows
private theorem box19025_14_gram0_run0_eq : (box19025_14_start.bind (run row19025Orientation.signs 17 0x21303210215321303210213032102153213032108153215365a287b1814021303210)) = box19025_14_gram0_run0 := by decide +kernel

private theorem box19025_14_gram0_run : box19025_14_start.bind (run row19025Orientation.signs 17 0x21303210215321303210213032102153213032108153215365a287b1814021303210) = box19025_14_gram0_run0 :=
  box19025_14_gram0_run0_eq

private def box19025_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram0_run0 0 0 3 10 (-109269483997290) false).map Grid.toRows)
private def box19025_14_gram0_left : Option (Grid 12) := box19025_14_gram0_leftRows.map Grid.ofRows
private theorem box19025_14_gram0_left_eq : splitChild? row19025Orientation.signs box19025_14_gram0_run0 0 0 3 10 (-109269483997290) false = box19025_14_gram0_left := by decide +kernel

private def box19025_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram0_run0 0 0 3 10 (-109269483997290) true).map Grid.toRows)
private def box19025_14_gram0_right : Option (Grid 12) := box19025_14_gram0_rightRows.map Grid.ofRows
private theorem box19025_14_gram0_right_eq : splitChild? row19025Orientation.signs box19025_14_gram0_run0 0 0 3 10 (-109269483997290) true = box19025_14_gram0_right := by decide +kernel

private def box19025_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram0_left.bind (run row19025Orientation.signs 14 0xb253b352b23121303210b3a721a5a183a873ba53a853a35221303210))).map Grid.toRows)
private def box19025_14_gram1_run0 : Option (Grid 12) := box19025_14_gram1_run0Rows.map Grid.ofRows
private theorem box19025_14_gram1_run0_eq : (box19025_14_gram0_left.bind (run row19025Orientation.signs 14 0xb253b352b23121303210b3a721a5a183a873ba53a853a35221303210)) = box19025_14_gram1_run0 := by decide +kernel

private theorem box19025_14_gram1_run : box19025_14_gram0_left.bind (run row19025Orientation.signs 14 0xb253b352b23121303210b3a721a5a183a873ba53a853a35221303210) = box19025_14_gram1_run0 :=
  box19025_14_gram1_run0_eq

def box19025_14_gram1 : Tree 12 := .close 14 0xb253b352b23121303210b3a721a5a183a873ba53a853a35221303210
private theorem box19025_14_gram1_checked : box19025_14_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_14_gram1_run (by decide +kernel)

private def box19025_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram0_right.bind (run row19025Orientation.signs 3 0x605250218230))).map Grid.toRows)
private def box19025_14_gram2_run0 : Option (Grid 12) := box19025_14_gram2_run0Rows.map Grid.ofRows
private theorem box19025_14_gram2_run0_eq : (box19025_14_gram0_right.bind (run row19025Orientation.signs 3 0x605250218230)) = box19025_14_gram2_run0 := by decide +kernel

private theorem box19025_14_gram2_run : box19025_14_gram0_right.bind (run row19025Orientation.signs 3 0x605250218230) = box19025_14_gram2_run0 :=
  box19025_14_gram2_run0_eq

private def box19025_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram2_run0 0 0 1 10 (130142955362347) false).map Grid.toRows)
private def box19025_14_gram2_left : Option (Grid 12) := box19025_14_gram2_leftRows.map Grid.ofRows
private theorem box19025_14_gram2_left_eq : splitChild? row19025Orientation.signs box19025_14_gram2_run0 0 0 1 10 (130142955362347) false = box19025_14_gram2_left := by decide +kernel

private def box19025_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram2_run0 0 0 1 10 (130142955362347) true).map Grid.toRows)
private def box19025_14_gram2_right : Option (Grid 12) := box19025_14_gram2_rightRows.map Grid.ofRows
private theorem box19025_14_gram2_right_eq : splitChild? row19025Orientation.signs box19025_14_gram2_run0 0 0 1 10 (130142955362347) true = box19025_14_gram2_right := by decide +kernel

private def box19025_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram2_left.bind (run row19025Orientation.signs 24 0xa3b78253b352b2a1ba21a1323210a3b7b352b2a1ba2121306320321021303210a1526052b2a1502182302130321021a5))).map Grid.toRows)
private def box19025_14_gram3_run0 : Option (Grid 12) := box19025_14_gram3_run0Rows.map Grid.ofRows
private theorem box19025_14_gram3_run0_eq : (box19025_14_gram2_left.bind (run row19025Orientation.signs 24 0xa3b78253b352b2a1ba21a1323210a3b7b352b2a1ba2121306320321021303210a1526052b2a1502182302130321021a5)) = box19025_14_gram3_run0 := by decide +kernel

private theorem box19025_14_gram3_run : box19025_14_gram2_left.bind (run row19025Orientation.signs 24 0xa3b78253b352b2a1ba21a1323210a3b7b352b2a1ba2121306320321021303210a1526052b2a1502182302130321021a5) = box19025_14_gram3_run0 :=
  box19025_14_gram3_run0_eq

private def box19025_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram3_run0 0 0 1 10 (102099437218935) false).map Grid.toRows)
private def box19025_14_gram3_left : Option (Grid 12) := box19025_14_gram3_leftRows.map Grid.ofRows
private theorem box19025_14_gram3_left_eq : splitChild? row19025Orientation.signs box19025_14_gram3_run0 0 0 1 10 (102099437218935) false = box19025_14_gram3_left := by decide +kernel

private def box19025_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram3_run0 0 0 1 10 (102099437218935) true).map Grid.toRows)
private def box19025_14_gram3_right : Option (Grid 12) := box19025_14_gram3_rightRows.map Grid.ofRows
private theorem box19025_14_gram3_right_eq : splitChild? row19025Orientation.signs box19025_14_gram3_run0 0 0 1 10 (102099437218935) true = box19025_14_gram3_right := by decide +kernel

private def box19025_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram3_left.bind (run row19025Orientation.signs 2 0xa251a231))).map Grid.toRows)
private def box19025_14_gram4_run0 : Option (Grid 12) := box19025_14_gram4_run0Rows.map Grid.ofRows
private theorem box19025_14_gram4_run0_eq : (box19025_14_gram3_left.bind (run row19025Orientation.signs 2 0xa251a231)) = box19025_14_gram4_run0 := by decide +kernel

private theorem box19025_14_gram4_run : box19025_14_gram3_left.bind (run row19025Orientation.signs 2 0xa251a231) = box19025_14_gram4_run0 :=
  box19025_14_gram4_run0_eq

def box19025_14_gram4 : Tree 12 := .close 2 0xa251a231
private theorem box19025_14_gram4_checked : box19025_14_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box19025_14_gram4_run (by decide +kernel)

private def box19025_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram3_right.bind (run row19025Orientation.signs 18 0x853282b686b5653263b863a286a063a0a6b7a3b7b3a7a873a853b352b2a1a051ba21a321))).map Grid.toRows)
private def box19025_14_gram5_run0 : Option (Grid 12) := box19025_14_gram5_run0Rows.map Grid.ofRows
private theorem box19025_14_gram5_run0_eq : (box19025_14_gram3_right.bind (run row19025Orientation.signs 18 0x853282b686b5653263b863a286a063a0a6b7a3b7b3a7a873a853b352b2a1a051ba21a321)) = box19025_14_gram5_run0 := by decide +kernel

private theorem box19025_14_gram5_run : box19025_14_gram3_right.bind (run row19025Orientation.signs 18 0x853282b686b5653263b863a286a063a0a6b7a3b7b3a7a873a853b352b2a1a051ba21a321) = box19025_14_gram5_run0 :=
  box19025_14_gram5_run0_eq

def box19025_14_gram5 : Tree 12 := .close 18 0x853282b686b5653263b863a286a063a0a6b7a3b7b3a7a873a853b352b2a1a051ba21a321
private theorem box19025_14_gram5_checked : box19025_14_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box19025_14_gram5_run (by decide +kernel)

def box19025_14_gram3 : Tree 12 := .split 24 0xa3b78253b352b2a1ba21a1323210a3b7b352b2a1ba2121306320321021303210a1526052b2a1502182302130321021a5 1 10 (102099437218935) box19025_14_gram4 box19025_14_gram5
private theorem box19025_14_gram3_checked : box19025_14_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box19025_14_gram3_run box19025_14_gram3_left_eq box19025_14_gram3_right_eq box19025_14_gram4_checked box19025_14_gram5_checked

private def box19025_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram2_right.bind (run row19025Orientation.signs 1 0xba71))).map Grid.toRows)
private def box19025_14_gram6_run0 : Option (Grid 12) := box19025_14_gram6_run0Rows.map Grid.ofRows
private theorem box19025_14_gram6_run0_eq : (box19025_14_gram2_right.bind (run row19025Orientation.signs 1 0xba71)) = box19025_14_gram6_run0 := by decide +kernel

private theorem box19025_14_gram6_run : box19025_14_gram2_right.bind (run row19025Orientation.signs 1 0xba71) = box19025_14_gram6_run0 :=
  box19025_14_gram6_run0_eq

private def box19025_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram6_run0 0 0 3 10 (-69023923128000) false).map Grid.toRows)
private def box19025_14_gram6_left : Option (Grid 12) := box19025_14_gram6_leftRows.map Grid.ofRows
private theorem box19025_14_gram6_left_eq : splitChild? row19025Orientation.signs box19025_14_gram6_run0 0 0 3 10 (-69023923128000) false = box19025_14_gram6_left := by decide +kernel

private def box19025_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram6_run0 0 0 3 10 (-69023923128000) true).map Grid.toRows)
private def box19025_14_gram6_right : Option (Grid 12) := box19025_14_gram6_rightRows.map Grid.ofRows
private theorem box19025_14_gram6_right_eq : splitChild? row19025Orientation.signs box19025_14_gram6_run0 0 0 3 10 (-69023923128000) true = box19025_14_gram6_right := by decide +kernel

private def box19025_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram6_left.bind (run row19025Orientation.signs 32 0x321032a721a5a2737263637272b12130b210321063b772b521a57583a1837183b052b03181a587b3b2a381a3a873b07387b175b1b3a7b1a581a570a3a183a873a853a031))).map Grid.toRows)
private def box19025_14_gram7_run0 : Option (Grid 12) := box19025_14_gram7_run0Rows.map Grid.ofRows
private theorem box19025_14_gram7_run0_eq : (box19025_14_gram6_left.bind (run row19025Orientation.signs 32 0x321032a721a5a2737263637272b12130b210321063b772b521a57583a1837183b052b03181a587b3b2a381a3a873b07387b175b1b3a7b1a581a570a3a183a873a853a031)) = box19025_14_gram7_run0 := by decide +kernel

private def box19025_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram7_run0.bind (run row19025Orientation.signs 2 0x321032a7))).map Grid.toRows)
private def box19025_14_gram7_run32 : Option (Grid 12) := box19025_14_gram7_run32Rows.map Grid.ofRows
private theorem box19025_14_gram7_run32_eq : (box19025_14_gram7_run0.bind (run row19025Orientation.signs 2 0x321032a7)) = box19025_14_gram7_run32 := by decide +kernel

private theorem box19025_14_gram7_run : box19025_14_gram6_left.bind (run row19025Orientation.signs 34 0x321032a721a5a2737263637272b12130b210321063b772b521a57583a1837183b052b03181a587b3b2a381a3a873b07387b175b1b3a7b1a581a570a3a183a873a853a031) = box19025_14_gram7_run32 :=
  run_from_eq row19025Orientation.signs 32 2 0x321032a721a5a2737263637272b12130b210321063b772b521a57583a1837183b052b03181a587b3b2a381a3a873b07387b175b1b3a7b1a581a570a3a183a873a853a031 box19025_14_gram7_run0_eq (box19025_14_gram7_run32_eq)

def box19025_14_gram7 : Tree 12 := .close 34 0x321032a721a5a2737263637272b12130b210321063b772b521a57583a1837183b052b03181a587b3b2a381a3a873b07387b175b1b3a7b1a581a570a3a183a873a853a031
private theorem box19025_14_gram7_checked : box19025_14_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box19025_14_gram7_run (by decide +kernel)

private def box19025_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram6_right.bind (run row19025Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box19025_14_gram8_run0 : Option (Grid 12) := box19025_14_gram8_run0Rows.map Grid.ofRows
private theorem box19025_14_gram8_run0_eq : (box19025_14_gram6_right.bind (run row19025Orientation.signs 1 0x63a7)) = box19025_14_gram8_run0 := by decide +kernel

private theorem box19025_14_gram8_run : box19025_14_gram6_right.bind (run row19025Orientation.signs 1 0x63a7) = box19025_14_gram8_run0 :=
  box19025_14_gram8_run0_eq

private def box19025_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram8_run0 0 0 1 10 (169736188552426) false).map Grid.toRows)
private def box19025_14_gram8_left : Option (Grid 12) := box19025_14_gram8_leftRows.map Grid.ofRows
private theorem box19025_14_gram8_left_eq : splitChild? row19025Orientation.signs box19025_14_gram8_run0 0 0 1 10 (169736188552426) false = box19025_14_gram8_left := by decide +kernel

private def box19025_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram8_run0 0 0 1 10 (169736188552426) true).map Grid.toRows)
private def box19025_14_gram8_right : Option (Grid 12) := box19025_14_gram8_rightRows.map Grid.ofRows
private theorem box19025_14_gram8_right_eq : splitChild? row19025Orientation.signs box19025_14_gram8_run0 0 0 1 10 (169736188552426) true = box19025_14_gram8_right := by decide +kernel

private theorem box19025_14_gram9_run : box19025_14_gram8_left.bind (run row19025Orientation.signs 0 0x0) = box19025_14_gram8_left :=
  run_from_zero row19025Orientation.signs 0 box19025_14_gram8_left

private def box19025_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram8_left 0 0 3 10 (-48901142693355) false).map Grid.toRows)
private def box19025_14_gram9_left : Option (Grid 12) := box19025_14_gram9_leftRows.map Grid.ofRows
private theorem box19025_14_gram9_left_eq : splitChild? row19025Orientation.signs box19025_14_gram8_left 0 0 3 10 (-48901142693355) false = box19025_14_gram9_left := by decide +kernel

private def box19025_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram8_left 0 0 3 10 (-48901142693355) true).map Grid.toRows)
private def box19025_14_gram9_right : Option (Grid 12) := box19025_14_gram9_rightRows.map Grid.ofRows
private theorem box19025_14_gram9_right_eq : splitChild? row19025Orientation.signs box19025_14_gram8_left 0 0 3 10 (-48901142693355) true = box19025_14_gram9_right := by decide +kernel

private def box19025_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram9_left.bind (run row19025Orientation.signs 4 0xa87387b3b3a7a853))).map Grid.toRows)
private def box19025_14_gram10_run0 : Option (Grid 12) := box19025_14_gram10_run0Rows.map Grid.ofRows
private theorem box19025_14_gram10_run0_eq : (box19025_14_gram9_left.bind (run row19025Orientation.signs 4 0xa87387b3b3a7a853)) = box19025_14_gram10_run0 := by decide +kernel

private theorem box19025_14_gram10_run : box19025_14_gram9_left.bind (run row19025Orientation.signs 4 0xa87387b3b3a7a853) = box19025_14_gram10_run0 :=
  box19025_14_gram10_run0_eq

private def box19025_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram10_run0 0 0 1 10 (149939571957386) false).map Grid.toRows)
private def box19025_14_gram10_left : Option (Grid 12) := box19025_14_gram10_leftRows.map Grid.ofRows
private theorem box19025_14_gram10_left_eq : splitChild? row19025Orientation.signs box19025_14_gram10_run0 0 0 1 10 (149939571957386) false = box19025_14_gram10_left := by decide +kernel

private def box19025_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram10_run0 0 0 1 10 (149939571957386) true).map Grid.toRows)
private def box19025_14_gram10_right : Option (Grid 12) := box19025_14_gram10_rightRows.map Grid.ofRows
private theorem box19025_14_gram10_right_eq : splitChild? row19025Orientation.signs box19025_14_gram10_run0 0 0 1 10 (149939571957386) true = box19025_14_gram10_right := by decide +kernel

private def box19025_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram10_left.bind (run row19025Orientation.signs 26 0x63b8b3a77263b35286a0321063b8a6b7b1a5b2a3b3526052a051ba21502186a021303210a6b76052b2a1a05150212130321021a5))).map Grid.toRows)
private def box19025_14_gram11_run0 : Option (Grid 12) := box19025_14_gram11_run0Rows.map Grid.ofRows
private theorem box19025_14_gram11_run0_eq : (box19025_14_gram10_left.bind (run row19025Orientation.signs 26 0x63b8b3a77263b35286a0321063b8a6b7b1a5b2a3b3526052a051ba21502186a021303210a6b76052b2a1a05150212130321021a5)) = box19025_14_gram11_run0 := by decide +kernel

private theorem box19025_14_gram11_run : box19025_14_gram10_left.bind (run row19025Orientation.signs 26 0x63b8b3a77263b35286a0321063b8a6b7b1a5b2a3b3526052a051ba21502186a021303210a6b76052b2a1a05150212130321021a5) = box19025_14_gram11_run0 :=
  box19025_14_gram11_run0_eq

private def box19025_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram11_run0 0 0 3 10 (-58962532910678) false).map Grid.toRows)
private def box19025_14_gram11_left : Option (Grid 12) := box19025_14_gram11_leftRows.map Grid.ofRows
private theorem box19025_14_gram11_left_eq : splitChild? row19025Orientation.signs box19025_14_gram11_run0 0 0 3 10 (-58962532910678) false = box19025_14_gram11_left := by decide +kernel

private def box19025_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram11_run0 0 0 3 10 (-58962532910678) true).map Grid.toRows)
private def box19025_14_gram11_right : Option (Grid 12) := box19025_14_gram11_rightRows.map Grid.ofRows
private theorem box19025_14_gram11_right_eq : splitChild? row19025Orientation.signs box19025_14_gram11_run0 0 0 3 10 (-58962532910678) true = box19025_14_gram11_right := by decide +kernel

private def box19025_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram11_left.bind (run row19025Orientation.signs 31 0x321032a821b7b2a782b62176a2b5b1a57183ba73867363726172b352615272b187b3b2a372a37183ba73b352721061b7b3a781a5b2a381a370a3a873a853))).map Grid.toRows)
private def box19025_14_gram12_run0 : Option (Grid 12) := box19025_14_gram12_run0Rows.map Grid.ofRows
private theorem box19025_14_gram12_run0_eq : (box19025_14_gram11_left.bind (run row19025Orientation.signs 31 0x321032a821b7b2a782b62176a2b5b1a57183ba73867363726172b352615272b187b3b2a372a37183ba73b352721061b7b3a781a5b2a381a370a3a873a853)) = box19025_14_gram12_run0 := by decide +kernel

private theorem box19025_14_gram12_run : box19025_14_gram11_left.bind (run row19025Orientation.signs 31 0x321032a821b7b2a782b62176a2b5b1a57183ba73867363726172b352615272b187b3b2a372a37183ba73b352721061b7b3a781a5b2a381a370a3a873a853) = box19025_14_gram12_run0 :=
  box19025_14_gram12_run0_eq

def box19025_14_gram12 : Tree 12 := .close 31 0x321032a821b7b2a782b62176a2b5b1a57183ba73867363726172b352615272b187b3b2a372a37183ba73b352721061b7b3a781a5b2a381a370a3a873a853
private theorem box19025_14_gram12_checked : box19025_14_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box19025_14_gram12_run (by decide +kernel)

private def box19025_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram11_right.bind (run row19025Orientation.signs 14 0x108381a28052a83282b68673637272b1b265653281a565a382a372a3))).map Grid.toRows)
private def box19025_14_gram13_run0 : Option (Grid 12) := box19025_14_gram13_run0Rows.map Grid.ofRows
private theorem box19025_14_gram13_run0_eq : (box19025_14_gram11_right.bind (run row19025Orientation.signs 14 0x108381a28052a83282b68673637272b1b265653281a565a382a372a3)) = box19025_14_gram13_run0 := by decide +kernel

private theorem box19025_14_gram13_run : box19025_14_gram11_right.bind (run row19025Orientation.signs 14 0x108381a28052a83282b68673637272b1b265653281a565a382a372a3) = box19025_14_gram13_run0 :=
  box19025_14_gram13_run0_eq

def box19025_14_gram13 : Tree 12 := .close 14 0x108381a28052a83282b68673637272b1b265653281a565a382a372a3
private theorem box19025_14_gram13_checked : box19025_14_gram13.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box19025_14_gram13_run (by decide +kernel)

def box19025_14_gram11 : Tree 12 := .split 26 0x63b8b3a77263b35286a0321063b8a6b7b1a5b2a3b3526052a051ba21502186a021303210a6b76052b2a1a05150212130321021a5 3 10 (-58962532910678) box19025_14_gram12 box19025_14_gram13
private theorem box19025_14_gram11_checked : box19025_14_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box19025_14_gram11_run box19025_14_gram11_left_eq box19025_14_gram11_right_eq box19025_14_gram12_checked box19025_14_gram13_checked

private def box19025_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram10_right.bind (run row19025Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19025_14_gram14_run0 : Option (Grid 12) := box19025_14_gram14_run0Rows.map Grid.ofRows
private theorem box19025_14_gram14_run0_eq : (box19025_14_gram10_right.bind (run row19025Orientation.signs 1 0xa031)) = box19025_14_gram14_run0 := by decide +kernel

private theorem box19025_14_gram14_run : box19025_14_gram10_right.bind (run row19025Orientation.signs 1 0xa031) = box19025_14_gram14_run0 :=
  box19025_14_gram14_run0_eq

def box19025_14_gram14 : Tree 12 := .close 1 0xa031
private theorem box19025_14_gram14_checked : box19025_14_gram14.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box19025_14_gram14_run (by decide +kernel)

def box19025_14_gram10 : Tree 12 := .split 4 0xa87387b3b3a7a853 1 10 (149939571957386) box19025_14_gram11 box19025_14_gram14
private theorem box19025_14_gram10_checked : box19025_14_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box19025_14_gram10_run box19025_14_gram10_left_eq box19025_14_gram10_right_eq box19025_14_gram11_checked box19025_14_gram14_checked

private def box19025_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram9_right.bind (run row19025Orientation.signs 4 0x65a3a85363a7a873))).map Grid.toRows)
private def box19025_14_gram15_run0 : Option (Grid 12) := box19025_14_gram15_run0Rows.map Grid.ofRows
private theorem box19025_14_gram15_run0_eq : (box19025_14_gram9_right.bind (run row19025Orientation.signs 4 0x65a3a85363a7a873)) = box19025_14_gram15_run0 := by decide +kernel

private theorem box19025_14_gram15_run : box19025_14_gram9_right.bind (run row19025Orientation.signs 4 0x65a3a85363a7a873) = box19025_14_gram15_run0 :=
  box19025_14_gram15_run0_eq

private def box19025_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram15_run0 0 0 1 10 (149939571957386) false).map Grid.toRows)
private def box19025_14_gram15_left : Option (Grid 12) := box19025_14_gram15_leftRows.map Grid.ofRows
private theorem box19025_14_gram15_left_eq : splitChild? row19025Orientation.signs box19025_14_gram15_run0 0 0 1 10 (149939571957386) false = box19025_14_gram15_left := by decide +kernel

private def box19025_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram15_run0 0 0 1 10 (149939571957386) true).map Grid.toRows)
private def box19025_14_gram15_right : Option (Grid 12) := box19025_14_gram15_rightRows.map Grid.ofRows
private theorem box19025_14_gram15_right_eq : splitChild? row19025Orientation.signs box19025_14_gram15_run0 0 0 1 10 (149939571957386) true = box19025_14_gram15_right := by decide +kernel

private def box19025_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram15_left.bind (run row19025Orientation.signs 23 0xa6b721a5a2536052a051ba21502121303210b1a521a5a2532130321021a5a2532130321021a5a2532130321021a5))).map Grid.toRows)
private def box19025_14_gram16_run0 : Option (Grid 12) := box19025_14_gram16_run0Rows.map Grid.ofRows
private theorem box19025_14_gram16_run0_eq : (box19025_14_gram15_left.bind (run row19025Orientation.signs 23 0xa6b721a5a2536052a051ba21502121303210b1a521a5a2532130321021a5a2532130321021a5a2532130321021a5)) = box19025_14_gram16_run0 := by decide +kernel

private theorem box19025_14_gram16_run : box19025_14_gram15_left.bind (run row19025Orientation.signs 23 0xa6b721a5a2536052a051ba21502121303210b1a521a5a2532130321021a5a2532130321021a5a2532130321021a5) = box19025_14_gram16_run0 :=
  box19025_14_gram16_run0_eq

private def box19025_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram16_run0 0 0 3 10 (-38839752476033) false).map Grid.toRows)
private def box19025_14_gram16_left : Option (Grid 12) := box19025_14_gram16_leftRows.map Grid.ofRows
private theorem box19025_14_gram16_left_eq : splitChild? row19025Orientation.signs box19025_14_gram16_run0 0 0 3 10 (-38839752476033) false = box19025_14_gram16_left := by decide +kernel

private def box19025_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_14_gram16_run0 0 0 3 10 (-38839752476033) true).map Grid.toRows)
private def box19025_14_gram16_right : Option (Grid 12) := box19025_14_gram16_rightRows.map Grid.ofRows
private theorem box19025_14_gram16_right_eq : splitChild? row19025Orientation.signs box19025_14_gram16_run0 0 0 3 10 (-38839752476033) true = box19025_14_gram16_right := by decide +kernel

private def box19025_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram16_left.bind (run row19025Orientation.signs 32 0x312032a821a882b681a586a382a3a6726372a83276b172b163b882b6b1a57263865363726172653272b186a07210321063b8a6b7b3a721a572a370a3a853a253b352b2a1ba2186a0213061203210))).map Grid.toRows)
private def box19025_14_gram17_run0 : Option (Grid 12) := box19025_14_gram17_run0Rows.map Grid.ofRows
private theorem box19025_14_gram17_run0_eq : (box19025_14_gram16_left.bind (run row19025Orientation.signs 32 0x312032a821a882b681a586a382a3a6726372a83276b172b163b882b6b1a57263865363726172653272b186a07210321063b8a6b7b3a721a572a370a3a853a253b352b2a1ba2186a0213061203210)) = box19025_14_gram17_run0 := by decide +kernel

private def box19025_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram17_run0.bind (run row19025Orientation.signs 7 0x312032a821a882b681a586a382a3))).map Grid.toRows)
private def box19025_14_gram17_run32 : Option (Grid 12) := box19025_14_gram17_run32Rows.map Grid.ofRows
private theorem box19025_14_gram17_run32_eq : (box19025_14_gram17_run0.bind (run row19025Orientation.signs 7 0x312032a821a882b681a586a382a3)) = box19025_14_gram17_run32 := by decide +kernel

private theorem box19025_14_gram17_run : box19025_14_gram16_left.bind (run row19025Orientation.signs 39 0x312032a821a882b681a586a382a3a6726372a83276b172b163b882b6b1a57263865363726172653272b186a07210321063b8a6b7b3a721a572a370a3a853a253b352b2a1ba2186a0213061203210) = box19025_14_gram17_run32 :=
  run_from_eq row19025Orientation.signs 32 7 0x312032a821a882b681a586a382a3a6726372a83276b172b163b882b6b1a57263865363726172653272b186a07210321063b8a6b7b3a721a572a370a3a853a253b352b2a1ba2186a0213061203210 box19025_14_gram17_run0_eq (box19025_14_gram17_run32_eq)

def box19025_14_gram17 : Tree 12 := .close 39 0x312032a821a882b681a586a382a3a6726372a83276b172b163b882b6b1a57263865363726172653272b186a07210321063b8a6b7b3a721a572a370a3a853a253b352b2a1ba2186a0213061203210
private theorem box19025_14_gram17_checked : box19025_14_gram17.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box19025_14_gram17_run (by decide +kernel)

private def box19025_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram16_right.bind (run row19025Orientation.signs 12 0x312032a882b6b251a23186a02130321021a380a3a853a031))).map Grid.toRows)
private def box19025_14_gram18_run0 : Option (Grid 12) := box19025_14_gram18_run0Rows.map Grid.ofRows
private theorem box19025_14_gram18_run0_eq : (box19025_14_gram16_right.bind (run row19025Orientation.signs 12 0x312032a882b6b251a23186a02130321021a380a3a853a031)) = box19025_14_gram18_run0 := by decide +kernel

private theorem box19025_14_gram18_run : box19025_14_gram16_right.bind (run row19025Orientation.signs 12 0x312032a882b6b251a23186a02130321021a380a3a853a031) = box19025_14_gram18_run0 :=
  box19025_14_gram18_run0_eq

def box19025_14_gram18 : Tree 12 := .close 12 0x312032a882b6b251a23186a02130321021a380a3a853a031
private theorem box19025_14_gram18_checked : box19025_14_gram18.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box19025_14_gram18_run (by decide +kernel)

def box19025_14_gram16 : Tree 12 := .split 23 0xa6b721a5a2536052a051ba21502121303210b1a521a5a2532130321021a5a2532130321021a5a2532130321021a5 3 10 (-38839752476033) box19025_14_gram17 box19025_14_gram18
private theorem box19025_14_gram16_checked : box19025_14_gram16.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box19025_14_gram16_run box19025_14_gram16_left_eq box19025_14_gram16_right_eq box19025_14_gram17_checked box19025_14_gram18_checked

private def box19025_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram15_right.bind (run row19025Orientation.signs 32 0x108381a28052a83282b686a3825363a2a83263b8a6b782b686a3637276b172b1502132a0213063b886a3a253215363a2617272b132a0213063b8b2a672a672a3a25386a082a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031))).map Grid.toRows)
private def box19025_14_gram19_run0 : Option (Grid 12) := box19025_14_gram19_run0Rows.map Grid.ofRows
private theorem box19025_14_gram19_run0_eq : (box19025_14_gram15_right.bind (run row19025Orientation.signs 32 0x108381a28052a83282b686a3825363a2a83263b8a6b782b686a3637276b172b1502132a0213063b886a3a253215363a2617272b132a0213063b8b2a672a672a3a25386a082a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031)) = box19025_14_gram19_run0 := by decide +kernel

private def box19025_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram19_run0.bind (run row19025Orientation.signs 14 0x108381a28052a83282b686a3825363a2a83263b8a6b782b686a36372))).map Grid.toRows)
private def box19025_14_gram19_run32 : Option (Grid 12) := box19025_14_gram19_run32Rows.map Grid.ofRows
private theorem box19025_14_gram19_run32_eq : (box19025_14_gram19_run0.bind (run row19025Orientation.signs 14 0x108381a28052a83282b686a3825363a2a83263b8a6b782b686a36372)) = box19025_14_gram19_run32 := by decide +kernel

private theorem box19025_14_gram19_run : box19025_14_gram15_right.bind (run row19025Orientation.signs 46 0x108381a28052a83282b686a3825363a2a83263b8a6b782b686a3637276b172b1502132a0213063b886a3a253215363a2617272b132a0213063b8b2a672a672a3a25386a082a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031) = box19025_14_gram19_run32 :=
  run_from_eq row19025Orientation.signs 32 14 0x108381a28052a83282b686a3825363a2a83263b8a6b782b686a3637276b172b1502132a0213063b886a3a253215363a2617272b132a0213063b8b2a672a672a3a25386a082a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031 box19025_14_gram19_run0_eq (box19025_14_gram19_run32_eq)

def box19025_14_gram19 : Tree 12 := .close 46 0x108381a28052a83282b686a3825363a2a83263b8a6b782b686a3637276b172b1502132a0213063b886a3a253215363a2617272b132a0213063b8b2a672a672a3a25386a082a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031
private theorem box19025_14_gram19_checked : box19025_14_gram19.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box19025_14_gram19_run (by decide +kernel)

def box19025_14_gram15 : Tree 12 := .split 4 0x65a3a85363a7a873 1 10 (149939571957386) box19025_14_gram16 box19025_14_gram19
private theorem box19025_14_gram15_checked : box19025_14_gram15.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box19025_14_gram15_run box19025_14_gram15_left_eq box19025_14_gram15_right_eq box19025_14_gram16_checked box19025_14_gram19_checked

def box19025_14_gram9 : Tree 12 := .split 0 0x0 3 10 (-48901142693355) box19025_14_gram10 box19025_14_gram15
private theorem box19025_14_gram9_checked : box19025_14_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box19025_14_gram9_run box19025_14_gram9_left_eq box19025_14_gram9_right_eq box19025_14_gram10_checked box19025_14_gram15_checked

private def box19025_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_14_gram8_right.bind (run row19025Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19025_14_gram20_run0 : Option (Grid 12) := box19025_14_gram20_run0Rows.map Grid.ofRows
private theorem box19025_14_gram20_run0_eq : (box19025_14_gram8_right.bind (run row19025Orientation.signs 1 0xa031)) = box19025_14_gram20_run0 := by decide +kernel

private theorem box19025_14_gram20_run : box19025_14_gram8_right.bind (run row19025Orientation.signs 1 0xa031) = box19025_14_gram20_run0 :=
  box19025_14_gram20_run0_eq

def box19025_14_gram20 : Tree 12 := .close 1 0xa031
private theorem box19025_14_gram20_checked : box19025_14_gram20.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box19025_14_gram20_run (by decide +kernel)

def box19025_14_gram8 : Tree 12 := .split 1 0x63a7 1 10 (169736188552426) box19025_14_gram9 box19025_14_gram20
private theorem box19025_14_gram8_checked : box19025_14_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box19025_14_gram8_run box19025_14_gram8_left_eq box19025_14_gram8_right_eq box19025_14_gram9_checked box19025_14_gram20_checked

def box19025_14_gram6 : Tree 12 := .split 1 0xba71 3 10 (-69023923128000) box19025_14_gram7 box19025_14_gram8
private theorem box19025_14_gram6_checked : box19025_14_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_14_gram6_run box19025_14_gram6_left_eq box19025_14_gram6_right_eq box19025_14_gram7_checked box19025_14_gram8_checked

def box19025_14_gram2 : Tree 12 := .split 3 0x605250218230 1 10 (130142955362347) box19025_14_gram3 box19025_14_gram6
private theorem box19025_14_gram2_checked : box19025_14_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_14_gram2_run box19025_14_gram2_left_eq box19025_14_gram2_right_eq box19025_14_gram3_checked box19025_14_gram6_checked

def box19025_14_gram0 : Tree 12 := .split 17 0x21303210215321303210213032102153213032108153215365a287b1814021303210 3 10 (-109269483997290) box19025_14_gram1 box19025_14_gram2
private theorem box19025_14_gram0_checked : box19025_14_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_14_start = true :=
  Tree.checkToFrom_split_eq box19025_14_gram0_run box19025_14_gram0_left_eq box19025_14_gram0_right_eq box19025_14_gram1_checked box19025_14_gram2_checked

def box19025_14 : CoherenceTree 12 := .box box19025_14_gram0

theorem box19025_14_checked : box19025_14.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box19025_14_gram0)
    box19025_14_start_eq box19025_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
