module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box19025_13_start : Option (Grid 12) := box19025_13_startRows.map Grid.ofRows
private theorem box19025_13_start_eq : (some (angleStart row19025Pattern row19025Cuts (208590549928640, 208959985835573))) = box19025_13_start := by decide +kernel

private def box19025_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_start.bind (run row19025Orientation.signs 7 0x61b78153215387b1814021303210))).map Grid.toRows)
private def box19025_13_gram0_run0 : Option (Grid 12) := box19025_13_gram0_run0Rows.map Grid.ofRows
private theorem box19025_13_gram0_run0_eq : (box19025_13_start.bind (run row19025Orientation.signs 7 0x61b78153215387b1814021303210)) = box19025_13_gram0_run0 := by decide +kernel

private theorem box19025_13_gram0_run : box19025_13_start.bind (run row19025Orientation.signs 7 0x61b78153215387b1814021303210) = box19025_13_gram0_run0 :=
  box19025_13_gram0_run0_eq

private def box19025_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram0_run0 0 0 3 10 (-108908431129632) false).map Grid.toRows)
private def box19025_13_gram0_left : Option (Grid 12) := box19025_13_gram0_leftRows.map Grid.ofRows
private theorem box19025_13_gram0_left_eq : splitChild? row19025Orientation.signs box19025_13_gram0_run0 0 0 3 10 (-108908431129632) false = box19025_13_gram0_left := by decide +kernel

private def box19025_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram0_run0 0 0 3 10 (-108908431129632) true).map Grid.toRows)
private def box19025_13_gram0_right : Option (Grid 12) := box19025_13_gram0_rightRows.map Grid.ofRows
private theorem box19025_13_gram0_right_eq : splitChild? row19025Orientation.signs box19025_13_gram0_run0 0 0 3 10 (-108908431129632) true = box19025_13_gram0_right := by decide +kernel

private def box19025_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram0_left.bind (run row19025Orientation.signs 13 0x52b3b253b352b2313210b3a721a5a183a873ba53a85321303210))).map Grid.toRows)
private def box19025_13_gram1_run0 : Option (Grid 12) := box19025_13_gram1_run0Rows.map Grid.ofRows
private theorem box19025_13_gram1_run0_eq : (box19025_13_gram0_left.bind (run row19025Orientation.signs 13 0x52b3b253b352b2313210b3a721a5a183a873ba53a85321303210)) = box19025_13_gram1_run0 := by decide +kernel

private theorem box19025_13_gram1_run : box19025_13_gram0_left.bind (run row19025Orientation.signs 13 0x52b3b253b352b2313210b3a721a5a183a873ba53a85321303210) = box19025_13_gram1_run0 :=
  box19025_13_gram1_run0_eq

def box19025_13_gram1 : Tree 12 := .close 13 0x52b3b253b352b2313210b3a721a5a183a873ba53a85321303210
private theorem box19025_13_gram1_checked : box19025_13_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_13_gram1_run (by decide +kernel)

private def box19025_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram0_right.bind (run row19025Orientation.signs 20 0x60525021823021303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19025_13_gram2_run0 : Option (Grid 12) := box19025_13_gram2_run0Rows.map Grid.ofRows
private theorem box19025_13_gram2_run0_eq : (box19025_13_gram0_right.bind (run row19025Orientation.signs 20 0x60525021823021303210215321303210215321303210215321303210215321303210215321303210)) = box19025_13_gram2_run0 := by decide +kernel

private theorem box19025_13_gram2_run : box19025_13_gram0_right.bind (run row19025Orientation.signs 20 0x60525021823021303210215321303210215321303210215321303210215321303210215321303210) = box19025_13_gram2_run0 :=
  box19025_13_gram2_run0_eq

private def box19025_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram2_run0 0 0 1 10 (129841901163969) false).map Grid.toRows)
private def box19025_13_gram2_left : Option (Grid 12) := box19025_13_gram2_leftRows.map Grid.ofRows
private theorem box19025_13_gram2_left_eq : splitChild? row19025Orientation.signs box19025_13_gram2_run0 0 0 1 10 (129841901163969) false = box19025_13_gram2_left := by decide +kernel

private def box19025_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram2_run0 0 0 1 10 (129841901163969) true).map Grid.toRows)
private def box19025_13_gram2_right : Option (Grid 12) := box19025_13_gram2_rightRows.map Grid.ofRows
private theorem box19025_13_gram2_right_eq : splitChild? row19025Orientation.signs box19025_13_gram2_run0 0 0 1 10 (129841901163969) true = box19025_13_gram2_right := by decide +kernel

private def box19025_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram2_left.bind (run row19025Orientation.signs 26 0xa3b7b3a7b352a132b2a1ba21a321213063203210a3b7b352a13221303210a3b7b352b2a1ba21a1526052b2a150212130321021a5))).map Grid.toRows)
private def box19025_13_gram3_run0 : Option (Grid 12) := box19025_13_gram3_run0Rows.map Grid.ofRows
private theorem box19025_13_gram3_run0_eq : (box19025_13_gram2_left.bind (run row19025Orientation.signs 26 0xa3b7b3a7b352a132b2a1ba21a321213063203210a3b7b352a13221303210a3b7b352b2a1ba21a1526052b2a150212130321021a5)) = box19025_13_gram3_run0 := by decide +kernel

private theorem box19025_13_gram3_run : box19025_13_gram2_left.bind (run row19025Orientation.signs 26 0xa3b7b3a7b352a132b2a1ba21a321213063203210a3b7b352a13221303210a3b7b352b2a1ba21a1526052b2a150212130321021a5) = box19025_13_gram3_run0 :=
  box19025_13_gram3_run0_eq

private def box19025_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram3_run0 0 0 1 10 (104393632938379) false).map Grid.toRows)
private def box19025_13_gram3_left : Option (Grid 12) := box19025_13_gram3_leftRows.map Grid.ofRows
private theorem box19025_13_gram3_left_eq : splitChild? row19025Orientation.signs box19025_13_gram3_run0 0 0 1 10 (104393632938379) false = box19025_13_gram3_left := by decide +kernel

private def box19025_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram3_run0 0 0 1 10 (104393632938379) true).map Grid.toRows)
private def box19025_13_gram3_right : Option (Grid 12) := box19025_13_gram3_rightRows.map Grid.ofRows
private theorem box19025_13_gram3_right_eq : splitChild? row19025Orientation.signs box19025_13_gram3_run0 0 0 1 10 (104393632938379) true = box19025_13_gram3_right := by decide +kernel

private def box19025_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram3_left.bind (run row19025Orientation.signs 2 0xa251a231))).map Grid.toRows)
private def box19025_13_gram4_run0 : Option (Grid 12) := box19025_13_gram4_run0Rows.map Grid.ofRows
private theorem box19025_13_gram4_run0_eq : (box19025_13_gram3_left.bind (run row19025Orientation.signs 2 0xa251a231)) = box19025_13_gram4_run0 := by decide +kernel

private theorem box19025_13_gram4_run : box19025_13_gram3_left.bind (run row19025Orientation.signs 2 0xa251a231) = box19025_13_gram4_run0 :=
  box19025_13_gram4_run0_eq

def box19025_13_gram4 : Tree 12 := .close 2 0xa251a231
private theorem box19025_13_gram4_checked : box19025_13_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box19025_13_gram4_run (by decide +kernel)

private def box19025_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram3_right.bind (run row19025Orientation.signs 15 0xb652653263b8867363a263a063b8a6b7a3b7b3a787b3b352b2a1a051ba21))).map Grid.toRows)
private def box19025_13_gram5_run0 : Option (Grid 12) := box19025_13_gram5_run0Rows.map Grid.ofRows
private theorem box19025_13_gram5_run0_eq : (box19025_13_gram3_right.bind (run row19025Orientation.signs 15 0xb652653263b8867363a263a063b8a6b7a3b7b3a787b3b352b2a1a051ba21)) = box19025_13_gram5_run0 := by decide +kernel

private theorem box19025_13_gram5_run : box19025_13_gram3_right.bind (run row19025Orientation.signs 15 0xb652653263b8867363a263a063b8a6b7a3b7b3a787b3b352b2a1a051ba21) = box19025_13_gram5_run0 :=
  box19025_13_gram5_run0_eq

def box19025_13_gram5 : Tree 12 := .close 15 0xb652653263b8867363a263a063b8a6b7a3b7b3a787b3b352b2a1a051ba21
private theorem box19025_13_gram5_checked : box19025_13_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box19025_13_gram5_run (by decide +kernel)

def box19025_13_gram3 : Tree 12 := .split 26 0xa3b7b3a7b352a132b2a1ba21a321213063203210a3b7b352a13221303210a3b7b352b2a1ba21a1526052b2a150212130321021a5 1 10 (104393632938379) box19025_13_gram4 box19025_13_gram5
private theorem box19025_13_gram3_checked : box19025_13_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box19025_13_gram3_run box19025_13_gram3_left_eq box19025_13_gram3_right_eq box19025_13_gram4_checked box19025_13_gram5_checked

private def box19025_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram2_right.bind (run row19025Orientation.signs 1 0xba71))).map Grid.toRows)
private def box19025_13_gram6_run0 : Option (Grid 12) := box19025_13_gram6_run0Rows.map Grid.ofRows
private theorem box19025_13_gram6_run0_eq : (box19025_13_gram2_right.bind (run row19025Orientation.signs 1 0xba71)) = box19025_13_gram6_run0 := by decide +kernel

private theorem box19025_13_gram6_run : box19025_13_gram2_right.bind (run row19025Orientation.signs 1 0xba71) = box19025_13_gram6_run0 :=
  box19025_13_gram6_run0_eq

private def box19025_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram6_run0 0 0 3 10 (-68295361615980) false).map Grid.toRows)
private def box19025_13_gram6_left : Option (Grid 12) := box19025_13_gram6_leftRows.map Grid.ofRows
private theorem box19025_13_gram6_left_eq : splitChild? row19025Orientation.signs box19025_13_gram6_run0 0 0 3 10 (-68295361615980) false = box19025_13_gram6_left := by decide +kernel

private def box19025_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram6_run0 0 0 3 10 (-68295361615980) true).map Grid.toRows)
private def box19025_13_gram6_right : Option (Grid 12) := box19025_13_gram6_rightRows.map Grid.ofRows
private theorem box19025_13_gram6_right_eq : splitChild? row19025Orientation.signs box19025_13_gram6_run0 0 0 3 10 (-68295361615980) true = box19025_13_gram6_right := by decide +kernel

private def box19025_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram6_left.bind (run row19025Orientation.signs 31 0x10b3b052b3a7b1a5ba73b253ba32b310b210321021a5a183b052b0312130321081a521a5b2a3a183a873b07387b1b3a7b1a581a570a3a183a873a853a031))).map Grid.toRows)
private def box19025_13_gram7_run0 : Option (Grid 12) := box19025_13_gram7_run0Rows.map Grid.ofRows
private theorem box19025_13_gram7_run0_eq : (box19025_13_gram6_left.bind (run row19025Orientation.signs 31 0x10b3b052b3a7b1a5ba73b253ba32b310b210321021a5a183b052b0312130321081a521a5b2a3a183a873b07387b1b3a7b1a581a570a3a183a873a853a031)) = box19025_13_gram7_run0 := by decide +kernel

private theorem box19025_13_gram7_run : box19025_13_gram6_left.bind (run row19025Orientation.signs 31 0x10b3b052b3a7b1a5ba73b253ba32b310b210321021a5a183b052b0312130321081a521a5b2a3a183a873b07387b1b3a7b1a581a570a3a183a873a853a031) = box19025_13_gram7_run0 :=
  box19025_13_gram7_run0_eq

def box19025_13_gram7 : Tree 12 := .close 31 0x10b3b052b3a7b1a5ba73b253ba32b310b210321021a5a183b052b0312130321081a521a5b2a3a183a873b07387b1b3a7b1a581a570a3a183a873a853a031
private theorem box19025_13_gram7_checked : box19025_13_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box19025_13_gram7_run (by decide +kernel)

private def box19025_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram6_right.bind (run row19025Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box19025_13_gram8_run0 : Option (Grid 12) := box19025_13_gram8_run0Rows.map Grid.ofRows
private theorem box19025_13_gram8_run0_eq : (box19025_13_gram6_right.bind (run row19025Orientation.signs 1 0x63a7)) = box19025_13_gram8_run0 := by decide +kernel

private theorem box19025_13_gram8_run : box19025_13_gram6_right.bind (run row19025Orientation.signs 1 0x63a7) = box19025_13_gram8_run0 :=
  box19025_13_gram8_run0_eq

private def box19025_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram8_run0 0 0 1 10 (169400943499771) false).map Grid.toRows)
private def box19025_13_gram8_left : Option (Grid 12) := box19025_13_gram8_leftRows.map Grid.ofRows
private theorem box19025_13_gram8_left_eq : splitChild? row19025Orientation.signs box19025_13_gram8_run0 0 0 1 10 (169400943499771) false = box19025_13_gram8_left := by decide +kernel

private def box19025_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram8_run0 0 0 1 10 (169400943499771) true).map Grid.toRows)
private def box19025_13_gram8_right : Option (Grid 12) := box19025_13_gram8_rightRows.map Grid.ofRows
private theorem box19025_13_gram8_right_eq : splitChild? row19025Orientation.signs box19025_13_gram8_run0 0 0 1 10 (169400943499771) true = box19025_13_gram8_right := by decide +kernel

private theorem box19025_13_gram9_run : box19025_13_gram8_left.bind (run row19025Orientation.signs 0 0x0) = box19025_13_gram8_left :=
  run_from_zero row19025Orientation.signs 0 box19025_13_gram8_left

private def box19025_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram8_left 0 0 3 10 (-47988826859154) false).map Grid.toRows)
private def box19025_13_gram9_left : Option (Grid 12) := box19025_13_gram9_leftRows.map Grid.ofRows
private theorem box19025_13_gram9_left_eq : splitChild? row19025Orientation.signs box19025_13_gram8_left 0 0 3 10 (-47988826859154) false = box19025_13_gram9_left := by decide +kernel

private def box19025_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram8_left 0 0 3 10 (-47988826859154) true).map Grid.toRows)
private def box19025_13_gram9_right : Option (Grid 12) := box19025_13_gram9_rightRows.map Grid.ofRows
private theorem box19025_13_gram9_right_eq : splitChild? row19025Orientation.signs box19025_13_gram8_left 0 0 3 10 (-47988826859154) true = box19025_13_gram9_right := by decide +kernel

private def box19025_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram9_left.bind (run row19025Orientation.signs 5 0xa87387b3b3a765a3a853))).map Grid.toRows)
private def box19025_13_gram10_run0 : Option (Grid 12) := box19025_13_gram10_run0Rows.map Grid.ofRows
private theorem box19025_13_gram10_run0_eq : (box19025_13_gram9_left.bind (run row19025Orientation.signs 5 0xa87387b3b3a765a3a853)) = box19025_13_gram10_run0 := by decide +kernel

private theorem box19025_13_gram10_run : box19025_13_gram9_left.bind (run row19025Orientation.signs 5 0xa87387b3b3a765a3a853) = box19025_13_gram10_run0 :=
  box19025_13_gram10_run0_eq

private def box19025_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram10_run0 0 0 1 10 (149621422331870) false).map Grid.toRows)
private def box19025_13_gram10_left : Option (Grid 12) := box19025_13_gram10_leftRows.map Grid.ofRows
private theorem box19025_13_gram10_left_eq : splitChild? row19025Orientation.signs box19025_13_gram10_run0 0 0 1 10 (149621422331870) false = box19025_13_gram10_left := by decide +kernel

private def box19025_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram10_run0 0 0 1 10 (149621422331870) true).map Grid.toRows)
private def box19025_13_gram10_right : Option (Grid 12) := box19025_13_gram10_rightRows.map Grid.ofRows
private theorem box19025_13_gram10_right_eq : splitChild? row19025Orientation.signs box19025_13_gram10_run0 0 0 1 10 (149621422331870) true = box19025_13_gram10_right := by decide +kernel

private def box19025_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram10_left.bind (run row19025Orientation.signs 32 0x70537582538287328532321082b6217672a3867372636372617276b172b163b886b5b1a5b265726382536152653263b8b35286a03210a6b7b3a787b3b2a372a3b3526052a051ba21502121303210b3a7ba2121303210b2a382a32130321021a5))).map Grid.toRows)
private def box19025_13_gram11_run0 : Option (Grid 12) := box19025_13_gram11_run0Rows.map Grid.ofRows
private theorem box19025_13_gram11_run0_eq : (box19025_13_gram10_left.bind (run row19025Orientation.signs 32 0x70537582538287328532321082b6217672a3867372636372617276b172b163b886b5b1a5b265726382536152653263b8b35286a03210a6b7b3a787b3b2a372a3b3526052a051ba21502121303210b3a7ba2121303210b2a382a32130321021a5)) = box19025_13_gram11_run0 := by decide +kernel

private def box19025_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram11_run0.bind (run row19025Orientation.signs 16 0x70537582538287328532321082b6217672a3867372636372617276b172b163b8))).map Grid.toRows)
private def box19025_13_gram11_run32 : Option (Grid 12) := box19025_13_gram11_run32Rows.map Grid.ofRows
private theorem box19025_13_gram11_run32_eq : (box19025_13_gram11_run0.bind (run row19025Orientation.signs 16 0x70537582538287328532321082b6217672a3867372636372617276b172b163b8)) = box19025_13_gram11_run32 := by decide +kernel

private theorem box19025_13_gram11_run : box19025_13_gram10_left.bind (run row19025Orientation.signs 48 0x70537582538287328532321082b6217672a3867372636372617276b172b163b886b5b1a5b265726382536152653263b8b35286a03210a6b7b3a787b3b2a372a3b3526052a051ba21502121303210b3a7ba2121303210b2a382a32130321021a5) = box19025_13_gram11_run32 :=
  run_from_eq row19025Orientation.signs 32 16 0x70537582538287328532321082b6217672a3867372636372617276b172b163b886b5b1a5b265726382536152653263b8b35286a03210a6b7b3a787b3b2a372a3b3526052a051ba21502121303210b3a7ba2121303210b2a382a32130321021a5 box19025_13_gram11_run0_eq (box19025_13_gram11_run32_eq)

def box19025_13_gram11 : Tree 12 := .close 48 0x70537582538287328532321082b6217672a3867372636372617276b172b163b886b5b1a5b265726382536152653263b8b35286a03210a6b7b3a787b3b2a372a3b3526052a051ba21502121303210b3a7ba2121303210b2a382a32130321021a5
private theorem box19025_13_gram11_checked : box19025_13_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box19025_13_gram11_run (by decide +kernel)

private def box19025_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram10_right.bind (run row19025Orientation.signs 24 0xb0626052b07171b0652060b8b0626071b03186a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031))).map Grid.toRows)
private def box19025_13_gram12_run0 : Option (Grid 12) := box19025_13_gram12_run0Rows.map Grid.ofRows
private theorem box19025_13_gram12_run0_eq : (box19025_13_gram10_right.bind (run row19025Orientation.signs 24 0xb0626052b07171b0652060b8b0626071b03186a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031)) = box19025_13_gram12_run0 := by decide +kernel

private theorem box19025_13_gram12_run : box19025_13_gram10_right.bind (run row19025Orientation.signs 24 0xb0626052b07171b0652060b8b0626071b03186a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031) = box19025_13_gram12_run0 :=
  box19025_13_gram12_run0_eq

def box19025_13_gram12 : Tree 12 := .close 24 0xb0626052b07171b0652060b8b0626071b03186a0a6b761b7b3a761a7b0a7b1a5b2a371a370a3605250a1ba71a051a031
private theorem box19025_13_gram12_checked : box19025_13_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box19025_13_gram12_run (by decide +kernel)

def box19025_13_gram10 : Tree 12 := .split 5 0xa87387b3b3a765a3a853 1 10 (149621422331870) box19025_13_gram11 box19025_13_gram12
private theorem box19025_13_gram10_checked : box19025_13_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box19025_13_gram10_run box19025_13_gram10_left_eq box19025_13_gram10_right_eq box19025_13_gram11_checked box19025_13_gram12_checked

private def box19025_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram9_right.bind (run row19025Orientation.signs 3 0xa853a873a253))).map Grid.toRows)
private def box19025_13_gram13_run0 : Option (Grid 12) := box19025_13_gram13_run0Rows.map Grid.ofRows
private theorem box19025_13_gram13_run0_eq : (box19025_13_gram9_right.bind (run row19025Orientation.signs 3 0xa853a873a253)) = box19025_13_gram13_run0 := by decide +kernel

private theorem box19025_13_gram13_run : box19025_13_gram9_right.bind (run row19025Orientation.signs 3 0xa853a873a253) = box19025_13_gram13_run0 :=
  box19025_13_gram13_run0_eq

private def box19025_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram13_run0 0 0 1 10 (149621422331870) false).map Grid.toRows)
private def box19025_13_gram13_left : Option (Grid 12) := box19025_13_gram13_leftRows.map Grid.ofRows
private theorem box19025_13_gram13_left_eq : splitChild? row19025Orientation.signs box19025_13_gram13_run0 0 0 1 10 (149621422331870) false = box19025_13_gram13_left := by decide +kernel

private def box19025_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram13_run0 0 0 1 10 (149621422331870) true).map Grid.toRows)
private def box19025_13_gram13_right : Option (Grid 12) := box19025_13_gram13_rightRows.map Grid.ofRows
private theorem box19025_13_gram13_right_eq : splitChild? row19025Orientation.signs box19025_13_gram13_run0 0 0 1 10 (149621422331870) true = box19025_13_gram13_right := by decide +kernel

private def box19025_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram13_left.bind (run row19025Orientation.signs 32 0x82b681a586a3218381a263728052a83276b163b8a6b782b672a681a586a363726172b352a83276b172b1b2a12130321063b8a6b7b3a782b672a6b1a521a5a25382536172b35276b186a0a6b772a66172603276b172b1a6b772a66372617276b1ba2121303210a6b772a6617276b172b121303210a6b772a6b1a521a5a253617276b172b1b2a1a051ba212130321072a6b1a521a5a2536172213061203210a6b772a621a5a253605272b1b2a1ba21502121303210a6b7b1a521a565a382a3a253ba2121303210b1a521a572a3a2532130321021a5))).map Grid.toRows)
private def box19025_13_gram14_run0 : Option (Grid 12) := box19025_13_gram14_run0Rows.map Grid.ofRows
private theorem box19025_13_gram14_run0_eq : (box19025_13_gram13_left.bind (run row19025Orientation.signs 32 0x82b681a586a3218381a263728052a83276b163b8a6b782b672a681a586a363726172b352a83276b172b1b2a12130321063b8a6b7b3a782b672a6b1a521a5a25382536172b35276b186a0a6b772a66172603276b172b1a6b772a66372617276b1ba2121303210a6b772a6617276b172b121303210a6b772a6b1a521a5a253617276b172b1b2a1a051ba212130321072a6b1a521a5a2536172213061203210a6b772a621a5a253605272b1b2a1ba21502121303210a6b7b1a521a565a382a3a253ba2121303210b1a521a572a3a2532130321021a5)) = box19025_13_gram14_run0 := by decide +kernel

private def box19025_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram14_run0.bind (run row19025Orientation.signs 32 0x82b681a586a3218381a263728052a83276b163b8a6b782b672a681a586a363726172b352a83276b172b1b2a12130321063b8a6b7b3a782b672a6b1a521a5a25382536172b35276b186a0a6b772a66172603276b172b1a6b772a66372617276b1ba2121303210a6b772a6617276b172b121303210a6b772a6b1a521a5a253617276b172b1b2a1a051ba212130321072a6b1a521a5))).map Grid.toRows)
private def box19025_13_gram14_run32 : Option (Grid 12) := box19025_13_gram14_run32Rows.map Grid.ofRows
private theorem box19025_13_gram14_run32_eq : (box19025_13_gram14_run0.bind (run row19025Orientation.signs 32 0x82b681a586a3218381a263728052a83276b163b8a6b782b672a681a586a363726172b352a83276b172b1b2a12130321063b8a6b7b3a782b672a6b1a521a5a25382536172b35276b186a0a6b772a66172603276b172b1a6b772a66372617276b1ba2121303210a6b772a6617276b172b121303210a6b772a6b1a521a5a253617276b172b1b2a1a051ba212130321072a6b1a521a5)) = box19025_13_gram14_run32 := by decide +kernel

private def box19025_13_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram14_run32.bind (run row19025Orientation.signs 32 0x82b681a586a3218381a263728052a83276b163b8a6b782b672a681a586a363726172b352a83276b172b1b2a12130321063b8a6b7b3a782b672a6b1a521a5a25382536172b35276b186a0a6b772a66172603276b1))).map Grid.toRows)
private def box19025_13_gram14_run64 : Option (Grid 12) := box19025_13_gram14_run64Rows.map Grid.ofRows
private theorem box19025_13_gram14_run64_eq : (box19025_13_gram14_run32.bind (run row19025Orientation.signs 32 0x82b681a586a3218381a263728052a83276b163b8a6b782b672a681a586a363726172b352a83276b172b1b2a12130321063b8a6b7b3a782b672a6b1a521a5a25382536172b35276b186a0a6b772a66172603276b1)) = box19025_13_gram14_run64 := by decide +kernel

private def box19025_13_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram14_run64.bind (run row19025Orientation.signs 10 0x82b681a586a3218381a263728052a83276b163b8))).map Grid.toRows)
private def box19025_13_gram14_run96 : Option (Grid 12) := box19025_13_gram14_run96Rows.map Grid.ofRows
private theorem box19025_13_gram14_run96_eq : (box19025_13_gram14_run64.bind (run row19025Orientation.signs 10 0x82b681a586a3218381a263728052a83276b163b8)) = box19025_13_gram14_run96 := by decide +kernel

private theorem box19025_13_gram14_run : box19025_13_gram13_left.bind (run row19025Orientation.signs 106 0x82b681a586a3218381a263728052a83276b163b8a6b782b672a681a586a363726172b352a83276b172b1b2a12130321063b8a6b7b3a782b672a6b1a521a5a25382536172b35276b186a0a6b772a66172603276b172b1a6b772a66372617276b1ba2121303210a6b772a6617276b172b121303210a6b772a6b1a521a5a253617276b172b1b2a1a051ba212130321072a6b1a521a5a2536172213061203210a6b772a621a5a253605272b1b2a1ba21502121303210a6b7b1a521a565a382a3a253ba2121303210b1a521a572a3a2532130321021a5) = box19025_13_gram14_run96 :=
  run_from_eq row19025Orientation.signs 32 74 0x82b681a586a3218381a263728052a83276b163b8a6b782b672a681a586a363726172b352a83276b172b1b2a12130321063b8a6b7b3a782b672a6b1a521a5a25382536172b35276b186a0a6b772a66172603276b172b1a6b772a66372617276b1ba2121303210a6b772a6617276b172b121303210a6b772a6b1a521a5a253617276b172b1b2a1a051ba212130321072a6b1a521a5a2536172213061203210a6b772a621a5a253605272b1b2a1ba21502121303210a6b7b1a521a565a382a3a253ba2121303210b1a521a572a3a2532130321021a5 box19025_13_gram14_run0_eq (run_from_eq row19025Orientation.signs 32 42 0x82b681a586a3218381a263728052a83276b163b8a6b782b672a681a586a363726172b352a83276b172b1b2a12130321063b8a6b7b3a782b672a6b1a521a5a25382536172b35276b186a0a6b772a66172603276b172b1a6b772a66372617276b1ba2121303210a6b772a6617276b172b121303210a6b772a6b1a521a5a253617276b172b1b2a1a051ba212130321072a6b1a521a5 box19025_13_gram14_run32_eq (run_from_eq row19025Orientation.signs 32 10 0x82b681a586a3218381a263728052a83276b163b8a6b782b672a681a586a363726172b352a83276b172b1b2a12130321063b8a6b7b3a782b672a6b1a521a5a25382536172b35276b186a0a6b772a66172603276b1 box19025_13_gram14_run64_eq (box19025_13_gram14_run96_eq)))

private def box19025_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram14_run96 0 0 3 10 (-37835559480741) false).map Grid.toRows)
private def box19025_13_gram14_left : Option (Grid 12) := box19025_13_gram14_leftRows.map Grid.ofRows
private theorem box19025_13_gram14_left_eq : splitChild? row19025Orientation.signs box19025_13_gram14_run96 0 0 3 10 (-37835559480741) false = box19025_13_gram14_left := by decide +kernel

private def box19025_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_13_gram14_run96 0 0 3 10 (-37835559480741) true).map Grid.toRows)
private def box19025_13_gram14_right : Option (Grid 12) := box19025_13_gram14_rightRows.map Grid.ofRows
private theorem box19025_13_gram14_right_eq : splitChild? row19025Orientation.signs box19025_13_gram14_run96 0 0 3 10 (-37835559480741) true = box19025_13_gram14_right := by decide +kernel

private def box19025_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram14_left.bind (run row19025Orientation.signs 3 0x813221303210))).map Grid.toRows)
private def box19025_13_gram15_run0 : Option (Grid 12) := box19025_13_gram15_run0Rows.map Grid.ofRows
private theorem box19025_13_gram15_run0_eq : (box19025_13_gram14_left.bind (run row19025Orientation.signs 3 0x813221303210)) = box19025_13_gram15_run0 := by decide +kernel

private theorem box19025_13_gram15_run : box19025_13_gram14_left.bind (run row19025Orientation.signs 3 0x813221303210) = box19025_13_gram15_run0 :=
  box19025_13_gram15_run0_eq

def box19025_13_gram15 : Tree 12 := .close 3 0x813221303210
private theorem box19025_13_gram15_checked : box19025_13_gram15.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box19025_13_gram15_run (by decide +kernel)

private def box19025_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram14_right.bind (run row19025Orientation.signs 5 0xa831a821813021303210))).map Grid.toRows)
private def box19025_13_gram16_run0 : Option (Grid 12) := box19025_13_gram16_run0Rows.map Grid.ofRows
private theorem box19025_13_gram16_run0_eq : (box19025_13_gram14_right.bind (run row19025Orientation.signs 5 0xa831a821813021303210)) = box19025_13_gram16_run0 := by decide +kernel

private theorem box19025_13_gram16_run : box19025_13_gram14_right.bind (run row19025Orientation.signs 5 0xa831a821813021303210) = box19025_13_gram16_run0 :=
  box19025_13_gram16_run0_eq

def box19025_13_gram16 : Tree 12 := .close 5 0xa831a821813021303210
private theorem box19025_13_gram16_checked : box19025_13_gram16.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box19025_13_gram16_run (by decide +kernel)

def box19025_13_gram14 : Tree 12 := .split 106 0x82b681a586a3218381a263728052a83276b163b8a6b782b672a681a586a363726172b352a83276b172b1b2a12130321063b8a6b7b3a782b672a6b1a521a5a25382536172b35276b186a0a6b772a66172603276b172b1a6b772a66372617276b1ba2121303210a6b772a6617276b172b121303210a6b772a6b1a521a5a253617276b172b1b2a1a051ba212130321072a6b1a521a5a2536172213061203210a6b772a621a5a253605272b1b2a1ba21502121303210a6b7b1a521a565a382a3a253ba2121303210b1a521a572a3a2532130321021a5 3 10 (-37835559480741) box19025_13_gram15 box19025_13_gram16
private theorem box19025_13_gram14_checked : box19025_13_gram14.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box19025_13_gram14_run box19025_13_gram14_left_eq box19025_13_gram14_right_eq box19025_13_gram15_checked box19025_13_gram16_checked

private def box19025_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram13_right.bind (run row19025Orientation.signs 32 0x108381a28052a832502132a082b686a36372a83276b1b25163b8a6b782b686a37263a25382536372617276b172b1213063b886a36372617272b1b25132a0213063b872a682a372a3a253215386a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031))).map Grid.toRows)
private def box19025_13_gram17_run0 : Option (Grid 12) := box19025_13_gram17_run0Rows.map Grid.ofRows
private theorem box19025_13_gram17_run0_eq : (box19025_13_gram13_right.bind (run row19025Orientation.signs 32 0x108381a28052a832502132a082b686a36372a83276b1b25163b8a6b782b686a37263a25382536372617276b172b1213063b886a36372617272b1b25132a0213063b872a682a372a3a253215386a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031)) = box19025_13_gram17_run0 := by decide +kernel

private def box19025_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram17_run0.bind (run row19025Orientation.signs 18 0x108381a28052a832502132a082b686a36372a83276b1b25163b8a6b782b686a37263a253))).map Grid.toRows)
private def box19025_13_gram17_run32 : Option (Grid 12) := box19025_13_gram17_run32Rows.map Grid.ofRows
private theorem box19025_13_gram17_run32_eq : (box19025_13_gram17_run0.bind (run row19025Orientation.signs 18 0x108381a28052a832502132a082b686a36372a83276b1b25163b8a6b782b686a37263a253)) = box19025_13_gram17_run32 := by decide +kernel

private theorem box19025_13_gram17_run : box19025_13_gram13_right.bind (run row19025Orientation.signs 50 0x108381a28052a832502132a082b686a36372a83276b1b25163b8a6b782b686a37263a25382536372617276b172b1213063b886a36372617272b1b25132a0213063b872a682a372a3a253215386a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031) = box19025_13_gram17_run32 :=
  run_from_eq row19025Orientation.signs 32 18 0x108381a28052a832502132a082b686a36372a83276b1b25163b8a6b782b686a37263a25382536372617276b172b1213063b886a36372617272b1b25132a0213063b872a682a372a3a253215386a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031 box19025_13_gram17_run0_eq (box19025_13_gram17_run32_eq)

def box19025_13_gram17 : Tree 12 := .close 50 0x108381a28052a832502132a082b686a36372a83276b1b25163b8a6b782b686a37263a25382536372617276b172b1213063b886a36372617272b1b25132a0213063b872a682a372a3a253215386a032a0a6b7b3a761a7b3a5b1a581a571a3ba71a051a031
private theorem box19025_13_gram17_checked : box19025_13_gram17.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box19025_13_gram17_run (by decide +kernel)

def box19025_13_gram13 : Tree 12 := .split 3 0xa853a873a253 1 10 (149621422331870) box19025_13_gram14 box19025_13_gram17
private theorem box19025_13_gram13_checked : box19025_13_gram13.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box19025_13_gram13_run box19025_13_gram13_left_eq box19025_13_gram13_right_eq box19025_13_gram14_checked box19025_13_gram17_checked

def box19025_13_gram9 : Tree 12 := .split 0 0x0 3 10 (-47988826859154) box19025_13_gram10 box19025_13_gram13
private theorem box19025_13_gram9_checked : box19025_13_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box19025_13_gram9_run box19025_13_gram9_left_eq box19025_13_gram9_right_eq box19025_13_gram10_checked box19025_13_gram13_checked

private def box19025_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_13_gram8_right.bind (run row19025Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19025_13_gram18_run0 : Option (Grid 12) := box19025_13_gram18_run0Rows.map Grid.ofRows
private theorem box19025_13_gram18_run0_eq : (box19025_13_gram8_right.bind (run row19025Orientation.signs 1 0xa031)) = box19025_13_gram18_run0 := by decide +kernel

private theorem box19025_13_gram18_run : box19025_13_gram8_right.bind (run row19025Orientation.signs 1 0xa031) = box19025_13_gram18_run0 :=
  box19025_13_gram18_run0_eq

def box19025_13_gram18 : Tree 12 := .close 1 0xa031
private theorem box19025_13_gram18_checked : box19025_13_gram18.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box19025_13_gram18_run (by decide +kernel)

def box19025_13_gram8 : Tree 12 := .split 1 0x63a7 1 10 (169400943499771) box19025_13_gram9 box19025_13_gram18
private theorem box19025_13_gram8_checked : box19025_13_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box19025_13_gram8_run box19025_13_gram8_left_eq box19025_13_gram8_right_eq box19025_13_gram9_checked box19025_13_gram18_checked

def box19025_13_gram6 : Tree 12 := .split 1 0xba71 3 10 (-68295361615980) box19025_13_gram7 box19025_13_gram8
private theorem box19025_13_gram6_checked : box19025_13_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_13_gram6_run box19025_13_gram6_left_eq box19025_13_gram6_right_eq box19025_13_gram7_checked box19025_13_gram8_checked

def box19025_13_gram2 : Tree 12 := .split 20 0x60525021823021303210215321303210215321303210215321303210215321303210215321303210 1 10 (129841901163969) box19025_13_gram3 box19025_13_gram6
private theorem box19025_13_gram2_checked : box19025_13_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_13_gram2_run box19025_13_gram2_left_eq box19025_13_gram2_right_eq box19025_13_gram3_checked box19025_13_gram6_checked

def box19025_13_gram0 : Tree 12 := .split 7 0x61b78153215387b1814021303210 3 10 (-108908431129632) box19025_13_gram1 box19025_13_gram2
private theorem box19025_13_gram0_checked : box19025_13_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_13_start = true :=
  Tree.checkToFrom_split_eq box19025_13_gram0_run box19025_13_gram0_left_eq box19025_13_gram0_right_eq box19025_13_gram1_checked box19025_13_gram2_checked

def box19025_13 : CoherenceTree 12 := .box box19025_13_gram0

theorem box19025_13_checked : box19025_13.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box19025_13_gram0)
    box19025_13_start_eq box19025_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
