module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box19025_4_start : Option (Grid 12) := box19025_4_startRows.map Grid.ofRows
private theorem box19025_4_start_eq : (some (angleStart row19025Pattern row19025Cuts (205265626766245, 205635062673177))) = box19025_4_start := by decide +kernel

private def box19025_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_start.bind (run row19025Orientation.signs 13 0x21532130321021532130321021532130321021303210a8532153))).map Grid.toRows)
private def box19025_4_gram0_run0 : Option (Grid 12) := box19025_4_gram0_run0Rows.map Grid.ofRows
private theorem box19025_4_gram0_run0_eq : (box19025_4_start.bind (run row19025Orientation.signs 13 0x21532130321021532130321021532130321021303210a8532153)) = box19025_4_gram0_run0 := by decide +kernel

private theorem box19025_4_gram0_run : box19025_4_start.bind (run row19025Orientation.signs 13 0x21532130321021532130321021532130321021303210a8532153) = box19025_4_gram0_run0 :=
  box19025_4_gram0_run0_eq

private def box19025_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram0_run0 0 0 3 10 (-105646451096380) false).map Grid.toRows)
private def box19025_4_gram0_left : Option (Grid 12) := box19025_4_gram0_leftRows.map Grid.ofRows
private theorem box19025_4_gram0_left_eq : splitChild? row19025Orientation.signs box19025_4_gram0_run0 0 0 3 10 (-105646451096380) false = box19025_4_gram0_left := by decide +kernel

private def box19025_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram0_run0 0 0 3 10 (-105646451096380) true).map Grid.toRows)
private def box19025_4_gram0_right : Option (Grid 12) := box19025_4_gram0_rightRows.map Grid.ofRows
private theorem box19025_4_gram0_right_eq : splitChild? row19025Orientation.signs box19025_4_gram0_run0 0 0 3 10 (-105646451096380) true = box19025_4_gram0_right := by decide +kernel

private def box19025_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram0_left.bind (run row19025Orientation.signs 12 0xb253b352b2313210b3a721a5ba53a352a132b32121303210))).map Grid.toRows)
private def box19025_4_gram1_run0 : Option (Grid 12) := box19025_4_gram1_run0Rows.map Grid.ofRows
private theorem box19025_4_gram1_run0_eq : (box19025_4_gram0_left.bind (run row19025Orientation.signs 12 0xb253b352b2313210b3a721a5ba53a352a132b32121303210)) = box19025_4_gram1_run0 := by decide +kernel

private theorem box19025_4_gram1_run : box19025_4_gram0_left.bind (run row19025Orientation.signs 12 0xb253b352b2313210b3a721a5ba53a352a132b32121303210) = box19025_4_gram1_run0 :=
  box19025_4_gram1_run0_eq

def box19025_4_gram1 : Tree 12 := .close 12 0xb253b352b2313210b3a721a5ba53a352a132b32121303210
private theorem box19025_4_gram1_checked : box19025_4_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_4_gram1_run (by decide +kernel)

private def box19025_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram0_right.bind (run row19025Orientation.signs 13 0x321021535021823021303210215321303210a873215321303210))).map Grid.toRows)
private def box19025_4_gram2_run0 : Option (Grid 12) := box19025_4_gram2_run0Rows.map Grid.ofRows
private theorem box19025_4_gram2_run0_eq : (box19025_4_gram0_right.bind (run row19025Orientation.signs 13 0x321021535021823021303210215321303210a873215321303210)) = box19025_4_gram2_run0 := by decide +kernel

private theorem box19025_4_gram2_run : box19025_4_gram0_right.bind (run row19025Orientation.signs 13 0x321021535021823021303210215321303210a873215321303210) = box19025_4_gram2_run0 :=
  box19025_4_gram2_run0_eq

private def box19025_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram2_run0 0 0 1 10 (127106557723942) false).map Grid.toRows)
private def box19025_4_gram2_left : Option (Grid 12) := box19025_4_gram2_leftRows.map Grid.ofRows
private theorem box19025_4_gram2_left_eq : splitChild? row19025Orientation.signs box19025_4_gram2_run0 0 0 1 10 (127106557723942) false = box19025_4_gram2_left := by decide +kernel

private def box19025_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram2_run0 0 0 1 10 (127106557723942) true).map Grid.toRows)
private def box19025_4_gram2_right : Option (Grid 12) := box19025_4_gram2_rightRows.map Grid.ofRows
private theorem box19025_4_gram2_right_eq : splitChild? row19025Orientation.signs box19025_4_gram2_run0 0 0 1 10 (127106557723942) true = box19025_4_gram2_right := by decide +kernel

private def box19025_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram2_left.bind (run row19025Orientation.signs 19 0xa23121303210a3b7ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a321))).map Grid.toRows)
private def box19025_4_gram3_run0 : Option (Grid 12) := box19025_4_gram3_run0Rows.map Grid.ofRows
private theorem box19025_4_gram3_run0_eq : (box19025_4_gram2_left.bind (run row19025Orientation.signs 19 0xa23121303210a3b7ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a321)) = box19025_4_gram3_run0 := by decide +kernel

private theorem box19025_4_gram3_run : box19025_4_gram2_left.bind (run row19025Orientation.signs 19 0xa23121303210a3b7ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a321) = box19025_4_gram3_run0 :=
  box19025_4_gram3_run0_eq

def box19025_4_gram3 : Tree 12 := .close 19 0xa23121303210a3b7ba73b352b2a1ba21a32121303210a3b7a1b7b3a721a5b352b2a1ba21a321
private theorem box19025_4_gram3_checked : box19025_4_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box19025_4_gram3_run (by decide +kernel)

private def box19025_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram2_right.bind (run row19025Orientation.signs 6 0xb352b285825382a0ba71a051))).map Grid.toRows)
private def box19025_4_gram4_run0 : Option (Grid 12) := box19025_4_gram4_run0Rows.map Grid.ofRows
private theorem box19025_4_gram4_run0_eq : (box19025_4_gram2_right.bind (run row19025Orientation.signs 6 0xb352b285825382a0ba71a051)) = box19025_4_gram4_run0 := by decide +kernel

private theorem box19025_4_gram4_run : box19025_4_gram2_right.bind (run row19025Orientation.signs 6 0xb352b285825382a0ba71a051) = box19025_4_gram4_run0 :=
  box19025_4_gram4_run0_eq

private def box19025_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram4_run0 0 0 3 10 (-61775695512145) false).map Grid.toRows)
private def box19025_4_gram4_left : Option (Grid 12) := box19025_4_gram4_leftRows.map Grid.ofRows
private theorem box19025_4_gram4_left_eq : splitChild? row19025Orientation.signs box19025_4_gram4_run0 0 0 3 10 (-61775695512145) false = box19025_4_gram4_left := by decide +kernel

private def box19025_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram4_run0 0 0 3 10 (-61775695512145) true).map Grid.toRows)
private def box19025_4_gram4_right : Option (Grid 12) := box19025_4_gram4_rightRows.map Grid.ofRows
private theorem box19025_4_gram4_right_eq : splitChild? row19025Orientation.signs box19025_4_gram4_run0 0 0 3 10 (-61775695512145) true = box19025_4_gram4_right := by decide +kernel

private def box19025_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram4_left.bind (run row19025Orientation.signs 10 0x5032325150315321213032b5b2a3b3a7ba32b3a7))).map Grid.toRows)
private def box19025_4_gram5_run0 : Option (Grid 12) := box19025_4_gram5_run0Rows.map Grid.ofRows
private theorem box19025_4_gram5_run0_eq : (box19025_4_gram4_left.bind (run row19025Orientation.signs 10 0x5032325150315321213032b5b2a3b3a7ba32b3a7)) = box19025_4_gram5_run0 := by decide +kernel

private theorem box19025_4_gram5_run : box19025_4_gram4_left.bind (run row19025Orientation.signs 10 0x5032325150315321213032b5b2a3b3a7ba32b3a7) = box19025_4_gram5_run0 :=
  box19025_4_gram5_run0_eq

def box19025_4_gram5 : Tree 12 := .close 10 0x5032325150315321213032b5b2a3b3a7ba32b3a7
private theorem box19025_4_gram5_checked : box19025_4_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box19025_4_gram5_run (by decide +kernel)

private theorem box19025_4_gram6_run : box19025_4_gram4_right.bind (run row19025Orientation.signs 0 0x0) = box19025_4_gram4_right :=
  run_from_zero row19025Orientation.signs 0 box19025_4_gram4_right

private def box19025_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram4_right 0 0 1 10 (166370810198559) false).map Grid.toRows)
private def box19025_4_gram6_left : Option (Grid 12) := box19025_4_gram6_leftRows.map Grid.ofRows
private theorem box19025_4_gram6_left_eq : splitChild? row19025Orientation.signs box19025_4_gram4_right 0 0 1 10 (166370810198559) false = box19025_4_gram6_left := by decide +kernel

private def box19025_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram4_right 0 0 1 10 (166370810198559) true).map Grid.toRows)
private def box19025_4_gram6_right : Option (Grid 12) := box19025_4_gram6_rightRows.map Grid.ofRows
private theorem box19025_4_gram6_right_eq : splitChild? row19025Orientation.signs box19025_4_gram4_right 0 0 1 10 (166370810198559) true = box19025_4_gram6_right := by decide +kernel

private def box19025_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram6_left.bind (run row19025Orientation.signs 5 0x4251b1a554a1a051ba21))).map Grid.toRows)
private def box19025_4_gram7_run0 : Option (Grid 12) := box19025_4_gram7_run0Rows.map Grid.ofRows
private theorem box19025_4_gram7_run0_eq : (box19025_4_gram6_left.bind (run row19025Orientation.signs 5 0x4251b1a554a1a051ba21)) = box19025_4_gram7_run0 := by decide +kernel

private theorem box19025_4_gram7_run : box19025_4_gram6_left.bind (run row19025Orientation.signs 5 0x4251b1a554a1a051ba21) = box19025_4_gram7_run0 :=
  box19025_4_gram7_run0_eq

private def box19025_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram7_run0 0 0 3 10 (-39840317720028) false).map Grid.toRows)
private def box19025_4_gram7_left : Option (Grid 12) := box19025_4_gram7_leftRows.map Grid.ofRows
private theorem box19025_4_gram7_left_eq : splitChild? row19025Orientation.signs box19025_4_gram7_run0 0 0 3 10 (-39840317720028) false = box19025_4_gram7_left := by decide +kernel

private def box19025_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram7_run0 0 0 3 10 (-39840317720028) true).map Grid.toRows)
private def box19025_4_gram7_right : Option (Grid 12) := box19025_4_gram7_rightRows.map Grid.ofRows
private theorem box19025_4_gram7_right_eq : splitChild? row19025Orientation.signs box19025_4_gram7_run0 0 0 3 10 (-39840317720028) true = box19025_4_gram7_right := by decide +kernel

private def box19025_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram7_left.bind (run row19025Orientation.signs 29 0x805282b68673637272b17230b2a3ba7370b1b310b052b03172a063b887b3b2a3b0a3ba73b073b352b2a3ba73b352b2a3ba73b352b2a3b3a770a3))).map Grid.toRows)
private def box19025_4_gram8_run0 : Option (Grid 12) := box19025_4_gram8_run0Rows.map Grid.ofRows
private theorem box19025_4_gram8_run0_eq : (box19025_4_gram7_left.bind (run row19025Orientation.signs 29 0x805282b68673637272b17230b2a3ba7370b1b310b052b03172a063b887b3b2a3b0a3ba73b073b352b2a3ba73b352b2a3ba73b352b2a3b3a770a3)) = box19025_4_gram8_run0 := by decide +kernel

private theorem box19025_4_gram8_run : box19025_4_gram7_left.bind (run row19025Orientation.signs 29 0x805282b68673637272b17230b2a3ba7370b1b310b052b03172a063b887b3b2a3b0a3ba73b073b352b2a3ba73b352b2a3ba73b352b2a3b3a770a3) = box19025_4_gram8_run0 :=
  box19025_4_gram8_run0_eq

def box19025_4_gram8 : Tree 12 := .close 29 0x805282b68673637272b17230b2a3ba7370b1b310b052b03172a063b887b3b2a3b0a3ba73b073b352b2a3ba73b352b2a3ba73b352b2a3b3a770a3
private theorem box19025_4_gram8_checked : box19025_4_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box19025_4_gram8_run (by decide +kernel)

private def box19025_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram7_right.bind (run row19025Orientation.signs 4 0x72a3a853a480a873))).map Grid.toRows)
private def box19025_4_gram9_run0 : Option (Grid 12) := box19025_4_gram9_run0Rows.map Grid.ofRows
private theorem box19025_4_gram9_run0_eq : (box19025_4_gram7_right.bind (run row19025Orientation.signs 4 0x72a3a853a480a873)) = box19025_4_gram9_run0 := by decide +kernel

private theorem box19025_4_gram9_run : box19025_4_gram7_right.bind (run row19025Orientation.signs 4 0x72a3a853a480a873) = box19025_4_gram9_run0 :=
  box19025_4_gram9_run0_eq

private def box19025_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram9_run0 0 0 1 10 (146738683961250) false).map Grid.toRows)
private def box19025_4_gram9_left : Option (Grid 12) := box19025_4_gram9_leftRows.map Grid.ofRows
private theorem box19025_4_gram9_left_eq : splitChild? row19025Orientation.signs box19025_4_gram9_run0 0 0 1 10 (146738683961250) false = box19025_4_gram9_left := by decide +kernel

private def box19025_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram9_run0 0 0 1 10 (146738683961250) true).map Grid.toRows)
private def box19025_4_gram9_right : Option (Grid 12) := box19025_4_gram9_rightRows.map Grid.ofRows
private theorem box19025_4_gram9_right_eq : splitChild? row19025Orientation.signs box19025_4_gram9_run0 0 0 1 10 (146738683961250) true = box19025_4_gram9_right := by decide +kernel

private def box19025_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram9_left.bind (run row19025Orientation.signs 14 0xa432a23143212130321042a992a621a3a67272b1b2a1a231a480a840))).map Grid.toRows)
private def box19025_4_gram10_run0 : Option (Grid 12) := box19025_4_gram10_run0Rows.map Grid.ofRows
private theorem box19025_4_gram10_run0_eq : (box19025_4_gram9_left.bind (run row19025Orientation.signs 14 0xa432a23143212130321042a992a621a3a67272b1b2a1a231a480a840)) = box19025_4_gram10_run0 := by decide +kernel

private theorem box19025_4_gram10_run : box19025_4_gram9_left.bind (run row19025Orientation.signs 14 0xa432a23143212130321042a992a621a3a67272b1b2a1a231a480a840) = box19025_4_gram10_run0 :=
  box19025_4_gram10_run0_eq

def box19025_4_gram10 : Tree 12 := .close 14 0xa432a23143212130321042a992a621a3a67272b1b2a1a231a480a840
private theorem box19025_4_gram10_checked : box19025_4_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box19025_4_gram10_run (by decide +kernel)

private def box19025_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram9_right.bind (run row19025Orientation.signs 23 0x423142a992a643a2a682a42132a0213042a982b692a6b28582a3a25386a032a0a480a840a6b7a2536052ba71a051))).map Grid.toRows)
private def box19025_4_gram11_run0 : Option (Grid 12) := box19025_4_gram11_run0Rows.map Grid.ofRows
private theorem box19025_4_gram11_run0_eq : (box19025_4_gram9_right.bind (run row19025Orientation.signs 23 0x423142a992a643a2a682a42132a0213042a982b692a6b28582a3a25386a032a0a480a840a6b7a2536052ba71a051)) = box19025_4_gram11_run0 := by decide +kernel

private theorem box19025_4_gram11_run : box19025_4_gram9_right.bind (run row19025Orientation.signs 23 0x423142a992a643a2a682a42132a0213042a982b692a6b28582a3a25386a032a0a480a840a6b7a2536052ba71a051) = box19025_4_gram11_run0 :=
  box19025_4_gram11_run0_eq

def box19025_4_gram11 : Tree 12 := .close 23 0x423142a992a643a2a682a42132a0213042a982b692a6b28582a3a25386a032a0a480a840a6b7a2536052ba71a051
private theorem box19025_4_gram11_checked : box19025_4_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box19025_4_gram11_run (by decide +kernel)

def box19025_4_gram9 : Tree 12 := .split 4 0x72a3a853a480a873 1 10 (146738683961250) box19025_4_gram10 box19025_4_gram11
private theorem box19025_4_gram9_checked : box19025_4_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box19025_4_gram9_run box19025_4_gram9_left_eq box19025_4_gram9_right_eq box19025_4_gram10_checked box19025_4_gram11_checked

def box19025_4_gram7 : Tree 12 := .split 5 0x4251b1a554a1a051ba21 3 10 (-39840317720028) box19025_4_gram8 box19025_4_gram9
private theorem box19025_4_gram7_checked : box19025_4_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box19025_4_gram7_run box19025_4_gram7_left_eq box19025_4_gram7_right_eq box19025_4_gram8_checked box19025_4_gram9_checked

private def box19025_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram6_right.bind (run row19025Orientation.signs 3 0xa6b7ba71a051))).map Grid.toRows)
private def box19025_4_gram12_run0 : Option (Grid 12) := box19025_4_gram12_run0Rows.map Grid.ofRows
private theorem box19025_4_gram12_run0_eq : (box19025_4_gram6_right.bind (run row19025Orientation.signs 3 0xa6b7ba71a051)) = box19025_4_gram12_run0 := by decide +kernel

private theorem box19025_4_gram12_run : box19025_4_gram6_right.bind (run row19025Orientation.signs 3 0xa6b7ba71a051) = box19025_4_gram12_run0 :=
  box19025_4_gram12_run0_eq

private def box19025_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram12_run0 0 0 3 10 (-39840317720028) false).map Grid.toRows)
private def box19025_4_gram12_left : Option (Grid 12) := box19025_4_gram12_leftRows.map Grid.ofRows
private theorem box19025_4_gram12_left_eq : splitChild? row19025Orientation.signs box19025_4_gram12_run0 0 0 3 10 (-39840317720028) false = box19025_4_gram12_left := by decide +kernel

private def box19025_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_4_gram12_run0 0 0 3 10 (-39840317720028) true).map Grid.toRows)
private def box19025_4_gram12_right : Option (Grid 12) := box19025_4_gram12_rightRows.map Grid.ofRows
private theorem box19025_4_gram12_right_eq : splitChild? row19025Orientation.signs box19025_4_gram12_run0 0 0 3 10 (-39840317720028) true = box19025_4_gram12_right := by decide +kernel

private def box19025_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram12_left.bind (run row19025Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19025_4_gram13_run0 : Option (Grid 12) := box19025_4_gram13_run0Rows.map Grid.ofRows
private theorem box19025_4_gram13_run0_eq : (box19025_4_gram12_left.bind (run row19025Orientation.signs 1 0xa031)) = box19025_4_gram13_run0 := by decide +kernel

private theorem box19025_4_gram13_run : box19025_4_gram12_left.bind (run row19025Orientation.signs 1 0xa031) = box19025_4_gram13_run0 :=
  box19025_4_gram13_run0_eq

def box19025_4_gram13 : Tree 12 := .close 1 0xa031
private theorem box19025_4_gram13_checked : box19025_4_gram13.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box19025_4_gram13_run (by decide +kernel)

private def box19025_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_4_gram12_right.bind (run row19025Orientation.signs 10 0x312032a882b686a0a85360a2a840a873a253a031))).map Grid.toRows)
private def box19025_4_gram14_run0 : Option (Grid 12) := box19025_4_gram14_run0Rows.map Grid.ofRows
private theorem box19025_4_gram14_run0_eq : (box19025_4_gram12_right.bind (run row19025Orientation.signs 10 0x312032a882b686a0a85360a2a840a873a253a031)) = box19025_4_gram14_run0 := by decide +kernel

private theorem box19025_4_gram14_run : box19025_4_gram12_right.bind (run row19025Orientation.signs 10 0x312032a882b686a0a85360a2a840a873a253a031) = box19025_4_gram14_run0 :=
  box19025_4_gram14_run0_eq

def box19025_4_gram14 : Tree 12 := .close 10 0x312032a882b686a0a85360a2a840a873a253a031
private theorem box19025_4_gram14_checked : box19025_4_gram14.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box19025_4_gram14_run (by decide +kernel)

def box19025_4_gram12 : Tree 12 := .split 3 0xa6b7ba71a051 3 10 (-39840317720028) box19025_4_gram13 box19025_4_gram14
private theorem box19025_4_gram12_checked : box19025_4_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box19025_4_gram12_run box19025_4_gram12_left_eq box19025_4_gram12_right_eq box19025_4_gram13_checked box19025_4_gram14_checked

def box19025_4_gram6 : Tree 12 := .split 0 0x0 1 10 (166370810198559) box19025_4_gram7 box19025_4_gram12
private theorem box19025_4_gram6_checked : box19025_4_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box19025_4_gram6_run box19025_4_gram6_left_eq box19025_4_gram6_right_eq box19025_4_gram7_checked box19025_4_gram12_checked

def box19025_4_gram4 : Tree 12 := .split 6 0xb352b285825382a0ba71a051 3 10 (-61775695512145) box19025_4_gram5 box19025_4_gram6
private theorem box19025_4_gram4_checked : box19025_4_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_4_gram4_run box19025_4_gram4_left_eq box19025_4_gram4_right_eq box19025_4_gram5_checked box19025_4_gram6_checked

def box19025_4_gram2 : Tree 12 := .split 13 0x321021535021823021303210215321303210a873215321303210 1 10 (127106557723942) box19025_4_gram3 box19025_4_gram4
private theorem box19025_4_gram2_checked : box19025_4_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_4_gram2_run box19025_4_gram2_left_eq box19025_4_gram2_right_eq box19025_4_gram3_checked box19025_4_gram4_checked

def box19025_4_gram0 : Tree 12 := .split 13 0x21532130321021532130321021532130321021303210a8532153 3 10 (-105646451096380) box19025_4_gram1 box19025_4_gram2
private theorem box19025_4_gram0_checked : box19025_4_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_4_start = true :=
  Tree.checkToFrom_split_eq box19025_4_gram0_run box19025_4_gram0_left_eq box19025_4_gram0_right_eq box19025_4_gram1_checked box19025_4_gram2_checked

def box19025_4 : CoherenceTree 12 := .box box19025_4_gram0

theorem box19025_4_checked : box19025_4.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box19025_4_gram0)
    box19025_4_start_eq box19025_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
