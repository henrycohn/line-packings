module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19929 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19929_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19929Pattern row19929Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box19929_9_start : Option (Grid 12) := box19929_9_startRows.map Grid.ofRows
private theorem box19929_9_start_eq : (some (angleStart row19929Pattern row19929Cuts (207482242207841, 207851678114774))) = box19929_9_start := by decide +kernel

private def box19929_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_start.bind (run row19929Orientation.signs 27 0x6032213063b2a532a2b3b2532153321086b9a387b986a8b3215390412130321086b963b8a387b2659174a8b3b0832153325121303210))).map Grid.toRows)
private def box19929_9_gram0_run0 : Option (Grid 12) := box19929_9_gram0_run0Rows.map Grid.ofRows
private theorem box19929_9_gram0_run0_eq : (box19929_9_start.bind (run row19929Orientation.signs 27 0x6032213063b2a532a2b3b2532153321086b9a387b986a8b3215390412130321086b963b8a387b2659174a8b3b0832153325121303210)) = box19929_9_gram0_run0 := by decide +kernel

private theorem box19929_9_gram0_run : box19929_9_start.bind (run row19929Orientation.signs 27 0x6032213063b2a532a2b3b2532153321086b9a387b986a8b3215390412130321086b963b8a387b2659174a8b3b0832153325121303210) = box19929_9_gram0_run0 :=
  box19929_9_gram0_run0_eq

private def box19929_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram0_run0 0 0 0 10 (-69092849472670) false).map Grid.toRows)
private def box19929_9_gram0_left : Option (Grid 12) := box19929_9_gram0_leftRows.map Grid.ofRows
private theorem box19929_9_gram0_left_eq : splitChild? row19929Orientation.signs box19929_9_gram0_run0 0 0 0 10 (-69092849472670) false = box19929_9_gram0_left := by decide +kernel

private def box19929_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram0_run0 0 0 0 10 (-69092849472670) true).map Grid.toRows)
private def box19929_9_gram0_right : Option (Grid 12) := box19929_9_gram0_rightRows.map Grid.ofRows
private theorem box19929_9_gram0_right_eq : splitChild? row19929Orientation.signs box19929_9_gram0_run0 0 0 0 10 (-69092849472670) true = box19929_9_gram0_right := by decide +kernel

private def box19929_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram0_left.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b33210a387a8b3a873b253215361525021213042103210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3215365b221303210))).map Grid.toRows)
private def box19929_9_gram1_run0 : Option (Grid 12) := box19929_9_gram1_run0Rows.map Grid.ofRows
private theorem box19929_9_gram1_run0_eq : (box19929_9_gram0_left.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b33210a387a8b3a873b253215361525021213042103210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3215365b221303210)) = box19929_9_gram1_run0 := by decide +kernel

private def box19929_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram1_run0.bind (run row19929Orientation.signs 23 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b33210a387a8b3))).map Grid.toRows)
private def box19929_9_gram1_run32 : Option (Grid 12) := box19929_9_gram1_run32Rows.map Grid.ofRows
private theorem box19929_9_gram1_run32_eq : (box19929_9_gram1_run0.bind (run row19929Orientation.signs 23 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b33210a387a8b3)) = box19929_9_gram1_run32 := by decide +kernel

private theorem box19929_9_gram1_run : box19929_9_gram0_left.bind (run row19929Orientation.signs 55 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b33210a387a8b3a873b253215361525021213042103210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3215365b221303210) = box19929_9_gram1_run32 :=
  run_from_eq row19929Orientation.signs 32 23 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b33210a387a8b3a873b253215361525021213042103210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3215365b221303210 box19929_9_gram1_run0_eq (box19929_9_gram1_run32_eq)

private def box19929_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram1_run32 0 0 0 7 (134637495356155) false).map Grid.toRows)
private def box19929_9_gram1_left : Option (Grid 12) := box19929_9_gram1_leftRows.map Grid.ofRows
private theorem box19929_9_gram1_left_eq : splitChild? row19929Orientation.signs box19929_9_gram1_run32 0 0 0 7 (134637495356155) false = box19929_9_gram1_left := by decide +kernel

private def box19929_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram1_run32 0 0 0 7 (134637495356155) true).map Grid.toRows)
private def box19929_9_gram1_right : Option (Grid 12) := box19929_9_gram1_rightRows.map Grid.ofRows
private theorem box19929_9_gram1_right_eq : splitChild? row19929Orientation.signs box19929_9_gram1_run32 0 0 0 7 (134637495356155) true = box19929_9_gram1_right := by decide +kernel

private def box19929_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram1_left.bind (run row19929Orientation.signs 27 0xba83a873a8b0b380a38080a7a387b087a087b0a370a3a073a8b0b7a8a387b08770a3b732a87080a7a38772a6a2b370a3a873a0737230))).map Grid.toRows)
private def box19929_9_gram2_run0 : Option (Grid 12) := box19929_9_gram2_run0Rows.map Grid.ofRows
private theorem box19929_9_gram2_run0_eq : (box19929_9_gram1_left.bind (run row19929Orientation.signs 27 0xba83a873a8b0b380a38080a7a387b087a087b0a370a3a073a8b0b7a8a387b08770a3b732a87080a7a38772a6a2b370a3a873a0737230)) = box19929_9_gram2_run0 := by decide +kernel

private theorem box19929_9_gram2_run : box19929_9_gram1_left.bind (run row19929Orientation.signs 27 0xba83a873a8b0b380a38080a7a387b087a087b0a370a3a073a8b0b7a8a387b08770a3b732a87080a7a38772a6a2b370a3a873a0737230) = box19929_9_gram2_run0 :=
  box19929_9_gram2_run0_eq

def box19929_9_gram2 : Tree 12 := .close 27 0xba83a873a8b0b380a38080a7a387b087a087b0a370a3a073a8b0b7a8a387b08770a3b732a87080a7a38772a6a2b370a3a873a0737230
private theorem box19929_9_gram2_checked : box19929_9_gram2.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box19929_9_gram2_run (by decide +kernel)

private def box19929_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram1_right.bind (run row19929Orientation.signs 6 0x60b2a5b3a2b3b0a380737230))).map Grid.toRows)
private def box19929_9_gram3_run0 : Option (Grid 12) := box19929_9_gram3_run0Rows.map Grid.ofRows
private theorem box19929_9_gram3_run0_eq : (box19929_9_gram1_right.bind (run row19929Orientation.signs 6 0x60b2a5b3a2b3b0a380737230)) = box19929_9_gram3_run0 := by decide +kernel

private theorem box19929_9_gram3_run : box19929_9_gram1_right.bind (run row19929Orientation.signs 6 0x60b2a5b3a2b3b0a380737230) = box19929_9_gram3_run0 :=
  box19929_9_gram3_run0_eq

private def box19929_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram3_run0 0 0 0 10 (-138472263793722) false).map Grid.toRows)
private def box19929_9_gram3_left : Option (Grid 12) := box19929_9_gram3_leftRows.map Grid.ofRows
private theorem box19929_9_gram3_left_eq : splitChild? row19929Orientation.signs box19929_9_gram3_run0 0 0 0 10 (-138472263793722) false = box19929_9_gram3_left := by decide +kernel

private def box19929_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram3_run0 0 0 0 10 (-138472263793722) true).map Grid.toRows)
private def box19929_9_gram3_right : Option (Grid 12) := box19929_9_gram3_rightRows.map Grid.ofRows
private theorem box19929_9_gram3_right_eq : splitChild? row19929Orientation.signs box19929_9_gram3_run0 0 0 0 10 (-138472263793722) true = box19929_9_gram3_right := by decide +kernel

private def box19929_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram3_left.bind (run row19929Orientation.signs 32 0x312032b992a621a6a296619492b3b25393b29172b9807240a23021306120321092a66094217490b393b290b27291a971903172a0b980648086b992a6a296429691a492b390b2a9b0b98090b29062b9806480b94092b393b260b29062423184b0b94043ba60ba92a690a6b0a3a971a051b4a0a180a230))).map Grid.toRows)
private def box19929_9_gram4_run0 : Option (Grid 12) := box19929_9_gram4_run0Rows.map Grid.ofRows
private theorem box19929_9_gram4_run0_eq : (box19929_9_gram3_left.bind (run row19929Orientation.signs 32 0x312032b992a621a6a296619492b3b25393b29172b9807240a23021306120321092a66094217490b393b290b27291a971903172a0b980648086b992a6a296429691a492b390b2a9b0b98090b29062b9806480b94092b393b260b29062423184b0b94043ba60ba92a690a6b0a3a971a051b4a0a180a230)) = box19929_9_gram4_run0 := by decide +kernel

private def box19929_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram4_run0.bind (run row19929Orientation.signs 27 0x312032b992a621a6a296619492b3b25393b29172b9807240a23021306120321092a66094217490b393b290b27291a971903172a0b980))).map Grid.toRows)
private def box19929_9_gram4_run32 : Option (Grid 12) := box19929_9_gram4_run32Rows.map Grid.ofRows
private theorem box19929_9_gram4_run32_eq : (box19929_9_gram4_run0.bind (run row19929Orientation.signs 27 0x312032b992a621a6a296619492b3b25393b29172b9807240a23021306120321092a66094217490b393b290b27291a971903172a0b980)) = box19929_9_gram4_run32 := by decide +kernel

private theorem box19929_9_gram4_run : box19929_9_gram3_left.bind (run row19929Orientation.signs 59 0x312032b992a621a6a296619492b3b25393b29172b9807240a23021306120321092a66094217490b393b290b27291a971903172a0b980648086b992a6a296429691a492b390b2a9b0b98090b29062b9806480b94092b393b260b29062423184b0b94043ba60ba92a690a6b0a3a971a051b4a0a180a230) = box19929_9_gram4_run32 :=
  run_from_eq row19929Orientation.signs 32 27 0x312032b992a621a6a296619492b3b25393b29172b9807240a23021306120321092a66094217490b393b290b27291a971903172a0b980648086b992a6a296429691a492b390b2a9b0b98090b29062b9806480b94092b393b260b29062423184b0b94043ba60ba92a690a6b0a3a971a051b4a0a180a230 box19929_9_gram4_run0_eq (box19929_9_gram4_run32_eq)

def box19929_9_gram4 : Tree 12 := .close 59 0x312032b992a621a6a296619492b3b25393b29172b9807240a23021306120321092a66094217490b393b290b27291a971903172a0b980648086b992a6a296429691a492b390b2a9b0b98090b29062b9806480b94092b393b260b29062423184b0b94043ba60ba92a690a6b0a3a971a051b4a0a180a230
private theorem box19929_9_gram4_checked : box19929_9_gram4.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box19929_9_gram4_run (by decide +kernel)

private theorem box19929_9_gram5_run : box19929_9_gram3_right.bind (run row19929Orientation.signs 0 0x0) = box19929_9_gram3_right :=
  run_from_zero row19929Orientation.signs 0 box19929_9_gram3_right

private def box19929_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram3_right 0 0 0 7 (171244586735464) false).map Grid.toRows)
private def box19929_9_gram5_left : Option (Grid 12) := box19929_9_gram5_leftRows.map Grid.ofRows
private theorem box19929_9_gram5_left_eq : splitChild? row19929Orientation.signs box19929_9_gram3_right 0 0 0 7 (171244586735464) false = box19929_9_gram5_left := by decide +kernel

private def box19929_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram3_right 0 0 0 7 (171244586735464) true).map Grid.toRows)
private def box19929_9_gram5_right : Option (Grid 12) := box19929_9_gram5_rightRows.map Grid.ofRows
private theorem box19929_9_gram5_right_eq : splitChild? row19929Orientation.signs box19929_9_gram3_right 0 0 0 7 (171244586735464) true = box19929_9_gram5_right := by decide +kernel

private def box19929_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram5_left.bind (run row19929Orientation.signs 16 0x60b26120b0a360b284b0a387b0a3a8b0b4a08170a3879174b0838073a8707130))).map Grid.toRows)
private def box19929_9_gram6_run0 : Option (Grid 12) := box19929_9_gram6_run0Rows.map Grid.ofRows
private theorem box19929_9_gram6_run0_eq : (box19929_9_gram5_left.bind (run row19929Orientation.signs 16 0x60b26120b0a360b284b0a387b0a3a8b0b4a08170a3879174b0838073a8707130)) = box19929_9_gram6_run0 := by decide +kernel

private theorem box19929_9_gram6_run : box19929_9_gram5_left.bind (run row19929Orientation.signs 16 0x60b26120b0a360b284b0a387b0a3a8b0b4a08170a3879174b0838073a8707130) = box19929_9_gram6_run0 :=
  box19929_9_gram6_run0_eq

private def box19929_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram6_run0 0 0 0 10 (-102973939955854) false).map Grid.toRows)
private def box19929_9_gram6_left : Option (Grid 12) := box19929_9_gram6_leftRows.map Grid.ofRows
private theorem box19929_9_gram6_left_eq : splitChild? row19929Orientation.signs box19929_9_gram6_run0 0 0 0 10 (-102973939955854) false = box19929_9_gram6_left := by decide +kernel

private def box19929_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram6_run0 0 0 0 10 (-102973939955854) true).map Grid.toRows)
private def box19929_9_gram6_right : Option (Grid 12) := box19929_9_gram6_rightRows.map Grid.ofRows
private theorem box19929_9_gram6_right_eq : splitChild? row19929Orientation.signs box19929_9_gram6_run0 0 0 0 10 (-102973939955854) true = box19929_9_gram6_right := by decide +kernel

private def box19929_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram6_left.bind (run row19929Orientation.signs 7 0x813081a780a781a3a8b0a180a870))).map Grid.toRows)
private def box19929_9_gram7_run0 : Option (Grid 12) := box19929_9_gram7_run0Rows.map Grid.ofRows
private theorem box19929_9_gram7_run0_eq : (box19929_9_gram6_left.bind (run row19929Orientation.signs 7 0x813081a780a781a3a8b0a180a870)) = box19929_9_gram7_run0 := by decide +kernel

private theorem box19929_9_gram7_run : box19929_9_gram6_left.bind (run row19929Orientation.signs 7 0x813081a780a781a3a8b0a180a870) = box19929_9_gram7_run0 :=
  box19929_9_gram7_run0_eq

def box19929_9_gram7 : Tree 12 := .close 7 0x813081a780a781a3a8b0a180a870
private theorem box19929_9_gram7_checked : box19929_9_gram7.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box19929_9_gram7_run (by decide +kernel)

private def box19929_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram6_right.bind (run row19929Orientation.signs 19 0x6198819661a4816363716180a1308610631086b9a387b98661a486a06480a1806180a870a130))).map Grid.toRows)
private def box19929_9_gram8_run0 : Option (Grid 12) := box19929_9_gram8_run0Rows.map Grid.ofRows
private theorem box19929_9_gram8_run0_eq : (box19929_9_gram6_right.bind (run row19929Orientation.signs 19 0x6198819661a4816363716180a1308610631086b9a387b98661a486a06480a1806180a870a130)) = box19929_9_gram8_run0 := by decide +kernel

private theorem box19929_9_gram8_run : box19929_9_gram6_right.bind (run row19929Orientation.signs 19 0x6198819661a4816363716180a1308610631086b9a387b98661a486a06480a1806180a870a130) = box19929_9_gram8_run0 :=
  box19929_9_gram8_run0_eq

def box19929_9_gram8 : Tree 12 := .close 19 0x6198819661a4816363716180a1308610631086b9a387b98661a486a06480a1806180a870a130
private theorem box19929_9_gram8_checked : box19929_9_gram8.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box19929_9_gram8_run (by decide +kernel)

def box19929_9_gram6 : Tree 12 := .split 16 0x60b26120b0a360b284b0a387b0a3a8b0b4a08170a3879174b0838073a8707130 0 10 (-102973939955854) box19929_9_gram7 box19929_9_gram8
private theorem box19929_9_gram6_checked : box19929_9_gram6.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box19929_9_gram6_run box19929_9_gram6_left_eq box19929_9_gram6_right_eq box19929_9_gram7_checked box19929_9_gram8_checked

private def box19929_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram5_right.bind (run row19929Orientation.signs 10 0x4231648043818471813090878073817072307130))).map Grid.toRows)
private def box19929_9_gram9_run0 : Option (Grid 12) := box19929_9_gram9_run0Rows.map Grid.ofRows
private theorem box19929_9_gram9_run0_eq : (box19929_9_gram5_right.bind (run row19929Orientation.signs 10 0x4231648043818471813090878073817072307130)) = box19929_9_gram9_run0 := by decide +kernel

private theorem box19929_9_gram9_run : box19929_9_gram5_right.bind (run row19929Orientation.signs 10 0x4231648043818471813090878073817072307130) = box19929_9_gram9_run0 :=
  box19929_9_gram9_run0_eq

private def box19929_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram9_run0 0 0 0 10 (-103782556633196) false).map Grid.toRows)
private def box19929_9_gram9_left : Option (Grid 12) := box19929_9_gram9_leftRows.map Grid.ofRows
private theorem box19929_9_gram9_left_eq : splitChild? row19929Orientation.signs box19929_9_gram9_run0 0 0 0 10 (-103782556633196) false = box19929_9_gram9_left := by decide +kernel

private def box19929_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram9_run0 0 0 0 10 (-103782556633196) true).map Grid.toRows)
private def box19929_9_gram9_right : Option (Grid 12) := box19929_9_gram9_rightRows.map Grid.ofRows
private theorem box19929_9_gram9_right_eq : splitChild? row19929Orientation.signs box19929_9_gram9_run0 0 0 0 10 (-103782556633196) true = box19929_9_gram9_right := by decide +kernel

private def box19929_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram9_left.bind (run row19929Orientation.signs 2 0x60b2b0a3))).map Grid.toRows)
private def box19929_9_gram10_run0 : Option (Grid 12) := box19929_9_gram10_run0Rows.map Grid.ofRows
private theorem box19929_9_gram10_run0_eq : (box19929_9_gram9_left.bind (run row19929Orientation.signs 2 0x60b2b0a3)) = box19929_9_gram10_run0 := by decide +kernel

private theorem box19929_9_gram10_run : box19929_9_gram9_left.bind (run row19929Orientation.signs 2 0x60b2b0a3) = box19929_9_gram10_run0 :=
  box19929_9_gram10_run0_eq

private def box19929_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram10_run0 0 0 0 7 (189548132425119) false).map Grid.toRows)
private def box19929_9_gram10_left : Option (Grid 12) := box19929_9_gram10_leftRows.map Grid.ofRows
private theorem box19929_9_gram10_left_eq : splitChild? row19929Orientation.signs box19929_9_gram10_run0 0 0 0 7 (189548132425119) false = box19929_9_gram10_left := by decide +kernel

private def box19929_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram10_run0 0 0 0 7 (189548132425119) true).map Grid.toRows)
private def box19929_9_gram10_right : Option (Grid 12) := box19929_9_gram10_rightRows.map Grid.ofRows
private theorem box19929_9_gram10_right_eq : splitChild? row19929Orientation.signs box19929_9_gram10_run0 0 0 0 7 (189548132425119) true = box19929_9_gram10_right := by decide +kernel

private def box19929_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram10_left.bind (run row19929Orientation.signs 25 0x7196917661a476a176917681a1806180a18761a460b28691a8b086a0a1806180a870813061949174b0a3b0838073a3707130))).map Grid.toRows)
private def box19929_9_gram11_run0 : Option (Grid 12) := box19929_9_gram11_run0Rows.map Grid.ofRows
private theorem box19929_9_gram11_run0_eq : (box19929_9_gram10_left.bind (run row19929Orientation.signs 25 0x7196917661a476a176917681a1806180a18761a460b28691a8b086a0a1806180a870813061949174b0a3b0838073a3707130)) = box19929_9_gram11_run0 := by decide +kernel

private theorem box19929_9_gram11_run : box19929_9_gram10_left.bind (run row19929Orientation.signs 25 0x7196917661a476a176917681a1806180a18761a460b28691a8b086a0a1806180a870813061949174b0a3b0838073a3707130) = box19929_9_gram11_run0 :=
  box19929_9_gram11_run0_eq

def box19929_9_gram11 : Tree 12 := .close 25 0x7196917661a476a176917681a1806180a18761a460b28691a8b086a0a1806180a870813061949174b0a3b0838073a3707130
private theorem box19929_9_gram11_checked : box19929_9_gram11.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box19929_9_gram11_run (by decide +kernel)

private def box19929_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram10_right.bind (run row19929Orientation.signs 32 0xa25386916180a387b18761a4a8b38691a1806180b7a8a38761a4a8b38691a8714031a18061808691a8714371a180618061948691648143819081a8718471a18061808130619491748073a37072307130))).map Grid.toRows)
private def box19929_9_gram12_run0 : Option (Grid 12) := box19929_9_gram12_run0Rows.map Grid.ofRows
private theorem box19929_9_gram12_run0_eq : (box19929_9_gram10_right.bind (run row19929Orientation.signs 32 0xa25386916180a387b18761a4a8b38691a1806180b7a8a38761a4a8b38691a8714031a18061808691a8714371a180618061948691648143819081a8718471a18061808130619491748073a37072307130)) = box19929_9_gram12_run0 := by decide +kernel

private def box19929_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram12_run0.bind (run row19929Orientation.signs 8 0xa25386916180a387b18761a4a8b38691))).map Grid.toRows)
private def box19929_9_gram12_run32 : Option (Grid 12) := box19929_9_gram12_run32Rows.map Grid.ofRows
private theorem box19929_9_gram12_run32_eq : (box19929_9_gram12_run0.bind (run row19929Orientation.signs 8 0xa25386916180a387b18761a4a8b38691)) = box19929_9_gram12_run32 := by decide +kernel

private theorem box19929_9_gram12_run : box19929_9_gram10_right.bind (run row19929Orientation.signs 40 0xa25386916180a387b18761a4a8b38691a1806180b7a8a38761a4a8b38691a8714031a18061808691a8714371a180618061948691648143819081a8718471a18061808130619491748073a37072307130) = box19929_9_gram12_run32 :=
  run_from_eq row19929Orientation.signs 32 8 0xa25386916180a387b18761a4a8b38691a1806180b7a8a38761a4a8b38691a8714031a18061808691a8714371a180618061948691648143819081a8718471a18061808130619491748073a37072307130 box19929_9_gram12_run0_eq (box19929_9_gram12_run32_eq)

private def box19929_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram12_run32 0 0 0 10 (-121127410213459) false).map Grid.toRows)
private def box19929_9_gram12_left : Option (Grid 12) := box19929_9_gram12_leftRows.map Grid.ofRows
private theorem box19929_9_gram12_left_eq : splitChild? row19929Orientation.signs box19929_9_gram12_run32 0 0 0 10 (-121127410213459) false = box19929_9_gram12_left := by decide +kernel

private def box19929_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram12_run32 0 0 0 10 (-121127410213459) true).map Grid.toRows)
private def box19929_9_gram12_right : Option (Grid 12) := box19929_9_gram12_rightRows.map Grid.ofRows
private theorem box19929_9_gram12_right_eq : splitChild? row19929Orientation.signs box19929_9_gram12_run32 0 0 0 10 (-121127410213459) true = box19929_9_gram12_right := by decide +kernel

private def box19929_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram12_left.bind (run row19929Orientation.signs 32 0x20a66094908364729342904242314031432192b076a0b9807240a23021303210b0a8a38792a642a621a690a6a29661a464816081a871927172a0a1806180a870a270a940))).map Grid.toRows)
private def box19929_9_gram13_run0 : Option (Grid 12) := box19929_9_gram13_run0Rows.map Grid.ofRows
private theorem box19929_9_gram13_run0_eq : (box19929_9_gram12_left.bind (run row19929Orientation.signs 32 0x20a66094908364729342904242314031432192b076a0b9807240a23021303210b0a8a38792a642a621a690a6a29661a464816081a871927172a0a1806180a870a270a940)) = box19929_9_gram13_run0 := by decide +kernel

private def box19929_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram13_run0.bind (run row19929Orientation.signs 2 0x20a66094))).map Grid.toRows)
private def box19929_9_gram13_run32 : Option (Grid 12) := box19929_9_gram13_run32Rows.map Grid.ofRows
private theorem box19929_9_gram13_run32_eq : (box19929_9_gram13_run0.bind (run row19929Orientation.signs 2 0x20a66094)) = box19929_9_gram13_run32 := by decide +kernel

private theorem box19929_9_gram13_run : box19929_9_gram12_left.bind (run row19929Orientation.signs 34 0x20a66094908364729342904242314031432192b076a0b9807240a23021303210b0a8a38792a642a621a690a6a29661a464816081a871927172a0a1806180a870a270a940) = box19929_9_gram13_run32 :=
  run_from_eq row19929Orientation.signs 32 2 0x20a66094908364729342904242314031432192b076a0b9807240a23021303210b0a8a38792a642a621a690a6a29661a464816081a871927172a0a1806180a870a270a940 box19929_9_gram13_run0_eq (box19929_9_gram13_run32_eq)

def box19929_9_gram13 : Tree 12 := .close 34 0x20a66094908364729342904242314031432192b076a0b9807240a23021303210b0a8a38792a642a621a690a6a29661a464816081a871927172a0a1806180a870a270a940
private theorem box19929_9_gram13_checked : box19929_9_gram13.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box19929_9_gram13_run (by decide +kernel)

private def box19929_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram12_right.bind (run row19929Orientation.signs 32 0x6194916464729172617297627462927142717261762176a072a0a26021307620321021b692a642a661a4a2b3b2536481608186a0a180a230a1302130321021b661a4a871a1806180a370a940a130))).map Grid.toRows)
private def box19929_9_gram14_run0 : Option (Grid 12) := box19929_9_gram14_run0Rows.map Grid.ofRows
private theorem box19929_9_gram14_run0_eq : (box19929_9_gram12_right.bind (run row19929Orientation.signs 32 0x6194916464729172617297627462927142717261762176a072a0a26021307620321021b692a642a661a4a2b3b2536481608186a0a180a230a1302130321021b661a4a871a1806180a370a940a130)) = box19929_9_gram14_run0 := by decide +kernel

private def box19929_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram14_run0.bind (run row19929Orientation.signs 7 0x6194916464729172617297627462))).map Grid.toRows)
private def box19929_9_gram14_run32 : Option (Grid 12) := box19929_9_gram14_run32Rows.map Grid.ofRows
private theorem box19929_9_gram14_run32_eq : (box19929_9_gram14_run0.bind (run row19929Orientation.signs 7 0x6194916464729172617297627462)) = box19929_9_gram14_run32 := by decide +kernel

private theorem box19929_9_gram14_run : box19929_9_gram12_right.bind (run row19929Orientation.signs 39 0x6194916464729172617297627462927142717261762176a072a0a26021307620321021b692a642a661a4a2b3b2536481608186a0a180a230a1302130321021b661a4a871a1806180a370a940a130) = box19929_9_gram14_run32 :=
  run_from_eq row19929Orientation.signs 32 7 0x6194916464729172617297627462927142717261762176a072a0a26021307620321021b692a642a661a4a2b3b2536481608186a0a180a230a1302130321021b661a4a871a1806180a370a940a130 box19929_9_gram14_run0_eq (box19929_9_gram14_run32_eq)

def box19929_9_gram14 : Tree 12 := .close 39 0x6194916464729172617297627462927142717261762176a072a0a26021307620321021b692a642a661a4a2b3b2536481608186a0a180a230a1302130321021b661a4a871a1806180a370a940a130
private theorem box19929_9_gram14_checked : box19929_9_gram14.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box19929_9_gram14_run (by decide +kernel)

def box19929_9_gram12 : Tree 12 := .split 40 0xa25386916180a387b18761a4a8b38691a1806180b7a8a38761a4a8b38691a8714031a18061808691a8714371a180618061948691648143819081a8718471a18061808130619491748073a37072307130 0 10 (-121127410213459) box19929_9_gram13 box19929_9_gram14
private theorem box19929_9_gram12_checked : box19929_9_gram12.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box19929_9_gram12_run box19929_9_gram12_left_eq box19929_9_gram12_right_eq box19929_9_gram13_checked box19929_9_gram14_checked

def box19929_9_gram10 : Tree 12 := .split 2 0x60b2b0a3 0 7 (189548132425119) box19929_9_gram11 box19929_9_gram12
private theorem box19929_9_gram10_checked : box19929_9_gram10.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box19929_9_gram10_run box19929_9_gram10_left_eq box19929_9_gram10_right_eq box19929_9_gram11_checked box19929_9_gram12_checked

private def box19929_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram9_right.bind (run row19929Orientation.signs 32 0x70434372743270327241432172402130321042a62174a2b3b2534271a2602130321042a621746081a260724042a68691608172a06180a26061a460a4869160816480618060b2b062608161a4b0a3a130))).map Grid.toRows)
private def box19929_9_gram15_run0 : Option (Grid 12) := box19929_9_gram15_run0Rows.map Grid.ofRows
private theorem box19929_9_gram15_run0_eq : (box19929_9_gram9_right.bind (run row19929Orientation.signs 32 0x70434372743270327241432172402130321042a62174a2b3b2534271a2602130321042a621746081a260724042a68691608172a06180a26061a460a4869160816480618060b2b062608161a4b0a3a130)) = box19929_9_gram15_run0 := by decide +kernel

private def box19929_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram15_run0.bind (run row19929Orientation.signs 8 0x70434372743270327241432172402130))).map Grid.toRows)
private def box19929_9_gram15_run32 : Option (Grid 12) := box19929_9_gram15_run32Rows.map Grid.ofRows
private theorem box19929_9_gram15_run32_eq : (box19929_9_gram15_run0.bind (run row19929Orientation.signs 8 0x70434372743270327241432172402130)) = box19929_9_gram15_run32 := by decide +kernel

private theorem box19929_9_gram15_run : box19929_9_gram9_right.bind (run row19929Orientation.signs 40 0x70434372743270327241432172402130321042a62174a2b3b2534271a2602130321042a621746081a260724042a68691608172a06180a26061a460a4869160816480618060b2b062608161a4b0a3a130) = box19929_9_gram15_run32 :=
  run_from_eq row19929Orientation.signs 32 8 0x70434372743270327241432172402130321042a62174a2b3b2534271a2602130321042a621746081a260724042a68691608172a06180a26061a460a4869160816480618060b2b062608161a4b0a3a130 box19929_9_gram15_run0_eq (box19929_9_gram15_run32_eq)

def box19929_9_gram15 : Tree 12 := .close 40 0x70434372743270327241432172402130321042a62174a2b3b2534271a2602130321042a621746081a260724042a68691608172a06180a26061a460a4869160816480618060b2b062608161a4b0a3a130
private theorem box19929_9_gram15_checked : box19929_9_gram15.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box19929_9_gram15_run (by decide +kernel)

def box19929_9_gram9 : Tree 12 := .split 10 0x4231648043818471813090878073817072307130 0 10 (-103782556633196) box19929_9_gram10 box19929_9_gram15
private theorem box19929_9_gram9_checked : box19929_9_gram9.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box19929_9_gram9_run box19929_9_gram9_left_eq box19929_9_gram9_right_eq box19929_9_gram10_checked box19929_9_gram15_checked

def box19929_9_gram5 : Tree 12 := .split 0 0x0 0 7 (171244586735464) box19929_9_gram6 box19929_9_gram9
private theorem box19929_9_gram5_checked : box19929_9_gram5.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box19929_9_gram5_run box19929_9_gram5_left_eq box19929_9_gram5_right_eq box19929_9_gram6_checked box19929_9_gram9_checked

def box19929_9_gram3 : Tree 12 := .split 6 0x60b2a5b3a2b3b0a380737230 0 10 (-138472263793722) box19929_9_gram4 box19929_9_gram5
private theorem box19929_9_gram3_checked : box19929_9_gram3.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box19929_9_gram3_run box19929_9_gram3_left_eq box19929_9_gram3_right_eq box19929_9_gram4_checked box19929_9_gram5_checked

def box19929_9_gram1 : Tree 12 := .split 55 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b33210a387a8b3a873b253215361525021213042103210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3215365b221303210 0 7 (134637495356155) box19929_9_gram2 box19929_9_gram3
private theorem box19929_9_gram1_checked : box19929_9_gram1.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box19929_9_gram1_run box19929_9_gram1_left_eq box19929_9_gram1_right_eq box19929_9_gram2_checked box19929_9_gram3_checked

private def box19929_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram0_right.bind (run row19929Orientation.signs 32 0xa387a8b370a3a387a8b3a873a387a8b3a873a387a8b3a873b051a387a8b3a873b132502121303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210))).map Grid.toRows)
private def box19929_9_gram16_run0 : Option (Grid 12) := box19929_9_gram16_run0Rows.map Grid.ofRows
private theorem box19929_9_gram16_run0_eq : (box19929_9_gram0_right.bind (run row19929Orientation.signs 32 0xa387a8b370a3a387a8b3a873a387a8b3a873a387a8b3a873b051a387a8b3a873b132502121303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210)) = box19929_9_gram16_run0 := by decide +kernel

private def box19929_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram16_run0.bind (run row19929Orientation.signs 19 0xa387a8b370a3a387a8b3a873a387a8b3a873a387a8b3a873b051a387a8b3a873b13250212130))).map Grid.toRows)
private def box19929_9_gram16_run32 : Option (Grid 12) := box19929_9_gram16_run32Rows.map Grid.ofRows
private theorem box19929_9_gram16_run32_eq : (box19929_9_gram16_run0.bind (run row19929Orientation.signs 19 0xa387a8b370a3a387a8b3a873a387a8b3a873a387a8b3a873b051a387a8b3a873b13250212130)) = box19929_9_gram16_run32 := by decide +kernel

private theorem box19929_9_gram16_run : box19929_9_gram0_right.bind (run row19929Orientation.signs 51 0xa387a8b370a3a387a8b3a873a387a8b3a873a387a8b3a873b051a387a8b3a873b132502121303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210) = box19929_9_gram16_run32 :=
  run_from_eq row19929Orientation.signs 32 19 0xa387a8b370a3a387a8b3a873a387a8b3a873a387a8b3a873b051a387a8b3a873b132502121303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210 box19929_9_gram16_run0_eq (box19929_9_gram16_run32_eq)

private def box19929_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram16_run32 0 0 0 7 (110167795816047) false).map Grid.toRows)
private def box19929_9_gram16_left : Option (Grid 12) := box19929_9_gram16_leftRows.map Grid.ofRows
private theorem box19929_9_gram16_left_eq : splitChild? row19929Orientation.signs box19929_9_gram16_run32 0 0 0 7 (110167795816047) false = box19929_9_gram16_left := by decide +kernel

private def box19929_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram16_run32 0 0 0 7 (110167795816047) true).map Grid.toRows)
private def box19929_9_gram16_right : Option (Grid 12) := box19929_9_gram16_rightRows.map Grid.ofRows
private theorem box19929_9_gram16_right_eq : splitChild? row19929Orientation.signs box19929_9_gram16_run32 0 0 0 7 (110167795816047) true = box19929_9_gram16_right := by decide +kernel

private def box19929_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram16_left.bind (run row19929Orientation.signs 22 0xb087429664b0b74060b29271b051b480b187b08772a6a2b3a051b740a153b051b487b187a5b3847081707230))).map Grid.toRows)
private def box19929_9_gram17_run0 : Option (Grid 12) := box19929_9_gram17_run0Rows.map Grid.ofRows
private theorem box19929_9_gram17_run0_eq : (box19929_9_gram16_left.bind (run row19929Orientation.signs 22 0xb087429664b0b74060b29271b051b480b187b08772a6a2b3a051b740a153b051b487b187a5b3847081707230)) = box19929_9_gram17_run0 := by decide +kernel

private theorem box19929_9_gram17_run : box19929_9_gram16_left.bind (run row19929Orientation.signs 22 0xb087429664b0b74060b29271b051b480b187b08772a6a2b3a051b740a153b051b487b187a5b3847081707230) = box19929_9_gram17_run0 :=
  box19929_9_gram17_run0_eq

private def box19929_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram17_run0 0 0 0 10 (197258413819) false).map Grid.toRows)
private def box19929_9_gram17_left : Option (Grid 12) := box19929_9_gram17_leftRows.map Grid.ofRows
private theorem box19929_9_gram17_left_eq : splitChild? row19929Orientation.signs box19929_9_gram17_run0 0 0 0 10 (197258413819) false = box19929_9_gram17_left := by decide +kernel

private def box19929_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram17_run0 0 0 0 10 (197258413819) true).map Grid.toRows)
private def box19929_9_gram17_right : Option (Grid 12) := box19929_9_gram17_rightRows.map Grid.ofRows
private theorem box19929_9_gram17_right_eq : splitChild? row19929Orientation.signs box19929_9_gram17_run0 0 0 0 10 (197258413819) true = box19929_9_gram17_right := by decide +kernel

private def box19929_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram17_left.bind (run row19929Orientation.signs 14 0x7430431043baa3b8b3a840a6b47660a4769460b276a0b4a064a0a870))).map Grid.toRows)
private def box19929_9_gram18_run0 : Option (Grid 12) := box19929_9_gram18_run0Rows.map Grid.ofRows
private theorem box19929_9_gram18_run0_eq : (box19929_9_gram17_left.bind (run row19929Orientation.signs 14 0x7430431043baa3b8b3a840a6b47660a4769460b276a0b4a064a0a870)) = box19929_9_gram18_run0 := by decide +kernel

private theorem box19929_9_gram18_run : box19929_9_gram17_left.bind (run row19929Orientation.signs 14 0x7430431043baa3b8b3a840a6b47660a4769460b276a0b4a064a0a870) = box19929_9_gram18_run0 :=
  box19929_9_gram18_run0_eq

def box19929_9_gram18 : Tree 12 := .close 14 0x7430431043baa3b8b3a840a6b47660a4769460b276a0b4a064a0a870
private theorem box19929_9_gram18_checked : box19929_9_gram18.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box19929_9_gram18_run (by decide +kernel)

private def box19929_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram17_right.bind (run row19929Orientation.signs 9 0xb5a454b354b243b2b45142b0b4a054a043a0))).map Grid.toRows)
private def box19929_9_gram19_run0 : Option (Grid 12) := box19929_9_gram19_run0Rows.map Grid.ofRows
private theorem box19929_9_gram19_run0_eq : (box19929_9_gram17_right.bind (run row19929Orientation.signs 9 0xb5a454b354b243b2b45142b0b4a054a043a0)) = box19929_9_gram19_run0 := by decide +kernel

private theorem box19929_9_gram19_run : box19929_9_gram17_right.bind (run row19929Orientation.signs 9 0xb5a454b354b243b2b45142b0b4a054a043a0) = box19929_9_gram19_run0 :=
  box19929_9_gram19_run0_eq

def box19929_9_gram19 : Tree 12 := .close 9 0xb5a454b354b243b2b45142b0b4a054a043a0
private theorem box19929_9_gram19_checked : box19929_9_gram19.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box19929_9_gram19_run (by decide +kernel)

def box19929_9_gram17 : Tree 12 := .split 22 0xb087429664b0b74060b29271b051b480b187b08772a6a2b3a051b740a153b051b487b187a5b3847081707230 0 10 (197258413819) box19929_9_gram18 box19929_9_gram19
private theorem box19929_9_gram17_checked : box19929_9_gram17.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box19929_9_gram17_run box19929_9_gram17_left_eq box19929_9_gram17_right_eq box19929_9_gram18_checked box19929_9_gram19_checked

private def box19929_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram16_right.bind (run row19929Orientation.signs 19 0x648060a460b26480a2b3b0a3a387a8b3a873a15360b284a0a387a5b3b0a3b083a873a0738073))).map Grid.toRows)
private def box19929_9_gram20_run0 : Option (Grid 12) := box19929_9_gram20_run0Rows.map Grid.ofRows
private theorem box19929_9_gram20_run0_eq : (box19929_9_gram16_right.bind (run row19929Orientation.signs 19 0x648060a460b26480a2b3b0a3a387a8b3a873a15360b284a0a387a5b3b0a3b083a873a0738073)) = box19929_9_gram20_run0 := by decide +kernel

private theorem box19929_9_gram20_run : box19929_9_gram16_right.bind (run row19929Orientation.signs 19 0x648060a460b26480a2b3b0a3a387a8b3a873a15360b284a0a387a5b3b0a3b083a873a0738073) = box19929_9_gram20_run0 :=
  box19929_9_gram20_run0_eq

private def box19929_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram20_run0 0 0 0 10 (-11412400238870) false).map Grid.toRows)
private def box19929_9_gram20_left : Option (Grid 12) := box19929_9_gram20_leftRows.map Grid.ofRows
private theorem box19929_9_gram20_left_eq : splitChild? row19929Orientation.signs box19929_9_gram20_run0 0 0 0 10 (-11412400238870) false = box19929_9_gram20_left := by decide +kernel

private def box19929_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_9_gram20_run0 0 0 0 10 (-11412400238870) true).map Grid.toRows)
private def box19929_9_gram20_right : Option (Grid 12) := box19929_9_gram20_rightRows.map Grid.ofRows
private theorem box19929_9_gram20_right_eq : splitChild? row19929Orientation.signs box19929_9_gram20_run0 0 0 0 10 (-11412400238870) true = box19929_9_gram20_right := by decide +kernel

private def box19929_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram20_left.bind (run row19929Orientation.signs 12 0x7430431040a660a460b2b062a062648060a4b0a384a043a0))).map Grid.toRows)
private def box19929_9_gram21_run0 : Option (Grid 12) := box19929_9_gram21_run0Rows.map Grid.ofRows
private theorem box19929_9_gram21_run0_eq : (box19929_9_gram20_left.bind (run row19929Orientation.signs 12 0x7430431040a660a460b2b062a062648060a4b0a384a043a0)) = box19929_9_gram21_run0 := by decide +kernel

private theorem box19929_9_gram21_run : box19929_9_gram20_left.bind (run row19929Orientation.signs 12 0x7430431040a660a460b2b062a062648060a4b0a384a043a0) = box19929_9_gram21_run0 :=
  box19929_9_gram21_run0_eq

def box19929_9_gram21 : Tree 12 := .close 12 0x7430431040a660a460b2b062a062648060a4b0a384a043a0
private theorem box19929_9_gram21_checked : box19929_9_gram21.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box19929_9_gram21_run (by decide +kernel)

private def box19929_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_9_gram20_right.bind (run row19929Orientation.signs 7 0xa51050a4a15454a1a54154a0a130))).map Grid.toRows)
private def box19929_9_gram22_run0 : Option (Grid 12) := box19929_9_gram22_run0Rows.map Grid.ofRows
private theorem box19929_9_gram22_run0_eq : (box19929_9_gram20_right.bind (run row19929Orientation.signs 7 0xa51050a4a15454a1a54154a0a130)) = box19929_9_gram22_run0 := by decide +kernel

private theorem box19929_9_gram22_run : box19929_9_gram20_right.bind (run row19929Orientation.signs 7 0xa51050a4a15454a1a54154a0a130) = box19929_9_gram22_run0 :=
  box19929_9_gram22_run0_eq

def box19929_9_gram22 : Tree 12 := .close 7 0xa51050a4a15454a1a54154a0a130
private theorem box19929_9_gram22_checked : box19929_9_gram22.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box19929_9_gram22_run (by decide +kernel)

def box19929_9_gram20 : Tree 12 := .split 19 0x648060a460b26480a2b3b0a3a387a8b3a873a15360b284a0a387a5b3b0a3b083a873a0738073 0 10 (-11412400238870) box19929_9_gram21 box19929_9_gram22
private theorem box19929_9_gram20_checked : box19929_9_gram20.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box19929_9_gram20_run box19929_9_gram20_left_eq box19929_9_gram20_right_eq box19929_9_gram21_checked box19929_9_gram22_checked

def box19929_9_gram16 : Tree 12 := .split 51 0xa387a8b370a3a387a8b3a873a387a8b3a873a387a8b3a873b051a387a8b3a873b132502121303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210 0 7 (110167795816047) box19929_9_gram17 box19929_9_gram20
private theorem box19929_9_gram16_checked : box19929_9_gram16.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box19929_9_gram16_run box19929_9_gram16_left_eq box19929_9_gram16_right_eq box19929_9_gram17_checked box19929_9_gram20_checked

def box19929_9_gram0 : Tree 12 := .split 27 0x6032213063b2a532a2b3b2532153321086b9a387b986a8b3215390412130321086b963b8a387b2659174a8b3b0832153325121303210 0 10 (-69092849472670) box19929_9_gram1 box19929_9_gram16
private theorem box19929_9_gram0_checked : box19929_9_gram0.checkToFrom row19929Orientation.signs (fun _ => false) box19929_9_start = true :=
  Tree.checkToFrom_split_eq box19929_9_gram0_run box19929_9_gram0_left_eq box19929_9_gram0_right_eq box19929_9_gram1_checked box19929_9_gram16_checked

def box19929_9 : CoherenceTree 12 := .box box19929_9_gram0

theorem box19929_9_checked : box19929_9.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19929Pattern) (s := row19929Orientation.signs) (cuts := row19929Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box19929_9_gram0)
    box19929_9_start_eq box19929_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
