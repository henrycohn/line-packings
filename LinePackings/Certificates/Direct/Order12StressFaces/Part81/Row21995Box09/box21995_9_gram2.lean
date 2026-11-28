module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_9_gram2_run : box21995_9_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram1_left

private def box21995_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram1_left 0 0 0 5 (164496330723980) false).map Grid.toRows)
private def box21995_9_gram2_left : Option (Grid 12) := box21995_9_gram2_leftRows.map Grid.ofRows
private theorem box21995_9_gram2_left_eq : splitChild? row21995Orientation.signs box21995_9_gram1_left 0 0 0 5 (164496330723980) false = box21995_9_gram2_left := by decide +kernel

private def box21995_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram1_left 0 0 0 5 (164496330723980) true).map Grid.toRows)
private def box21995_9_gram2_right : Option (Grid 12) := box21995_9_gram2_rightRows.map Grid.ofRows
private theorem box21995_9_gram2_right_eq : splitChild? row21995Orientation.signs box21995_9_gram1_left 0 0 0 5 (164496330723980) true = box21995_9_gram2_right := by decide +kernel

private def box21995_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram2_left.bind (run row21995Orientation.signs 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box21995_9_gram3_run0 : Option (Grid 12) := box21995_9_gram3_run0Rows.map Grid.ofRows
private theorem box21995_9_gram3_run0_eq : (box21995_9_gram2_left.bind (run row21995Orientation.signs 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150)) = box21995_9_gram3_run0 := by decide +kernel

private theorem box21995_9_gram3_run : box21995_9_gram2_left.bind (run row21995Orientation.signs 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150) = box21995_9_gram3_run0 :=
  box21995_9_gram3_run0_eq

def box21995_9_gram3 : Tree 12 := .close 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150
private theorem box21995_9_gram3_checked : box21995_9_gram3.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram3_run (by decide +kernel)

private theorem box21995_9_gram4_run : box21995_9_gram2_right.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram2_right :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram2_right

private def box21995_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram2_right 0 0 1 11 (46206144489423) false).map Grid.toRows)
private def box21995_9_gram4_left : Option (Grid 12) := box21995_9_gram4_leftRows.map Grid.ofRows
private theorem box21995_9_gram4_left_eq : splitChild? row21995Orientation.signs box21995_9_gram2_right 0 0 1 11 (46206144489423) false = box21995_9_gram4_left := by decide +kernel

private def box21995_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram2_right 0 0 1 11 (46206144489423) true).map Grid.toRows)
private def box21995_9_gram4_right : Option (Grid 12) := box21995_9_gram4_rightRows.map Grid.ofRows
private theorem box21995_9_gram4_right_eq : splitChild? row21995Orientation.signs box21995_9_gram2_right 0 0 1 11 (46206144489423) true = box21995_9_gram4_right := by decide +kernel

private def box21995_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram4_left.bind (run row21995Orientation.signs 13 0xa387a2b5a8b1a5b1a1b8a8b7a1b554b1b781b751b25121303210))).map Grid.toRows)
private def box21995_9_gram5_run0 : Option (Grid 12) := box21995_9_gram5_run0Rows.map Grid.ofRows
private theorem box21995_9_gram5_run0_eq : (box21995_9_gram4_left.bind (run row21995Orientation.signs 13 0xa387a2b5a8b1a5b1a1b8a8b7a1b554b1b781b751b25121303210)) = box21995_9_gram5_run0 := by decide +kernel

private theorem box21995_9_gram5_run : box21995_9_gram4_left.bind (run row21995Orientation.signs 13 0xa387a2b5a8b1a5b1a1b8a8b7a1b554b1b781b751b25121303210) = box21995_9_gram5_run0 :=
  box21995_9_gram5_run0_eq

private def box21995_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram5_run0 0 0 0 5 (185989286465910) false).map Grid.toRows)
private def box21995_9_gram5_left : Option (Grid 12) := box21995_9_gram5_leftRows.map Grid.ofRows
private theorem box21995_9_gram5_left_eq : splitChild? row21995Orientation.signs box21995_9_gram5_run0 0 0 0 5 (185989286465910) false = box21995_9_gram5_left := by decide +kernel

private def box21995_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram5_run0 0 0 0 5 (185989286465910) true).map Grid.toRows)
private def box21995_9_gram5_right : Option (Grid 12) := box21995_9_gram5_rightRows.map Grid.ofRows
private theorem box21995_9_gram5_right_eq : splitChild? row21995Orientation.signs box21995_9_gram5_run0 0 0 0 5 (185989286465910) true = box21995_9_gram5_right := by decide +kernel

private def box21995_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram5_left.bind (run row21995Orientation.signs 32 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690b490946071a461a4a09474b1b4a1b781b061405161b094a0b690a6909460a9407120a1b561a4a09486a2a532a8b154a1b061a05170514051a32194a0b690a6909460a2b5a1b571a461a4a094b052a532a5b174b1b4a154a1a0514051a32194a0a6909460a2b5a1b5b2a3b352a532a5b154a1b251a0514051a32121303210a3b8a2b5a1b5b283b352a532a8b1a5b154a1b251a32121303210a2b5a1b5b2838253b352a532a5b1b251a32121303210a2b5a1b5a532b251b051a321325021505310))).map Grid.toRows)
private def box21995_9_gram6_run0 : Option (Grid 12) := box21995_9_gram6_run0Rows.map Grid.ofRows
private theorem box21995_9_gram6_run0_eq : (box21995_9_gram5_left.bind (run row21995Orientation.signs 32 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690b490946071a461a4a09474b1b4a1b781b061405161b094a0b690a6909460a9407120a1b561a4a09486a2a532a8b154a1b061a05170514051a32194a0b690a6909460a2b5a1b571a461a4a094b052a532a5b174b1b4a154a1a0514051a32194a0a6909460a2b5a1b5b2a3b352a532a5b154a1b251a0514051a32121303210a3b8a2b5a1b5b283b352a532a8b1a5b154a1b251a32121303210a2b5a1b5b2838253b352a532a5b1b251a32121303210a2b5a1b5a532b251b051a321325021505310)) = box21995_9_gram6_run0 := by decide +kernel

private def box21995_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram6_run0.bind (run row21995Orientation.signs 32 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690b490946071a461a4a09474b1b4a1b781b061405161b094a0b690a6909460a9407120a1b561a4a09486a2a532a8b154a1b061a05170514051a32194a0b690a6909460a2b5a1b571a461a4a094b052a532a5b174b1b4a154a1a0514051a32194a0a6909460a2b5a1b5b2a3b352a532a5b154a1b251a0514051a32121303210a3b8))).map Grid.toRows)
private def box21995_9_gram6_run32 : Option (Grid 12) := box21995_9_gram6_run32Rows.map Grid.ofRows
private theorem box21995_9_gram6_run32_eq : (box21995_9_gram6_run0.bind (run row21995Orientation.signs 32 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690b490946071a461a4a09474b1b4a1b781b061405161b094a0b690a6909460a9407120a1b561a4a09486a2a532a8b154a1b061a05170514051a32194a0b690a6909460a2b5a1b571a461a4a094b052a532a5b174b1b4a154a1a0514051a32194a0a6909460a2b5a1b5b2a3b352a532a5b154a1b251a0514051a32121303210a3b8)) = box21995_9_gram6_run32 := by decide +kernel

private def box21995_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram6_run32.bind (run row21995Orientation.signs 32 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690b490946071a461a4a09474b1b4a1b781b061405161b094a0b690a6909460a9407120a1b561a4a09486a2a532a8b154a1b061a05170514051a32194a0b690a690))).map Grid.toRows)
private def box21995_9_gram6_run64 : Option (Grid 12) := box21995_9_gram6_run64Rows.map Grid.ofRows
private theorem box21995_9_gram6_run64_eq : (box21995_9_gram6_run32.bind (run row21995Orientation.signs 32 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690b490946071a461a4a09474b1b4a1b781b061405161b094a0b690a6909460a9407120a1b561a4a09486a2a532a8b154a1b061a05170514051a32194a0b690a690)) = box21995_9_gram6_run64 := by decide +kernel

private def box21995_9_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram6_run64.bind (run row21995Orientation.signs 20 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690))).map Grid.toRows)
private def box21995_9_gram6_run96 : Option (Grid 12) := box21995_9_gram6_run96Rows.map Grid.ofRows
private theorem box21995_9_gram6_run96_eq : (box21995_9_gram6_run64.bind (run row21995Orientation.signs 20 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690)) = box21995_9_gram6_run96 := by decide +kernel

private theorem box21995_9_gram6_run : box21995_9_gram5_left.bind (run row21995Orientation.signs 116 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690b490946071a461a4a09474b1b4a1b781b061405161b094a0b690a6909460a9407120a1b561a4a09486a2a532a8b154a1b061a05170514051a32194a0b690a6909460a2b5a1b571a461a4a094b052a532a5b174b1b4a154a1a0514051a32194a0a6909460a2b5a1b5b2a3b352a532a5b154a1b251a0514051a32121303210a3b8a2b5a1b5b283b352a532a8b1a5b154a1b251a32121303210a2b5a1b5b2838253b352a532a5b1b251a32121303210a2b5a1b5a532b251b051a321325021505310) = box21995_9_gram6_run96 :=
  run_from_eq row21995Orientation.signs 32 84 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690b490946071a461a4a09474b1b4a1b781b061405161b094a0b690a6909460a9407120a1b561a4a09486a2a532a8b154a1b061a05170514051a32194a0b690a6909460a2b5a1b571a461a4a094b052a532a5b174b1b4a154a1a0514051a32194a0a6909460a2b5a1b5b2a3b352a532a5b154a1b251a0514051a32121303210a3b8a2b5a1b5b283b352a532a8b1a5b154a1b251a32121303210a2b5a1b5b2838253b352a532a5b1b251a32121303210a2b5a1b5a532b251b051a321325021505310 box21995_9_gram6_run0_eq (run_from_eq row21995Orientation.signs 32 52 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690b490946071a461a4a09474b1b4a1b781b061405161b094a0b690a6909460a9407120a1b561a4a09486a2a532a8b154a1b061a05170514051a32194a0b690a6909460a2b5a1b571a461a4a094b052a532a5b174b1b4a154a1a0514051a32194a0a6909460a2b5a1b5b2a3b352a532a5b154a1b251a0514051a32121303210a3b8 box21995_9_gram6_run32_eq (run_from_eq row21995Orientation.signs 32 20 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690b490946071a461a4a09474b1b4a1b781b061405161b094a0b690a6909460a9407120a1b561a4a09486a2a532a8b154a1b061a05170514051a32194a0b690a690 box21995_9_gram6_run64_eq (box21995_9_gram6_run96_eq)))

def box21995_9_gram6 : Tree 12 := .close 116 0x864161b0b69084ba81baa1b886a784a7b1a4a16486b176b174b160b1b781b061a64161b0b690a690b490946071a461a4a09474b1b4a1b781b061405161b094a0b690a6909460a9407120a1b561a4a09486a2a532a8b154a1b061a05170514051a32194a0b690a6909460a2b5a1b571a461a4a094b052a532a5b174b1b4a154a1a0514051a32194a0a6909460a2b5a1b5b2a3b352a532a5b154a1b251a0514051a32121303210a3b8a2b5a1b5b283b352a532a8b1a5b154a1b251a32121303210a2b5a1b5b2838253b352a532a5b1b251a32121303210a2b5a1b5a532b251b051a321325021505310
private theorem box21995_9_gram6_checked : box21995_9_gram6.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram6_run (by decide +kernel)

private def box21995_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram5_right.bind (run row21995Orientation.signs 28 0x3210a2b5a1b52153a532a5b1a3213210a2b5a1b52153a532a5b1b251a3213210a1b52153a53232102153a3213210a2b52153b25121505310))).map Grid.toRows)
private def box21995_9_gram7_run0 : Option (Grid 12) := box21995_9_gram7_run0Rows.map Grid.ofRows
private theorem box21995_9_gram7_run0_eq : (box21995_9_gram5_right.bind (run row21995Orientation.signs 28 0x3210a2b5a1b52153a532a5b1a3213210a2b5a1b52153a532a5b1b251a3213210a1b52153a53232102153a3213210a2b52153b25121505310)) = box21995_9_gram7_run0 := by decide +kernel

private theorem box21995_9_gram7_run : box21995_9_gram5_right.bind (run row21995Orientation.signs 28 0x3210a2b5a1b52153a532a5b1a3213210a2b5a1b52153a532a5b1b251a3213210a1b52153a53232102153a3213210a2b52153b25121505310) = box21995_9_gram7_run0 :=
  box21995_9_gram7_run0_eq

private def box21995_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram7_run0 0 0 1 11 (34761775675668) false).map Grid.toRows)
private def box21995_9_gram7_left : Option (Grid 12) := box21995_9_gram7_leftRows.map Grid.ofRows
private theorem box21995_9_gram7_left_eq : splitChild? row21995Orientation.signs box21995_9_gram7_run0 0 0 1 11 (34761775675668) false = box21995_9_gram7_left := by decide +kernel

private def box21995_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram7_run0 0 0 1 11 (34761775675668) true).map Grid.toRows)
private def box21995_9_gram7_right : Option (Grid 12) := box21995_9_gram7_rightRows.map Grid.ofRows
private theorem box21995_9_gram7_right_eq : splitChild? row21995Orientation.signs box21995_9_gram7_run0 0 0 1 11 (34761775675668) true = box21995_9_gram7_right := by decide +kernel

private def box21995_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram7_left.bind (run row21995Orientation.signs 3 0xb5a2a5b1b251))).map Grid.toRows)
private def box21995_9_gram8_run0 : Option (Grid 12) := box21995_9_gram8_run0Rows.map Grid.ofRows
private theorem box21995_9_gram8_run0_eq : (box21995_9_gram7_left.bind (run row21995Orientation.signs 3 0xb5a2a5b1b251)) = box21995_9_gram8_run0 := by decide +kernel

private theorem box21995_9_gram8_run : box21995_9_gram7_left.bind (run row21995Orientation.signs 3 0xb5a2a5b1b251) = box21995_9_gram8_run0 :=
  box21995_9_gram8_run0_eq

def box21995_9_gram8 : Tree 12 := .close 3 0xb5a2a5b1b251
private theorem box21995_9_gram8_checked : box21995_9_gram8.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram8_run (by decide +kernel)

private def box21995_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram7_right.bind (run row21995Orientation.signs 32 0x10939163904363a243a290a2a392a04240b1b4a1435194a042a0a64063b992a64296a2b5a1b561a4a06492a3a342a532a5b154b140b1b4a1a351435194a042a0a690b4909460b640a640a3b84296a2b5a1b592a3a532a8b1a5b154b140b1b4a14361a351a05194a063b9a3b8a2b5a1b561a4a532a8b1a5b140b1b4a1a351a051b640a3b8a2b5a1b5a532a8b1a5b1a0b140b1b4a1a32191b061b0b690a690b310a1b8a2b5a1b5a532a5b1b251b051a051a321))).map Grid.toRows)
private def box21995_9_gram9_run0 : Option (Grid 12) := box21995_9_gram9_run0Rows.map Grid.ofRows
private theorem box21995_9_gram9_run0_eq : (box21995_9_gram7_right.bind (run row21995Orientation.signs 32 0x10939163904363a243a290a2a392a04240b1b4a1435194a042a0a64063b992a64296a2b5a1b561a4a06492a3a342a532a5b154b140b1b4a1a351435194a042a0a690b4909460b640a640a3b84296a2b5a1b592a3a532a8b1a5b154b140b1b4a14361a351a05194a063b9a3b8a2b5a1b561a4a532a8b1a5b140b1b4a1a351a051b640a3b8a2b5a1b5a532a8b1a5b1a0b140b1b4a1a32191b061b0b690a690b310a1b8a2b5a1b5a532a5b1b251b051a051a321)) = box21995_9_gram9_run0 := by decide +kernel

private def box21995_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram9_run0.bind (run row21995Orientation.signs 32 0x10939163904363a243a290a2a392a04240b1b4a1435194a042a0a64063b992a64296a2b5a1b561a4a06492a3a342a532a5b154b140b1b4a1a351435194a042a0a690b4909460b640a640a3b84296a2b5a1b592a3a532a8b1a5b154b140b1b4a14361a351a05194a063b9a3b8a2b5a1b561a4))).map Grid.toRows)
private def box21995_9_gram9_run32 : Option (Grid 12) := box21995_9_gram9_run32Rows.map Grid.ofRows
private theorem box21995_9_gram9_run32_eq : (box21995_9_gram9_run0.bind (run row21995Orientation.signs 32 0x10939163904363a243a290a2a392a04240b1b4a1435194a042a0a64063b992a64296a2b5a1b561a4a06492a3a342a532a5b154b140b1b4a1a351435194a042a0a690b4909460b640a640a3b84296a2b5a1b592a3a532a8b1a5b154b140b1b4a14361a351a05194a063b9a3b8a2b5a1b561a4)) = box21995_9_gram9_run32 := by decide +kernel

private def box21995_9_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram9_run32.bind (run row21995Orientation.signs 25 0x10939163904363a243a290a2a392a04240b1b4a1435194a042a0a64063b992a64296a2b5a1b561a4a06492a3a342a532a5b1))).map Grid.toRows)
private def box21995_9_gram9_run64 : Option (Grid 12) := box21995_9_gram9_run64Rows.map Grid.ofRows
private theorem box21995_9_gram9_run64_eq : (box21995_9_gram9_run32.bind (run row21995Orientation.signs 25 0x10939163904363a243a290a2a392a04240b1b4a1435194a042a0a64063b992a64296a2b5a1b561a4a06492a3a342a532a5b1)) = box21995_9_gram9_run64 := by decide +kernel

private theorem box21995_9_gram9_run : box21995_9_gram7_right.bind (run row21995Orientation.signs 89 0x10939163904363a243a290a2a392a04240b1b4a1435194a042a0a64063b992a64296a2b5a1b561a4a06492a3a342a532a5b154b140b1b4a1a351435194a042a0a690b4909460b640a640a3b84296a2b5a1b592a3a532a8b1a5b154b140b1b4a14361a351a05194a063b9a3b8a2b5a1b561a4a532a8b1a5b140b1b4a1a351a051b640a3b8a2b5a1b5a532a8b1a5b1a0b140b1b4a1a32191b061b0b690a690b310a1b8a2b5a1b5a532a5b1b251b051a051a321) = box21995_9_gram9_run64 :=
  run_from_eq row21995Orientation.signs 32 57 0x10939163904363a243a290a2a392a04240b1b4a1435194a042a0a64063b992a64296a2b5a1b561a4a06492a3a342a532a5b154b140b1b4a1a351435194a042a0a690b4909460b640a640a3b84296a2b5a1b592a3a532a8b1a5b154b140b1b4a14361a351a05194a063b9a3b8a2b5a1b561a4a532a8b1a5b140b1b4a1a351a051b640a3b8a2b5a1b5a532a8b1a5b1a0b140b1b4a1a32191b061b0b690a690b310a1b8a2b5a1b5a532a5b1b251b051a051a321 box21995_9_gram9_run0_eq (run_from_eq row21995Orientation.signs 32 25 0x10939163904363a243a290a2a392a04240b1b4a1435194a042a0a64063b992a64296a2b5a1b561a4a06492a3a342a532a5b154b140b1b4a1a351435194a042a0a690b4909460b640a640a3b84296a2b5a1b592a3a532a8b1a5b154b140b1b4a14361a351a05194a063b9a3b8a2b5a1b561a4 box21995_9_gram9_run32_eq (box21995_9_gram9_run64_eq))

def box21995_9_gram9 : Tree 12 := .close 89 0x10939163904363a243a290a2a392a04240b1b4a1435194a042a0a64063b992a64296a2b5a1b561a4a06492a3a342a532a5b154b140b1b4a1a351435194a042a0a690b4909460b640a640a3b84296a2b5a1b592a3a532a8b1a5b154b140b1b4a14361a351a05194a063b9a3b8a2b5a1b561a4a532a8b1a5b140b1b4a1a351a051b640a3b8a2b5a1b5a532a8b1a5b1a0b140b1b4a1a32191b061b0b690a690b310a1b8a2b5a1b5a532a5b1b251b051a051a321
private theorem box21995_9_gram9_checked : box21995_9_gram9.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram9_run (by decide +kernel)

def box21995_9_gram7 : Tree 12 := .split 28 0x3210a2b5a1b52153a532a5b1a3213210a2b5a1b52153a532a5b1b251a3213210a1b52153a53232102153a3213210a2b52153b25121505310 1 11 (34761775675668) box21995_9_gram8 box21995_9_gram9
private theorem box21995_9_gram7_checked : box21995_9_gram7.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram7_run box21995_9_gram7_left_eq box21995_9_gram7_right_eq box21995_9_gram8_checked box21995_9_gram9_checked

def box21995_9_gram5 : Tree 12 := .split 13 0xa387a2b5a8b1a5b1a1b8a8b7a1b554b1b781b751b25121303210 0 5 (185989286465910) box21995_9_gram6 box21995_9_gram7
private theorem box21995_9_gram5_checked : box21995_9_gram5.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram5_run box21995_9_gram5_left_eq box21995_9_gram5_right_eq box21995_9_gram6_checked box21995_9_gram7_checked

private theorem box21995_9_gram10_run : box21995_9_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram4_right

private def box21995_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram4_right 0 0 0 5 (185989286465910) false).map Grid.toRows)
private def box21995_9_gram10_left : Option (Grid 12) := box21995_9_gram10_leftRows.map Grid.ofRows
private theorem box21995_9_gram10_left_eq : splitChild? row21995Orientation.signs box21995_9_gram4_right 0 0 0 5 (185989286465910) false = box21995_9_gram10_left := by decide +kernel

private def box21995_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram4_right 0 0 0 5 (185989286465910) true).map Grid.toRows)
private def box21995_9_gram10_right : Option (Grid 12) := box21995_9_gram10_rightRows.map Grid.ofRows
private theorem box21995_9_gram10_right_eq : splitChild? row21995Orientation.signs box21995_9_gram4_right 0 0 0 5 (185989286465910) true = box21995_9_gram10_right := by decide +kernel

private def box21995_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram10_left.bind (run row21995Orientation.signs 15 0x71203210a8b7b781b7512130712032107153705370327385325021505310))).map Grid.toRows)
private def box21995_9_gram11_run0 : Option (Grid 12) := box21995_9_gram11_run0Rows.map Grid.ofRows
private theorem box21995_9_gram11_run0_eq : (box21995_9_gram10_left.bind (run row21995Orientation.signs 15 0x71203210a8b7b781b7512130712032107153705370327385325021505310)) = box21995_9_gram11_run0 := by decide +kernel

private theorem box21995_9_gram11_run : box21995_9_gram10_left.bind (run row21995Orientation.signs 15 0x71203210a8b7b781b7512130712032107153705370327385325021505310) = box21995_9_gram11_run0 :=
  box21995_9_gram11_run0_eq

private def box21995_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram11_run0 0 0 1 11 (57650513303178) false).map Grid.toRows)
private def box21995_9_gram11_left : Option (Grid 12) := box21995_9_gram11_leftRows.map Grid.ofRows
private theorem box21995_9_gram11_left_eq : splitChild? row21995Orientation.signs box21995_9_gram11_run0 0 0 1 11 (57650513303178) false = box21995_9_gram11_left := by decide +kernel

private def box21995_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram11_run0 0 0 1 11 (57650513303178) true).map Grid.toRows)
private def box21995_9_gram11_right : Option (Grid 12) := box21995_9_gram11_rightRows.map Grid.ofRows
private theorem box21995_9_gram11_right_eq : splitChild? row21995Orientation.signs box21995_9_gram11_run0 0 0 1 11 (57650513303178) true = box21995_9_gram11_right := by decide +kernel

private def box21995_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram11_left.bind (run row21995Orientation.signs 32 0xb094b06440b1b48194b0b490946084ba40b1b481b4a0b490946084ba84b140b1b4a0b4909460a0b18451a051405184a7a1b4a8b1a5b174b154b1b4a0b460b4a1a0514051a1b5a53254b1b4909460a2b5a3b2a5b14051b690b310b210a1b8a8b7a1b554b1b781b251b051))).map Grid.toRows)
private def box21995_9_gram12_run0 : Option (Grid 12) := box21995_9_gram12_run0Rows.map Grid.ofRows
private theorem box21995_9_gram12_run0_eq : (box21995_9_gram11_left.bind (run row21995Orientation.signs 32 0xb094b06440b1b48194b0b490946084ba40b1b481b4a0b490946084ba84b140b1b4a0b4909460a0b18451a051405184a7a1b4a8b1a5b174b154b1b4a0b460b4a1a0514051a1b5a53254b1b4909460a2b5a3b2a5b14051b690b310b210a1b8a8b7a1b554b1b781b251b051)) = box21995_9_gram12_run0 := by decide +kernel

private def box21995_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram12_run0.bind (run row21995Orientation.signs 21 0xb094b06440b1b48194b0b490946084ba40b1b481b4a0b490946084ba84b140b1b4a0b4909460a0b18451))).map Grid.toRows)
private def box21995_9_gram12_run32 : Option (Grid 12) := box21995_9_gram12_run32Rows.map Grid.ofRows
private theorem box21995_9_gram12_run32_eq : (box21995_9_gram12_run0.bind (run row21995Orientation.signs 21 0xb094b06440b1b48194b0b490946084ba40b1b481b4a0b490946084ba84b140b1b4a0b4909460a0b18451)) = box21995_9_gram12_run32 := by decide +kernel

private theorem box21995_9_gram12_run : box21995_9_gram11_left.bind (run row21995Orientation.signs 53 0xb094b06440b1b48194b0b490946084ba40b1b481b4a0b490946084ba84b140b1b4a0b4909460a0b18451a051405184a7a1b4a8b1a5b174b154b1b4a0b460b4a1a0514051a1b5a53254b1b4909460a2b5a3b2a5b14051b690b310b210a1b8a8b7a1b554b1b781b251b051) = box21995_9_gram12_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0xb094b06440b1b48194b0b490946084ba40b1b481b4a0b490946084ba84b140b1b4a0b4909460a0b18451a051405184a7a1b4a8b1a5b174b154b1b4a0b460b4a1a0514051a1b5a53254b1b4909460a2b5a3b2a5b14051b690b310b210a1b8a8b7a1b554b1b781b251b051 box21995_9_gram12_run0_eq (box21995_9_gram12_run32_eq)

def box21995_9_gram12 : Tree 12 := .close 53 0xb094b06440b1b48194b0b490946084ba40b1b481b4a0b490946084ba84b140b1b4a0b4909460a0b18451a051405184a7a1b4a8b1a5b174b154b1b4a0b460b4a1a0514051a1b5a53254b1b4909460a2b5a3b2a5b14051b690b310b210a1b8a8b7a1b554b1b781b251b051
private theorem box21995_9_gram12_checked : box21995_9_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram12_run (by decide +kernel)

private def box21995_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram11_right.bind (run row21995Orientation.signs 5 0x54b1b460b690b310b051))).map Grid.toRows)
private def box21995_9_gram13_run0 : Option (Grid 12) := box21995_9_gram13_run0Rows.map Grid.ofRows
private theorem box21995_9_gram13_run0_eq : (box21995_9_gram11_right.bind (run row21995Orientation.signs 5 0x54b1b460b690b310b051)) = box21995_9_gram13_run0 := by decide +kernel

private theorem box21995_9_gram13_run : box21995_9_gram11_right.bind (run row21995Orientation.signs 5 0x54b1b460b690b310b051) = box21995_9_gram13_run0 :=
  box21995_9_gram13_run0_eq

private def box21995_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram13_run0 0 0 0 5 (175242808594945) false).map Grid.toRows)
private def box21995_9_gram13_left : Option (Grid 12) := box21995_9_gram13_leftRows.map Grid.ofRows
private theorem box21995_9_gram13_left_eq : splitChild? row21995Orientation.signs box21995_9_gram13_run0 0 0 0 5 (175242808594945) false = box21995_9_gram13_left := by decide +kernel

private def box21995_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram13_run0 0 0 0 5 (175242808594945) true).map Grid.toRows)
private def box21995_9_gram13_right : Option (Grid 12) := box21995_9_gram13_rightRows.map Grid.ofRows
private theorem box21995_9_gram13_right_eq : splitChild? row21995Orientation.signs box21995_9_gram13_run0 0 0 0 5 (175242808594945) true = box21995_9_gram13_right := by decide +kernel

private def box21995_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram13_left.bind (run row21995Orientation.signs 32 0xb06440b1b481b490946084ba40b1b481b490946084ba84b184514051b4a0b46054b1a05140515421b4a0b46021303210a5b154b1a0514051b460a1b8a8b7a1b5a0b2a532a5b154b1a2b1b781b25140515421b690b4909460213084103210a1b8a18771538053a3b2b351b251b0514051542121505310))).map Grid.toRows)
private def box21995_9_gram14_run0 : Option (Grid 12) := box21995_9_gram14_run0Rows.map Grid.ofRows
private theorem box21995_9_gram14_run0_eq : (box21995_9_gram13_left.bind (run row21995Orientation.signs 32 0xb06440b1b481b490946084ba40b1b481b490946084ba84b184514051b4a0b46054b1a05140515421b4a0b46021303210a5b154b1a0514051b460a1b8a8b7a1b5a0b2a532a5b154b1a2b1b781b25140515421b690b4909460213084103210a1b8a18771538053a3b2b351b251b0514051542121505310)) = box21995_9_gram14_run0 := by decide +kernel

private def box21995_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram14_run0.bind (run row21995Orientation.signs 27 0xb06440b1b481b490946084ba40b1b481b490946084ba84b184514051b4a0b46054b1a05140515421b4a0b46021303210a5b154b1a051))).map Grid.toRows)
private def box21995_9_gram14_run32 : Option (Grid 12) := box21995_9_gram14_run32Rows.map Grid.ofRows
private theorem box21995_9_gram14_run32_eq : (box21995_9_gram14_run0.bind (run row21995Orientation.signs 27 0xb06440b1b481b490946084ba40b1b481b490946084ba84b184514051b4a0b46054b1a05140515421b4a0b46021303210a5b154b1a051)) = box21995_9_gram14_run32 := by decide +kernel

private theorem box21995_9_gram14_run : box21995_9_gram13_left.bind (run row21995Orientation.signs 59 0xb06440b1b481b490946084ba40b1b481b490946084ba84b184514051b4a0b46054b1a05140515421b4a0b46021303210a5b154b1a0514051b460a1b8a8b7a1b5a0b2a532a5b154b1a2b1b781b25140515421b690b4909460213084103210a1b8a18771538053a3b2b351b251b0514051542121505310) = box21995_9_gram14_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0xb06440b1b481b490946084ba40b1b481b490946084ba84b184514051b4a0b46054b1a05140515421b4a0b46021303210a5b154b1a0514051b460a1b8a8b7a1b5a0b2a532a5b154b1a2b1b781b25140515421b690b4909460213084103210a1b8a18771538053a3b2b351b251b0514051542121505310 box21995_9_gram14_run0_eq (box21995_9_gram14_run32_eq)

def box21995_9_gram14 : Tree 12 := .close 59 0xb06440b1b481b490946084ba40b1b481b490946084ba84b184514051b4a0b46054b1a05140515421b4a0b46021303210a5b154b1a0514051b460a1b8a8b7a1b5a0b2a532a5b154b1a2b1b781b25140515421b690b4909460213084103210a1b8a18771538053a3b2b351b251b0514051542121505310
private theorem box21995_9_gram14_checked : box21995_9_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram14_run (by decide +kernel)

private def box21995_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram13_right.bind (run row21995Orientation.signs 32 0xb481b46084ba40b1b481b46084ba84b140b1b4a18451b46084baa164a8b154b140b1a6b0b4a0b460a0b140b1b4a1a164a6b0a1b8a8b7a0b1b781a1b8a8b7a1b5a5327132b78161b0321073857153a3b2a0b2a2b1b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram15_run0 : Option (Grid 12) := box21995_9_gram15_run0Rows.map Grid.ofRows
private theorem box21995_9_gram15_run0_eq : (box21995_9_gram13_right.bind (run row21995Orientation.signs 32 0xb481b46084ba40b1b481b46084ba84b140b1b4a18451b46084baa164a8b154b140b1a6b0b4a0b460a0b140b1b4a1a164a6b0a1b8a8b7a0b1b781a1b8a8b7a1b5a5327132b78161b0321073857153a3b2a0b2a2b1b351b251b05121505310)) = box21995_9_gram15_run0 := by decide +kernel

private def box21995_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram15_run0.bind (run row21995Orientation.signs 15 0xb481b46084ba40b1b481b46084ba84b140b1b4a18451b46084baa164a8b1))).map Grid.toRows)
private def box21995_9_gram15_run32 : Option (Grid 12) := box21995_9_gram15_run32Rows.map Grid.ofRows
private theorem box21995_9_gram15_run32_eq : (box21995_9_gram15_run0.bind (run row21995Orientation.signs 15 0xb481b46084ba40b1b481b46084ba84b140b1b4a18451b46084baa164a8b1)) = box21995_9_gram15_run32 := by decide +kernel

private theorem box21995_9_gram15_run : box21995_9_gram13_right.bind (run row21995Orientation.signs 47 0xb481b46084ba40b1b481b46084ba84b140b1b4a18451b46084baa164a8b154b140b1a6b0b4a0b460a0b140b1b4a1a164a6b0a1b8a8b7a0b1b781a1b8a8b7a1b5a5327132b78161b0321073857153a3b2a0b2a2b1b351b251b05121505310) = box21995_9_gram15_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xb481b46084ba40b1b481b46084ba84b140b1b4a18451b46084baa164a8b154b140b1a6b0b4a0b460a0b140b1b4a1a164a6b0a1b8a8b7a0b1b781a1b8a8b7a1b5a5327132b78161b0321073857153a3b2a0b2a2b1b351b251b05121505310 box21995_9_gram15_run0_eq (box21995_9_gram15_run32_eq)

def box21995_9_gram15 : Tree 12 := .close 47 0xb481b46084ba40b1b481b46084ba84b140b1b4a18451b46084baa164a8b154b140b1a6b0b4a0b460a0b140b1b4a1a164a6b0a1b8a8b7a0b1b781a1b8a8b7a1b5a5327132b78161b0321073857153a3b2a0b2a2b1b351b251b05121505310
private theorem box21995_9_gram15_checked : box21995_9_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram15_run (by decide +kernel)

def box21995_9_gram13 : Tree 12 := .split 5 0x54b1b460b690b310b051 0 5 (175242808594945) box21995_9_gram14 box21995_9_gram15
private theorem box21995_9_gram13_checked : box21995_9_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram13_run box21995_9_gram13_left_eq box21995_9_gram13_right_eq box21995_9_gram14_checked box21995_9_gram15_checked

def box21995_9_gram11 : Tree 12 := .split 15 0x71203210a8b7b781b7512130712032107153705370327385325021505310 1 11 (57650513303178) box21995_9_gram12 box21995_9_gram13
private theorem box21995_9_gram11_checked : box21995_9_gram11.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram11_run box21995_9_gram11_left_eq box21995_9_gram11_right_eq box21995_9_gram12_checked box21995_9_gram13_checked

private def box21995_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram10_right.bind (run row21995Orientation.signs 8 0x71207032b31032102153b05121505310))).map Grid.toRows)
private def box21995_9_gram16_run0 : Option (Grid 12) := box21995_9_gram16_run0Rows.map Grid.ofRows
private theorem box21995_9_gram16_run0_eq : (box21995_9_gram10_right.bind (run row21995Orientation.signs 8 0x71207032b31032102153b05121505310)) = box21995_9_gram16_run0 := by decide +kernel

private theorem box21995_9_gram16_run : box21995_9_gram10_right.bind (run row21995Orientation.signs 8 0x71207032b31032102153b05121505310) = box21995_9_gram16_run0 :=
  box21995_9_gram16_run0_eq

private def box21995_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram16_run0 0 0 1 11 (57650513303178) false).map Grid.toRows)
private def box21995_9_gram16_left : Option (Grid 12) := box21995_9_gram16_leftRows.map Grid.ofRows
private theorem box21995_9_gram16_left_eq : splitChild? row21995Orientation.signs box21995_9_gram16_run0 0 0 1 11 (57650513303178) false = box21995_9_gram16_left := by decide +kernel

private def box21995_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram16_run0 0 0 1 11 (57650513303178) true).map Grid.toRows)
private def box21995_9_gram16_right : Option (Grid 12) := box21995_9_gram16_rightRows.map Grid.ofRows
private theorem box21995_9_gram16_right_eq : splitChild? row21995Orientation.signs box21995_9_gram16_run0 0 0 1 11 (57650513303178) true = box21995_9_gram16_right := by decide +kernel

private def box21995_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram16_left.bind (run row21995Orientation.signs 8 0xa5b1a3b8a1b8a8b7b78171b5b751b351))).map Grid.toRows)
private def box21995_9_gram17_run0 : Option (Grid 12) := box21995_9_gram17_run0Rows.map Grid.ofRows
private theorem box21995_9_gram17_run0_eq : (box21995_9_gram16_left.bind (run row21995Orientation.signs 8 0xa5b1a3b8a1b8a8b7b78171b5b751b351)) = box21995_9_gram17_run0 := by decide +kernel

private theorem box21995_9_gram17_run : box21995_9_gram16_left.bind (run row21995Orientation.signs 8 0xa5b1a3b8a1b8a8b7b78171b5b751b351) = box21995_9_gram17_run0 :=
  box21995_9_gram17_run0_eq

private def box21995_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram17_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box21995_9_gram17_left : Option (Grid 12) := box21995_9_gram17_leftRows.map Grid.ofRows
private theorem box21995_9_gram17_left_eq : splitChild? row21995Orientation.signs box21995_9_gram17_run0 0 0 0 5 (196735764336875) false = box21995_9_gram17_left := by decide +kernel

private def box21995_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram17_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box21995_9_gram17_right : Option (Grid 12) := box21995_9_gram17_rightRows.map Grid.ofRows
private theorem box21995_9_gram17_right_eq : splitChild? row21995Orientation.signs box21995_9_gram17_run0 0 0 0 5 (196735764336875) true = box21995_9_gram17_right := by decide +kernel

private def box21995_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram17_left.bind (run row21995Orientation.signs 32 0xa184a16484b1b481a690b490946084baa094a06440b1845194b0b4a0a690b4609460a64084a2a8b154b142b1a0b140b1b4a0b460a1b5a532a0b161b0b6903210a1b8a2b5a1b5a8b2a3b2a0b2a532a2b182b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram18_run0 : Option (Grid 12) := box21995_9_gram18_run0Rows.map Grid.ofRows
private theorem box21995_9_gram18_run0_eq : (box21995_9_gram17_left.bind (run row21995Orientation.signs 32 0xa184a16484b1b481a690b490946084baa094a06440b1845194b0b4a0a690b4609460a64084a2a8b154b142b1a0b140b1b4a0b460a1b5a532a0b161b0b6903210a1b8a2b5a1b5a8b2a3b2a0b2a532a2b182b1b351b251b051325021505310)) = box21995_9_gram18_run0 := by decide +kernel

private def box21995_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram18_run0.bind (run row21995Orientation.signs 15 0xa184a16484b1b481a690b490946084baa094a06440b1845194b0b4a0a690))).map Grid.toRows)
private def box21995_9_gram18_run32 : Option (Grid 12) := box21995_9_gram18_run32Rows.map Grid.ofRows
private theorem box21995_9_gram18_run32_eq : (box21995_9_gram18_run0.bind (run row21995Orientation.signs 15 0xa184a16484b1b481a690b490946084baa094a06440b1845194b0b4a0a690)) = box21995_9_gram18_run32 := by decide +kernel

private theorem box21995_9_gram18_run : box21995_9_gram17_left.bind (run row21995Orientation.signs 47 0xa184a16484b1b481a690b490946084baa094a06440b1845194b0b4a0a690b4609460a64084a2a8b154b142b1a0b140b1b4a0b460a1b5a532a0b161b0b6903210a1b8a2b5a1b5a8b2a3b2a0b2a532a2b182b1b351b251b051325021505310) = box21995_9_gram18_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xa184a16484b1b481a690b490946084baa094a06440b1845194b0b4a0a690b4609460a64084a2a8b154b142b1a0b140b1b4a0b460a1b5a532a0b161b0b6903210a1b8a2b5a1b5a8b2a3b2a0b2a532a2b182b1b351b251b051325021505310 box21995_9_gram18_run0_eq (box21995_9_gram18_run32_eq)

def box21995_9_gram18 : Tree 12 := .close 47 0xa184a16484b1b481a690b490946084baa094a06440b1845194b0b4a0a690b4609460a64084a2a8b154b142b1a0b140b1b4a0b460a1b5a532a0b161b0b6903210a1b8a2b5a1b5a8b2a3b2a0b2a532a2b182b1b351b251b051325021505310
private theorem box21995_9_gram18_checked : box21995_9_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram18_run (by decide +kernel)

private def box21995_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram17_right.bind (run row21995Orientation.signs 32 0xa09690a4a094a064a69363a2a34240b14351b4a094a09460a6403210429692a342a32153a3b254b140b14351b25143b0b4a094a0b4603210a3b8a2b5b2a32153a8b1a5b154b1a0b140b1b4a1b25163b9a3b8a1b5a532a8b1b690b3103210a1b8a2b5a1b52153a8b2a3b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram19_run0 : Option (Grid 12) := box21995_9_gram19_run0Rows.map Grid.ofRows
private theorem box21995_9_gram19_run0_eq : (box21995_9_gram17_right.bind (run row21995Orientation.signs 32 0xa09690a4a094a064a69363a2a34240b14351b4a094a09460a6403210429692a342a32153a3b254b140b14351b25143b0b4a094a0b4603210a3b8a2b5b2a32153a8b1a5b154b1a0b140b1b4a1b25163b9a3b8a1b5a532a8b1b690b3103210a1b8a2b5a1b52153a8b2a3b2a0b2b351b251b05121505310)) = box21995_9_gram19_run0 := by decide +kernel

private def box21995_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram19_run0.bind (run row21995Orientation.signs 27 0xa09690a4a094a064a69363a2a34240b14351b4a094a09460a6403210429692a342a32153a3b254b140b14351b25143b0b4a094a0b460))).map Grid.toRows)
private def box21995_9_gram19_run32 : Option (Grid 12) := box21995_9_gram19_run32Rows.map Grid.ofRows
private theorem box21995_9_gram19_run32_eq : (box21995_9_gram19_run0.bind (run row21995Orientation.signs 27 0xa09690a4a094a064a69363a2a34240b14351b4a094a09460a6403210429692a342a32153a3b254b140b14351b25143b0b4a094a0b460)) = box21995_9_gram19_run32 := by decide +kernel

private theorem box21995_9_gram19_run : box21995_9_gram17_right.bind (run row21995Orientation.signs 59 0xa09690a4a094a064a69363a2a34240b14351b4a094a09460a6403210429692a342a32153a3b254b140b14351b25143b0b4a094a0b4603210a3b8a2b5b2a32153a8b1a5b154b1a0b140b1b4a1b25163b9a3b8a1b5a532a8b1b690b3103210a1b8a2b5a1b52153a8b2a3b2a0b2b351b251b05121505310) = box21995_9_gram19_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0xa09690a4a094a064a69363a2a34240b14351b4a094a09460a6403210429692a342a32153a3b254b140b14351b25143b0b4a094a0b4603210a3b8a2b5b2a32153a8b1a5b154b1a0b140b1b4a1b25163b9a3b8a1b5a532a8b1b690b3103210a1b8a2b5a1b52153a8b2a3b2a0b2b351b251b05121505310 box21995_9_gram19_run0_eq (box21995_9_gram19_run32_eq)

def box21995_9_gram19 : Tree 12 := .close 59 0xa09690a4a094a064a69363a2a34240b14351b4a094a09460a6403210429692a342a32153a3b254b140b14351b25143b0b4a094a0b4603210a3b8a2b5b2a32153a8b1a5b154b1a0b140b1b4a1b25163b9a3b8a1b5a532a8b1b690b3103210a1b8a2b5a1b52153a8b2a3b2a0b2b351b251b05121505310
private theorem box21995_9_gram19_checked : box21995_9_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram19_run (by decide +kernel)

def box21995_9_gram17 : Tree 12 := .split 8 0xa5b1a3b8a1b8a8b7b78171b5b751b351 0 5 (196735764336875) box21995_9_gram18 box21995_9_gram19
private theorem box21995_9_gram17_checked : box21995_9_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram17_run box21995_9_gram17_left_eq box21995_9_gram17_right_eq box21995_9_gram18_checked box21995_9_gram19_checked

private def box21995_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram16_right.bind (run row21995Orientation.signs 2 0xb720b251))).map Grid.toRows)
private def box21995_9_gram20_run0 : Option (Grid 12) := box21995_9_gram20_run0Rows.map Grid.ofRows
private theorem box21995_9_gram20_run0_eq : (box21995_9_gram16_right.bind (run row21995Orientation.signs 2 0xb720b251)) = box21995_9_gram20_run0 := by decide +kernel

private theorem box21995_9_gram20_run : box21995_9_gram16_right.bind (run row21995Orientation.signs 2 0xb720b251) = box21995_9_gram20_run0 :=
  box21995_9_gram20_run0_eq

private def box21995_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram20_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box21995_9_gram20_left : Option (Grid 12) := box21995_9_gram20_leftRows.map Grid.ofRows
private theorem box21995_9_gram20_left_eq : splitChild? row21995Orientation.signs box21995_9_gram20_run0 0 0 0 5 (196735764336875) false = box21995_9_gram20_left := by decide +kernel

private def box21995_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram20_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box21995_9_gram20_right : Option (Grid 12) := box21995_9_gram20_rightRows.map Grid.ofRows
private theorem box21995_9_gram20_right_eq : splitChild? row21995Orientation.signs box21995_9_gram20_run0 0 0 0 5 (196735764336875) true = box21995_9_gram20_right := by decide +kernel

private def box21995_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram20_left.bind (run row21995Orientation.signs 12 0xb781b6907120a1b8a8b2a3b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram21_run0 : Option (Grid 12) := box21995_9_gram21_run0Rows.map Grid.ofRows
private theorem box21995_9_gram21_run0_eq : (box21995_9_gram20_left.bind (run row21995Orientation.signs 12 0xb781b6907120a1b8a8b2a3b2b351b251b051325021505310)) = box21995_9_gram21_run0 := by decide +kernel

private theorem box21995_9_gram21_run : box21995_9_gram20_left.bind (run row21995Orientation.signs 12 0xb781b6907120a1b8a8b2a3b2b351b251b051325021505310) = box21995_9_gram21_run0 :=
  box21995_9_gram21_run0_eq

private def box21995_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram21_run0 0 0 1 11 (63372697710055) false).map Grid.toRows)
private def box21995_9_gram21_left : Option (Grid 12) := box21995_9_gram21_leftRows.map Grid.ofRows
private theorem box21995_9_gram21_left_eq : splitChild? row21995Orientation.signs box21995_9_gram21_run0 0 0 1 11 (63372697710055) false = box21995_9_gram21_left := by decide +kernel

private def box21995_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram21_run0 0 0 1 11 (63372697710055) true).map Grid.toRows)
private def box21995_9_gram21_right : Option (Grid 12) := box21995_9_gram21_rightRows.map Grid.ofRows
private theorem box21995_9_gram21_right_eq : splitChild? row21995Orientation.signs box21995_9_gram21_run0 0 0 1 11 (63372697710055) true = box21995_9_gram21_right := by decide +kernel

private def box21995_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram21_left.bind (run row21995Orientation.signs 17 0xb1a4b460a1b8a8b140b1b4a0b690b460a1b8a1b5a8b2a0b2a532a2b1a0b1b251b051))).map Grid.toRows)
private def box21995_9_gram22_run0 : Option (Grid 12) := box21995_9_gram22_run0Rows.map Grid.ofRows
private theorem box21995_9_gram22_run0_eq : (box21995_9_gram21_left.bind (run row21995Orientation.signs 17 0xb1a4b460a1b8a8b140b1b4a0b690b460a1b8a1b5a8b2a0b2a532a2b1a0b1b251b051)) = box21995_9_gram22_run0 := by decide +kernel

private theorem box21995_9_gram22_run : box21995_9_gram21_left.bind (run row21995Orientation.signs 17 0xb1a4b460a1b8a8b140b1b4a0b690b460a1b8a1b5a8b2a0b2a532a2b1a0b1b251b051) = box21995_9_gram22_run0 :=
  box21995_9_gram22_run0_eq

def box21995_9_gram22 : Tree 12 := .close 17 0xb1a4b460a1b8a8b140b1b4a0b690b460a1b8a1b5a8b2a0b2a532a2b1a0b1b251b051
private theorem box21995_9_gram22_checked : box21995_9_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram22_run (by decide +kernel)

private def box21995_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram21_right.bind (run row21995Orientation.signs 32 0xb06440b1b481b69084ba9083a8b184918451b4a0b46094608475a16498b374b154b1a0b140b1a6b091b061b0b4a0b690b460b310a1b8a0b2a0b180b1b251b051))).map Grid.toRows)
private def box21995_9_gram23_run0 : Option (Grid 12) := box21995_9_gram23_run0Rows.map Grid.ofRows
private theorem box21995_9_gram23_run0_eq : (box21995_9_gram21_right.bind (run row21995Orientation.signs 32 0xb06440b1b481b69084ba9083a8b184918451b4a0b46094608475a16498b374b154b1a0b140b1a6b091b061b0b4a0b690b460b310a1b8a0b2a0b180b1b251b051)) = box21995_9_gram23_run0 := by decide +kernel

private theorem box21995_9_gram23_run : box21995_9_gram21_right.bind (run row21995Orientation.signs 32 0xb06440b1b481b69084ba9083a8b184918451b4a0b46094608475a16498b374b154b1a0b140b1a6b091b061b0b4a0b690b460b310a1b8a0b2a0b180b1b251b051) = box21995_9_gram23_run0 :=
  box21995_9_gram23_run0_eq

def box21995_9_gram23 : Tree 12 := .close 32 0xb06440b1b481b69084ba9083a8b184918451b4a0b46094608475a16498b374b154b1a0b140b1a6b091b061b0b4a0b690b460b310a1b8a0b2a0b180b1b251b051
private theorem box21995_9_gram23_checked : box21995_9_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram23_run (by decide +kernel)

def box21995_9_gram21 : Tree 12 := .split 12 0xb781b6907120a1b8a8b2a3b2b351b251b051325021505310 1 11 (63372697710055) box21995_9_gram22 box21995_9_gram23
private theorem box21995_9_gram21_checked : box21995_9_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram21_run box21995_9_gram21_left_eq box21995_9_gram21_right_eq box21995_9_gram22_checked box21995_9_gram23_checked

private def box21995_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram20_right.bind (run row21995Orientation.signs 13 0x2153b6903210a1b821538053a8b2a3b2b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram24_run0 : Option (Grid 12) := box21995_9_gram24_run0Rows.map Grid.ofRows
private theorem box21995_9_gram24_run0_eq : (box21995_9_gram20_right.bind (run row21995Orientation.signs 13 0x2153b6903210a1b821538053a8b2a3b2b351b251b05121505310)) = box21995_9_gram24_run0 := by decide +kernel

private theorem box21995_9_gram24_run : box21995_9_gram20_right.bind (run row21995Orientation.signs 13 0x2153b6903210a1b821538053a8b2a3b2b351b251b05121505310) = box21995_9_gram24_run0 :=
  box21995_9_gram24_run0_eq

private def box21995_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram24_run0 0 0 1 11 (63372697710055) false).map Grid.toRows)
private def box21995_9_gram24_left : Option (Grid 12) := box21995_9_gram24_leftRows.map Grid.ofRows
private theorem box21995_9_gram24_left_eq : splitChild? row21995Orientation.signs box21995_9_gram24_run0 0 0 1 11 (63372697710055) false = box21995_9_gram24_left := by decide +kernel

private def box21995_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram24_run0 0 0 1 11 (63372697710055) true).map Grid.toRows)
private def box21995_9_gram24_right : Option (Grid 12) := box21995_9_gram24_rightRows.map Grid.ofRows
private theorem box21995_9_gram24_right_eq : splitChild? row21995Orientation.signs box21995_9_gram24_run0 0 0 1 11 (63372697710055) true = box21995_9_gram24_right := by decide +kernel

private def box21995_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram24_left.bind (run row21995Orientation.signs 29 0x90a4a064906440b1a6b094b0b4a0b690b4909460908398b1a0b140b1a64191b061b0b4a0b460a1b8a1b598b3a8b2a0b2a532a2b1a0b1b251b051))).map Grid.toRows)
private def box21995_9_gram25_run0 : Option (Grid 12) := box21995_9_gram25_run0Rows.map Grid.ofRows
private theorem box21995_9_gram25_run0_eq : (box21995_9_gram24_left.bind (run row21995Orientation.signs 29 0x90a4a064906440b1a6b094b0b4a0b690b4909460908398b1a0b140b1a64191b061b0b4a0b460a1b8a1b598b3a8b2a0b2a532a2b1a0b1b251b051)) = box21995_9_gram25_run0 := by decide +kernel

private theorem box21995_9_gram25_run : box21995_9_gram24_left.bind (run row21995Orientation.signs 29 0x90a4a064906440b1a6b094b0b4a0b690b4909460908398b1a0b140b1a64191b061b0b4a0b460a1b8a1b598b3a8b2a0b2a532a2b1a0b1b251b051) = box21995_9_gram25_run0 :=
  box21995_9_gram25_run0_eq

def box21995_9_gram25 : Tree 12 := .close 29 0x90a4a064906440b1a6b094b0b4a0b690b4909460908398b1a0b140b1a64191b061b0b4a0b460a1b8a1b598b3a8b2a0b2a532a2b1a0b1b251b051
private theorem box21995_9_gram25_checked : box21995_9_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram25_run (by decide +kernel)

private def box21995_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram24_right.bind (run row21995Orientation.signs 29 0xa960a64060a9a09690a4a094a06440b1a6b0b4a0b690b4909460a6409083a0b140b1a6b0b4a0b460a1b898b3a8b2a0b2a0b180b1b351b251b051))).map Grid.toRows)
private def box21995_9_gram26_run0 : Option (Grid 12) := box21995_9_gram26_run0Rows.map Grid.ofRows
private theorem box21995_9_gram26_run0_eq : (box21995_9_gram24_right.bind (run row21995Orientation.signs 29 0xa960a64060a9a09690a4a094a06440b1a6b0b4a0b690b4909460a6409083a0b140b1a6b0b4a0b460a1b898b3a8b2a0b2a0b180b1b351b251b051)) = box21995_9_gram26_run0 := by decide +kernel

private theorem box21995_9_gram26_run : box21995_9_gram24_right.bind (run row21995Orientation.signs 29 0xa960a64060a9a09690a4a094a06440b1a6b0b4a0b690b4909460a6409083a0b140b1a6b0b4a0b460a1b898b3a8b2a0b2a0b180b1b351b251b051) = box21995_9_gram26_run0 :=
  box21995_9_gram26_run0_eq

def box21995_9_gram26 : Tree 12 := .close 29 0xa960a64060a9a09690a4a094a06440b1a6b0b4a0b690b4909460a6409083a0b140b1a6b0b4a0b460a1b898b3a8b2a0b2a0b180b1b351b251b051
private theorem box21995_9_gram26_checked : box21995_9_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram26_run (by decide +kernel)

def box21995_9_gram24 : Tree 12 := .split 13 0x2153b6903210a1b821538053a8b2a3b2b351b251b05121505310 1 11 (63372697710055) box21995_9_gram25 box21995_9_gram26
private theorem box21995_9_gram24_checked : box21995_9_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram24_run box21995_9_gram24_left_eq box21995_9_gram24_right_eq box21995_9_gram25_checked box21995_9_gram26_checked

def box21995_9_gram20 : Tree 12 := .split 2 0xb720b251 0 5 (196735764336875) box21995_9_gram21 box21995_9_gram24
private theorem box21995_9_gram20_checked : box21995_9_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram20_run box21995_9_gram20_left_eq box21995_9_gram20_right_eq box21995_9_gram21_checked box21995_9_gram24_checked

def box21995_9_gram16 : Tree 12 := .split 8 0x71207032b31032102153b05121505310 1 11 (57650513303178) box21995_9_gram17 box21995_9_gram20
private theorem box21995_9_gram16_checked : box21995_9_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram16_run box21995_9_gram16_left_eq box21995_9_gram16_right_eq box21995_9_gram17_checked box21995_9_gram20_checked

def box21995_9_gram10 : Tree 12 := .split 0 0x0 0 5 (185989286465910) box21995_9_gram11 box21995_9_gram16
private theorem box21995_9_gram10_checked : box21995_9_gram10.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram10_run box21995_9_gram10_left_eq box21995_9_gram10_right_eq box21995_9_gram11_checked box21995_9_gram16_checked

def box21995_9_gram4 : Tree 12 := .split 0 0x0 1 11 (46206144489423) box21995_9_gram5 box21995_9_gram10
private theorem box21995_9_gram4_checked : box21995_9_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram4_run box21995_9_gram4_left_eq box21995_9_gram4_right_eq box21995_9_gram5_checked box21995_9_gram10_checked

def box21995_9_gram2 : Tree 12 := .split 0 0x0 0 5 (164496330723980) box21995_9_gram3 box21995_9_gram4
theorem box21995_9_gram2_checked : box21995_9_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram2_run box21995_9_gram2_left_eq box21995_9_gram2_right_eq box21995_9_gram3_checked box21995_9_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
