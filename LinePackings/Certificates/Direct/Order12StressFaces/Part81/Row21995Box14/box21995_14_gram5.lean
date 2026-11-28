module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram4_left.bind (run row21995Orientation.signs 3 0xa1b8a8b2b251))).map Grid.toRows)
private def box21995_14_gram5_run0 : Option (Grid 12) := box21995_14_gram5_run0Rows.map Grid.ofRows
private theorem box21995_14_gram5_run0_eq : (box21995_14_gram4_left.bind (run row21995Orientation.signs 3 0xa1b8a8b2b251)) = box21995_14_gram5_run0 := by decide +kernel

private theorem box21995_14_gram5_run : box21995_14_gram4_left.bind (run row21995Orientation.signs 3 0xa1b8a8b2b251) = box21995_14_gram5_run0 :=
  box21995_14_gram5_run0_eq

private def box21995_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram5_run0 0 0 0 5 (187845852848703) false).map Grid.toRows)
private def box21995_14_gram5_left : Option (Grid 12) := box21995_14_gram5_leftRows.map Grid.ofRows
private theorem box21995_14_gram5_left_eq : splitChild? row21995Orientation.signs box21995_14_gram5_run0 0 0 0 5 (187845852848703) false = box21995_14_gram5_left := by decide +kernel

private def box21995_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram5_run0 0 0 0 5 (187845852848703) true).map Grid.toRows)
private def box21995_14_gram5_right : Option (Grid 12) := box21995_14_gram5_rightRows.map Grid.ofRows
private theorem box21995_14_gram5_right_eq : splitChild? row21995Orientation.signs box21995_14_gram5_run0 0 0 0 5 (187845852848703) true = box21995_14_gram5_right := by decide +kernel

private def box21995_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram5_left.bind (run row21995Orientation.signs 32 0x81baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1b251a32181baa1b8321081baa1b8a2b5a1b5a532a5b1a3212130321081baa2b5a1b5a532a5b1b251a32121303210a2b5a1b5a532a5b1a32121303210a2b5a1b5a532a5b1b251a32121303210a3b8a2b5a1b5a532a8b1a5b1b25121303210a387a2b5a1b5738521505310))).map Grid.toRows)
private def box21995_14_gram6_run0 : Option (Grid 12) := box21995_14_gram6_run0Rows.map Grid.ofRows
private theorem box21995_14_gram6_run0_eq : (box21995_14_gram5_left.bind (run row21995Orientation.signs 32 0x81baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1b251a32181baa1b8321081baa1b8a2b5a1b5a532a5b1a3212130321081baa2b5a1b5a532a5b1b251a32121303210a2b5a1b5a532a5b1a32121303210a2b5a1b5a532a5b1b251a32121303210a3b8a2b5a1b5a532a8b1a5b1b25121303210a387a2b5a1b5738521505310)) = box21995_14_gram6_run0 := by decide +kernel

private def box21995_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram6_run0.bind (run row21995Orientation.signs 32 0x81baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1b251a32181baa1b8321081baa1b8a2b5a1b5a532a5b1a3212130321081baa2b5a1b5a532a5b1b251a321))).map Grid.toRows)
private def box21995_14_gram6_run32 : Option (Grid 12) := box21995_14_gram6_run32Rows.map Grid.ofRows
private theorem box21995_14_gram6_run32_eq : (box21995_14_gram6_run0.bind (run row21995Orientation.signs 32 0x81baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1b251a32181baa1b8321081baa1b8a2b5a1b5a532a5b1a3212130321081baa2b5a1b5a532a5b1b251a321)) = box21995_14_gram6_run32 := by decide +kernel

private def box21995_14_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram6_run32.bind (run row21995Orientation.signs 9 0x81baa1b8a2b5a1b5a532a5b1a32181baa1b8))).map Grid.toRows)
private def box21995_14_gram6_run64 : Option (Grid 12) := box21995_14_gram6_run64Rows.map Grid.ofRows
private theorem box21995_14_gram6_run64_eq : (box21995_14_gram6_run32.bind (run row21995Orientation.signs 9 0x81baa1b8a2b5a1b5a532a5b1a32181baa1b8)) = box21995_14_gram6_run64 := by decide +kernel

private theorem box21995_14_gram6_run : box21995_14_gram5_left.bind (run row21995Orientation.signs 73 0x81baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1b251a32181baa1b8321081baa1b8a2b5a1b5a532a5b1a3212130321081baa2b5a1b5a532a5b1b251a32121303210a2b5a1b5a532a5b1a32121303210a2b5a1b5a532a5b1b251a32121303210a3b8a2b5a1b5a532a8b1a5b1b25121303210a387a2b5a1b5738521505310) = box21995_14_gram6_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0x81baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1b251a32181baa1b8321081baa1b8a2b5a1b5a532a5b1a3212130321081baa2b5a1b5a532a5b1b251a32121303210a2b5a1b5a532a5b1a32121303210a2b5a1b5a532a5b1b251a32121303210a3b8a2b5a1b5a532a8b1a5b1b25121303210a387a2b5a1b5738521505310 box21995_14_gram6_run0_eq (run_from_eq row21995Orientation.signs 32 9 0x81baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1b251a32181baa1b8321081baa1b8a2b5a1b5a532a5b1a3212130321081baa2b5a1b5a532a5b1b251a321 box21995_14_gram6_run32_eq (box21995_14_gram6_run64_eq))

private def box21995_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram6_run64 0 0 1 11 (39591092521220) false).map Grid.toRows)
private def box21995_14_gram6_left : Option (Grid 12) := box21995_14_gram6_leftRows.map Grid.ofRows
private theorem box21995_14_gram6_left_eq : splitChild? row21995Orientation.signs box21995_14_gram6_run64 0 0 1 11 (39591092521220) false = box21995_14_gram6_left := by decide +kernel

private def box21995_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram6_run64 0 0 1 11 (39591092521220) true).map Grid.toRows)
private def box21995_14_gram6_right : Option (Grid 12) := box21995_14_gram6_rightRows.map Grid.ofRows
private theorem box21995_14_gram6_right_eq : splitChild? row21995Orientation.signs box21995_14_gram6_run64 0 0 1 11 (39591092521220) true = box21995_14_gram6_right := by decide +kernel

private def box21995_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram6_left.bind (run row21995Orientation.signs 4 0xba52a5b1a2b1b251))).map Grid.toRows)
private def box21995_14_gram7_run0 : Option (Grid 12) := box21995_14_gram7_run0Rows.map Grid.ofRows
private theorem box21995_14_gram7_run0_eq : (box21995_14_gram6_left.bind (run row21995Orientation.signs 4 0xba52a5b1a2b1b251)) = box21995_14_gram7_run0 := by decide +kernel

private theorem box21995_14_gram7_run : box21995_14_gram6_left.bind (run row21995Orientation.signs 4 0xba52a5b1a2b1b251) = box21995_14_gram7_run0 :=
  box21995_14_gram7_run0_eq

def box21995_14_gram7 : Tree 12 := .close 4 0xba52a5b1a2b1b251
private theorem box21995_14_gram7_checked : box21995_14_gram7.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram7_run (by decide +kernel)

private def box21995_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram6_right.bind (run row21995Orientation.signs 32 0x613063b961a460a463a2a63240b1b4a1b381a051b640a640321081ba63b9a3b8a1b8a2b5a1b521b5b2a5b352a532a8b1a5b140b1b4a1b381b251a051a321b6402130321081baa1b8a2b5a1b521b5b2a5a532a5b140b1b4a1a3212130b31081baa1b8a2b5a1b5a532a5b1b251b051a321))).map Grid.toRows)
private def box21995_14_gram8_run0 : Option (Grid 12) := box21995_14_gram8_run0Rows.map Grid.ofRows
private theorem box21995_14_gram8_run0_eq : (box21995_14_gram6_right.bind (run row21995Orientation.signs 32 0x613063b961a460a463a2a63240b1b4a1b381a051b640a640321081ba63b9a3b8a1b8a2b5a1b521b5b2a5b352a532a8b1a5b140b1b4a1b381b251a051a321b6402130321081baa1b8a2b5a1b521b5b2a5a532a5b140b1b4a1a3212130b31081baa1b8a2b5a1b5a532a5b1b251b051a321)) = box21995_14_gram8_run0 := by decide +kernel

private def box21995_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram8_run0.bind (run row21995Orientation.signs 24 0x613063b961a460a463a2a63240b1b4a1b381a051b640a640321081ba63b9a3b8a1b8a2b5a1b521b5b2a5b352a532a8b1))).map Grid.toRows)
private def box21995_14_gram8_run32 : Option (Grid 12) := box21995_14_gram8_run32Rows.map Grid.ofRows
private theorem box21995_14_gram8_run32_eq : (box21995_14_gram8_run0.bind (run row21995Orientation.signs 24 0x613063b961a460a463a2a63240b1b4a1b381a051b640a640321081ba63b9a3b8a1b8a2b5a1b521b5b2a5b352a532a8b1)) = box21995_14_gram8_run32 := by decide +kernel

private theorem box21995_14_gram8_run : box21995_14_gram6_right.bind (run row21995Orientation.signs 56 0x613063b961a460a463a2a63240b1b4a1b381a051b640a640321081ba63b9a3b8a1b8a2b5a1b521b5b2a5b352a532a8b1a5b140b1b4a1b381b251a051a321b6402130321081baa1b8a2b5a1b521b5b2a5a532a5b140b1b4a1a3212130b31081baa1b8a2b5a1b5a532a5b1b251b051a321) = box21995_14_gram8_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x613063b961a460a463a2a63240b1b4a1b381a051b640a640321081ba63b9a3b8a1b8a2b5a1b521b5b2a5b352a532a8b1a5b140b1b4a1b381b251a051a321b6402130321081baa1b8a2b5a1b521b5b2a5a532a5b140b1b4a1a3212130b31081baa1b8a2b5a1b5a532a5b1b251b051a321 box21995_14_gram8_run0_eq (box21995_14_gram8_run32_eq)

def box21995_14_gram8 : Tree 12 := .close 56 0x613063b961a460a463a2a63240b1b4a1b381a051b640a640321081ba63b9a3b8a1b8a2b5a1b521b5b2a5b352a532a8b1a5b140b1b4a1b381b251a051a321b6402130321081baa1b8a2b5a1b521b5b2a5a532a5b140b1b4a1a3212130b31081baa1b8a2b5a1b5a532a5b1b251b051a321
private theorem box21995_14_gram8_checked : box21995_14_gram8.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram8_run (by decide +kernel)

def box21995_14_gram6 : Tree 12 := .split 73 0x81baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1a32181baa1b8a2b5a1b5a532a5b1b251a32181baa1b8321081baa1b8a2b5a1b5a532a5b1a3212130321081baa2b5a1b5a532a5b1b251a32121303210a2b5a1b5a532a5b1a32121303210a2b5a1b5a532a5b1b251a32121303210a3b8a2b5a1b5a532a8b1a5b1b25121303210a387a2b5a1b5738521505310 1 11 (39591092521220) box21995_14_gram7 box21995_14_gram8
private theorem box21995_14_gram6_checked : box21995_14_gram6.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram6_run box21995_14_gram6_left_eq box21995_14_gram6_right_eq box21995_14_gram7_checked box21995_14_gram8_checked

private def box21995_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram5_right.bind (run row21995Orientation.signs 29 0xa1b5a532a321a2b5a1b5a532a5b1a321a1b5a532a3213210a1b5a532a3212153a3823210a2b582532153a8b1a5b1b2513210a1b5215321505310))).map Grid.toRows)
private def box21995_14_gram9_run0 : Option (Grid 12) := box21995_14_gram9_run0Rows.map Grid.ofRows
private theorem box21995_14_gram9_run0_eq : (box21995_14_gram5_right.bind (run row21995Orientation.signs 29 0xa1b5a532a321a2b5a1b5a532a5b1a321a1b5a532a3213210a1b5a532a3212153a3823210a2b582532153a8b1a5b1b2513210a1b5215321505310)) = box21995_14_gram9_run0 := by decide +kernel

private theorem box21995_14_gram9_run : box21995_14_gram5_right.bind (run row21995Orientation.signs 29 0xa1b5a532a321a2b5a1b5a532a5b1a321a1b5a532a3213210a1b5a532a3212153a3823210a2b582532153a8b1a5b1b2513210a1b5215321505310) = box21995_14_gram9_run0 :=
  box21995_14_gram9_run0_eq

private def box21995_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram9_run0 0 0 1 11 (39591092521220) false).map Grid.toRows)
private def box21995_14_gram9_left : Option (Grid 12) := box21995_14_gram9_leftRows.map Grid.ofRows
private theorem box21995_14_gram9_left_eq : splitChild? row21995Orientation.signs box21995_14_gram9_run0 0 0 1 11 (39591092521220) false = box21995_14_gram9_left := by decide +kernel

private def box21995_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram9_run0 0 0 1 11 (39591092521220) true).map Grid.toRows)
private def box21995_14_gram9_right : Option (Grid 12) := box21995_14_gram9_rightRows.map Grid.ofRows
private theorem box21995_14_gram9_right_eq : splitChild? row21995Orientation.signs box21995_14_gram9_run0 0 0 1 11 (39591092521220) true = box21995_14_gram9_right := by decide +kernel

private def box21995_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram9_left.bind (run row21995Orientation.signs 3 0xb5a2a5b1b251))).map Grid.toRows)
private def box21995_14_gram10_run0 : Option (Grid 12) := box21995_14_gram10_run0Rows.map Grid.ofRows
private theorem box21995_14_gram10_run0_eq : (box21995_14_gram9_left.bind (run row21995Orientation.signs 3 0xb5a2a5b1b251)) = box21995_14_gram10_run0 := by decide +kernel

private theorem box21995_14_gram10_run : box21995_14_gram9_left.bind (run row21995Orientation.signs 3 0xb5a2a5b1b251) = box21995_14_gram10_run0 :=
  box21995_14_gram10_run0_eq

def box21995_14_gram10 : Tree 12 := .close 3 0xb5a2a5b1b251
private theorem box21995_14_gram10_checked : box21995_14_gram10.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram10_run (by decide +kernel)

private def box21995_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram9_right.bind (run row21995Orientation.signs 32 0x63b963a2b381b640a640321081baa3b8a1b8a2b5a1b521b5b2a560a2b352a532a8b1a5b1a0b140b1b4a1b081a351b251a0518031a6402130321081baa1b8a2b5a1b521b5b2a5a532a5b1a0b180b140b1b4a1a3512130321081baa1b8a1b521b5b2a5a532a5b1a351321081baa2b5a1b521b5b2a5a532a5b1a3513210a1b521b5b2a3a532a351a051a3b8a2b5a1b5a532a8b1a5b1a351a321b310a1b8a2b5a1b5a532a5b1b251b051a321))).map Grid.toRows)
private def box21995_14_gram11_run0 : Option (Grid 12) := box21995_14_gram11_run0Rows.map Grid.ofRows
private theorem box21995_14_gram11_run0_eq : (box21995_14_gram9_right.bind (run row21995Orientation.signs 32 0x63b963a2b381b640a640321081baa3b8a1b8a2b5a1b521b5b2a560a2b352a532a8b1a5b1a0b140b1b4a1b081a351b251a0518031a6402130321081baa1b8a2b5a1b521b5b2a5a532a5b1a0b180b140b1b4a1a3512130321081baa1b8a1b521b5b2a5a532a5b1a351321081baa2b5a1b521b5b2a5a532a5b1a3513210a1b521b5b2a3a532a351a051a3b8a2b5a1b5a532a8b1a5b1a351a321b310a1b8a2b5a1b5a532a5b1b251b051a321)) = box21995_14_gram11_run0 := by decide +kernel

private def box21995_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram11_run0.bind (run row21995Orientation.signs 32 0x63b963a2b381b640a640321081baa3b8a1b8a2b5a1b521b5b2a560a2b352a532a8b1a5b1a0b140b1b4a1b081a351b251a0518031a6402130321081baa1b8a2b5a1b521b5b2a5a532a5b1a0b180b140b1b4a1a3512130321081baa1b8a1b521b5b2a5a532a5b1a3513210))).map Grid.toRows)
private def box21995_14_gram11_run32 : Option (Grid 12) := box21995_14_gram11_run32Rows.map Grid.ofRows
private theorem box21995_14_gram11_run32_eq : (box21995_14_gram11_run0.bind (run row21995Orientation.signs 32 0x63b963a2b381b640a640321081baa3b8a1b8a2b5a1b521b5b2a560a2b352a532a8b1a5b1a0b140b1b4a1b081a351b251a0518031a6402130321081baa1b8a2b5a1b521b5b2a5a532a5b1a0b180b140b1b4a1a3512130321081baa1b8a1b521b5b2a5a532a5b1a3513210)) = box21995_14_gram11_run32 := by decide +kernel

private def box21995_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram11_run32.bind (run row21995Orientation.signs 21 0x63b963a2b381b640a640321081baa3b8a1b8a2b5a1b521b5b2a560a2b352a532a8b1a5b1a0b140b1b4a1))).map Grid.toRows)
private def box21995_14_gram11_run64 : Option (Grid 12) := box21995_14_gram11_run64Rows.map Grid.ofRows
private theorem box21995_14_gram11_run64_eq : (box21995_14_gram11_run32.bind (run row21995Orientation.signs 21 0x63b963a2b381b640a640321081baa3b8a1b8a2b5a1b521b5b2a560a2b352a532a8b1a5b1a0b140b1b4a1)) = box21995_14_gram11_run64 := by decide +kernel

private theorem box21995_14_gram11_run : box21995_14_gram9_right.bind (run row21995Orientation.signs 85 0x63b963a2b381b640a640321081baa3b8a1b8a2b5a1b521b5b2a560a2b352a532a8b1a5b1a0b140b1b4a1b081a351b251a0518031a6402130321081baa1b8a2b5a1b521b5b2a5a532a5b1a0b180b140b1b4a1a3512130321081baa1b8a1b521b5b2a5a532a5b1a351321081baa2b5a1b521b5b2a5a532a5b1a3513210a1b521b5b2a3a532a351a051a3b8a2b5a1b5a532a8b1a5b1a351a321b310a1b8a2b5a1b5a532a5b1b251b051a321) = box21995_14_gram11_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0x63b963a2b381b640a640321081baa3b8a1b8a2b5a1b521b5b2a560a2b352a532a8b1a5b1a0b140b1b4a1b081a351b251a0518031a6402130321081baa1b8a2b5a1b521b5b2a5a532a5b1a0b180b140b1b4a1a3512130321081baa1b8a1b521b5b2a5a532a5b1a351321081baa2b5a1b521b5b2a5a532a5b1a3513210a1b521b5b2a3a532a351a051a3b8a2b5a1b5a532a8b1a5b1a351a321b310a1b8a2b5a1b5a532a5b1b251b051a321 box21995_14_gram11_run0_eq (run_from_eq row21995Orientation.signs 32 21 0x63b963a2b381b640a640321081baa3b8a1b8a2b5a1b521b5b2a560a2b352a532a8b1a5b1a0b140b1b4a1b081a351b251a0518031a6402130321081baa1b8a2b5a1b521b5b2a5a532a5b1a0b180b140b1b4a1a3512130321081baa1b8a1b521b5b2a5a532a5b1a3513210 box21995_14_gram11_run32_eq (box21995_14_gram11_run64_eq))

def box21995_14_gram11 : Tree 12 := .close 85 0x63b963a2b381b640a640321081baa3b8a1b8a2b5a1b521b5b2a560a2b352a532a8b1a5b1a0b140b1b4a1b081a351b251a0518031a6402130321081baa1b8a2b5a1b521b5b2a5a532a5b1a0b180b140b1b4a1a3512130321081baa1b8a1b521b5b2a5a532a5b1a351321081baa2b5a1b521b5b2a5a532a5b1a3513210a1b521b5b2a3a532a351a051a3b8a2b5a1b5a532a8b1a5b1a351a321b310a1b8a2b5a1b5a532a5b1b251b051a321
private theorem box21995_14_gram11_checked : box21995_14_gram11.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram11_run (by decide +kernel)

def box21995_14_gram9 : Tree 12 := .split 29 0xa1b5a532a321a2b5a1b5a532a5b1a321a1b5a532a3213210a1b5a532a3212153a3823210a2b582532153a8b1a5b1b2513210a1b5215321505310 1 11 (39591092521220) box21995_14_gram10 box21995_14_gram11
private theorem box21995_14_gram9_checked : box21995_14_gram9.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram9_run box21995_14_gram9_left_eq box21995_14_gram9_right_eq box21995_14_gram10_checked box21995_14_gram11_checked

def box21995_14_gram5 : Tree 12 := .split 3 0xa1b8a8b2b251 0 5 (187845852848703) box21995_14_gram6 box21995_14_gram9
theorem box21995_14_gram5_checked : box21995_14_gram5.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram5_run box21995_14_gram5_left_eq box21995_14_gram5_right_eq box21995_14_gram6_checked box21995_14_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
