module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box14.Bounds

/-! # Gram checks for row 11987 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram2_left.bind (run row11987Orientation.signs 4 0x4270421040712170))).map Grid.toRows)
private def box11987_14_gram3_run0 : Option (Grid 12) := box11987_14_gram3_run0Rows.map Grid.ofRows
private theorem box11987_14_gram3_run0_eq : (box11987_14_gram2_left.bind (run row11987Orientation.signs 4 0x4270421040712170)) = box11987_14_gram3_run0 := by decide +kernel

private theorem box11987_14_gram3_run : box11987_14_gram2_left.bind (run row11987Orientation.signs 4 0x4270421040712170) = box11987_14_gram3_run0 :=
  box11987_14_gram3_run0_eq

private def box11987_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram3_run0 0 0 0 5 (71334599095632) false).map Grid.toRows)
private def box11987_14_gram3_left : Option (Grid 12) := box11987_14_gram3_leftRows.map Grid.ofRows
private theorem box11987_14_gram3_left_eq : splitChild? row11987Orientation.signs box11987_14_gram3_run0 0 0 0 5 (71334599095632) false = box11987_14_gram3_left := by decide +kernel

private def box11987_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram3_run0 0 0 0 5 (71334599095632) true).map Grid.toRows)
private def box11987_14_gram3_right : Option (Grid 12) := box11987_14_gram3_rightRows.map Grid.ofRows
private theorem box11987_14_gram3_right_eq : splitChild? row11987Orientation.signs box11987_14_gram3_run0 0 0 0 5 (71334599095632) true = box11987_14_gram3_right := by decide +kernel

private def box11987_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram3_left.bind (run row11987Orientation.signs 2 0x74505420))).map Grid.toRows)
private def box11987_14_gram4_run0 : Option (Grid 12) := box11987_14_gram4_run0Rows.map Grid.ofRows
private theorem box11987_14_gram4_run0_eq : (box11987_14_gram3_left.bind (run row11987Orientation.signs 2 0x74505420)) = box11987_14_gram4_run0 := by decide +kernel

private theorem box11987_14_gram4_run : box11987_14_gram3_left.bind (run row11987Orientation.signs 2 0x74505420) = box11987_14_gram4_run0 :=
  box11987_14_gram4_run0_eq

def box11987_14_gram4 : Tree 12 := .close 2 0x74505420
private theorem box11987_14_gram4_checked : box11987_14_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram4_run (by decide +kernel)

private def box11987_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram3_right.bind (run row11987Orientation.signs 2 0xa0854250))).map Grid.toRows)
private def box11987_14_gram5_run0 : Option (Grid 12) := box11987_14_gram5_run0Rows.map Grid.ofRows
private theorem box11987_14_gram5_run0_eq : (box11987_14_gram3_right.bind (run row11987Orientation.signs 2 0xa0854250)) = box11987_14_gram5_run0 := by decide +kernel

private theorem box11987_14_gram5_run : box11987_14_gram3_right.bind (run row11987Orientation.signs 2 0xa0854250) = box11987_14_gram5_run0 :=
  box11987_14_gram5_run0_eq

private def box11987_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram5_run0 0 0 0 7 (54124480686024) false).map Grid.toRows)
private def box11987_14_gram5_left : Option (Grid 12) := box11987_14_gram5_leftRows.map Grid.ofRows
private theorem box11987_14_gram5_left_eq : splitChild? row11987Orientation.signs box11987_14_gram5_run0 0 0 0 7 (54124480686024) false = box11987_14_gram5_left := by decide +kernel

private def box11987_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram5_run0 0 0 0 7 (54124480686024) true).map Grid.toRows)
private def box11987_14_gram5_right : Option (Grid 12) := box11987_14_gram5_rightRows.map Grid.ofRows
private theorem box11987_14_gram5_right_eq : splitChild? row11987Orientation.signs box11987_14_gram5_run0 0 0 0 7 (54124480686024) true = box11987_14_gram5_right := by decide +kernel

private def box11987_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram5_left.bind (run row11987Orientation.signs 7 0x54a3548343525342847054704270))).map Grid.toRows)
private def box11987_14_gram6_run0 : Option (Grid 12) := box11987_14_gram6_run0Rows.map Grid.ofRows
private theorem box11987_14_gram6_run0_eq : (box11987_14_gram5_left.bind (run row11987Orientation.signs 7 0x54a3548343525342847054704270)) = box11987_14_gram6_run0 := by decide +kernel

private theorem box11987_14_gram6_run : box11987_14_gram5_left.bind (run row11987Orientation.signs 7 0x54a3548343525342847054704270) = box11987_14_gram6_run0 :=
  box11987_14_gram6_run0_eq

def box11987_14_gram6 : Tree 12 := .close 7 0x54a3548343525342847054704270
private theorem box11987_14_gram6_checked : box11987_14_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram6_run (by decide +kernel)

private def box11987_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram5_right.bind (run row11987Orientation.signs 6 0x54808470a074607240717130))).map Grid.toRows)
private def box11987_14_gram7_run0 : Option (Grid 12) := box11987_14_gram7_run0Rows.map Grid.ofRows
private theorem box11987_14_gram7_run0_eq : (box11987_14_gram5_right.bind (run row11987Orientation.signs 6 0x54808470a074607240717130)) = box11987_14_gram7_run0 := by decide +kernel

private theorem box11987_14_gram7_run : box11987_14_gram5_right.bind (run row11987Orientation.signs 6 0x54808470a074607240717130) = box11987_14_gram7_run0 :=
  box11987_14_gram7_run0_eq

private def box11987_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram7_run0 0 0 0 5 (92612717514093) false).map Grid.toRows)
private def box11987_14_gram7_left : Option (Grid 12) := box11987_14_gram7_leftRows.map Grid.ofRows
private theorem box11987_14_gram7_left_eq : splitChild? row11987Orientation.signs box11987_14_gram7_run0 0 0 0 5 (92612717514093) false = box11987_14_gram7_left := by decide +kernel

private def box11987_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram7_run0 0 0 0 5 (92612717514093) true).map Grid.toRows)
private def box11987_14_gram7_right : Option (Grid 12) := box11987_14_gram7_rightRows.map Grid.ofRows
private theorem box11987_14_gram7_right_eq : splitChild? row11987Orientation.signs box11987_14_gram7_run0 0 0 0 5 (92612717514093) true = box11987_14_gram7_right := by decide +kernel

private def box11987_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram7_left.bind (run row11987Orientation.signs 1 0x7450))).map Grid.toRows)
private def box11987_14_gram8_run0 : Option (Grid 12) := box11987_14_gram8_run0Rows.map Grid.ofRows
private theorem box11987_14_gram8_run0_eq : (box11987_14_gram7_left.bind (run row11987Orientation.signs 1 0x7450)) = box11987_14_gram8_run0 := by decide +kernel

private theorem box11987_14_gram8_run : box11987_14_gram7_left.bind (run row11987Orientation.signs 1 0x7450) = box11987_14_gram8_run0 :=
  box11987_14_gram8_run0_eq

def box11987_14_gram8 : Tree 12 := .close 1 0x7450
private theorem box11987_14_gram8_checked : box11987_14_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram8_run (by decide +kernel)

private def box11987_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram7_right.bind (run row11987Orientation.signs 32 0xb9629271b251b9809780b17091702170b850725097407240713092b642b690b6b27687b580b59785b075b9a491a49084a174517460745074b154b054705460b24071b451b25176b064705470b17051702170b85074507250713051b7b2768475b0754075b1a4a17451745074b0547054a18360b26072407176b05470b1708170b4507450b2507250a1507130b276b075407590a451745074a954b154b054705440715470b450745054bab075407554a0b450b0a5a0755480847087505140))).map Grid.toRows)
private def box11987_14_gram9_run0 : Option (Grid 12) := box11987_14_gram9_run0Rows.map Grid.ofRows
private theorem box11987_14_gram9_run0_eq : (box11987_14_gram7_right.bind (run row11987Orientation.signs 32 0xb9629271b251b9809780b17091702170b850725097407240713092b642b690b6b27687b580b59785b075b9a491a49084a174517460745074b154b054705460b24071b451b25176b064705470b17051702170b85074507250713051b7b2768475b0754075b1a4a17451745074b0547054a18360b26072407176b05470b1708170b4507450b2507250a1507130b276b075407590a451745074a954b154b054705440715470b450745054bab075407554a0b450b0a5a0755480847087505140)) = box11987_14_gram9_run0 := by decide +kernel

private def box11987_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram9_run0.bind (run row11987Orientation.signs 32 0xb9629271b251b9809780b17091702170b850725097407240713092b642b690b6b27687b580b59785b075b9a491a49084a174517460745074b154b054705460b24071b451b25176b064705470b17051702170b85074507250713051b7b2768475b0754075b1a4a17451745074b0547054a18360b26072407176b05470b170))).map Grid.toRows)
private def box11987_14_gram9_run32 : Option (Grid 12) := box11987_14_gram9_run32Rows.map Grid.ofRows
private theorem box11987_14_gram9_run32_eq : (box11987_14_gram9_run0.bind (run row11987Orientation.signs 32 0xb9629271b251b9809780b17091702170b850725097407240713092b642b690b6b27687b580b59785b075b9a491a49084a174517460745074b154b054705460b24071b451b25176b064705470b17051702170b85074507250713051b7b2768475b0754075b1a4a17451745074b0547054a18360b26072407176b05470b170)) = box11987_14_gram9_run32 := by decide +kernel

private def box11987_14_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram9_run32.bind (run row11987Orientation.signs 31 0xb9629271b251b9809780b17091702170b850725097407240713092b642b690b6b27687b580b59785b075b9a491a49084a174517460745074b154b0547054))).map Grid.toRows)
private def box11987_14_gram9_run64 : Option (Grid 12) := box11987_14_gram9_run64Rows.map Grid.ofRows
private theorem box11987_14_gram9_run64_eq : (box11987_14_gram9_run32.bind (run row11987Orientation.signs 31 0xb9629271b251b9809780b17091702170b850725097407240713092b642b690b6b27687b580b59785b075b9a491a49084a174517460745074b154b0547054)) = box11987_14_gram9_run64 := by decide +kernel

private theorem box11987_14_gram9_run : box11987_14_gram7_right.bind (run row11987Orientation.signs 95 0xb9629271b251b9809780b17091702170b850725097407240713092b642b690b6b27687b580b59785b075b9a491a49084a174517460745074b154b054705460b24071b451b25176b064705470b17051702170b85074507250713051b7b2768475b0754075b1a4a17451745074b0547054a18360b26072407176b05470b1708170b4507450b2507250a1507130b276b075407590a451745074a954b154b054705440715470b450745054bab075407554a0b450b0a5a0755480847087505140) = box11987_14_gram9_run64 :=
  run_from_eq row11987Orientation.signs 32 63 0xb9629271b251b9809780b17091702170b850725097407240713092b642b690b6b27687b580b59785b075b9a491a49084a174517460745074b154b054705460b24071b451b25176b064705470b17051702170b85074507250713051b7b2768475b0754075b1a4a17451745074b0547054a18360b26072407176b05470b1708170b4507450b2507250a1507130b276b075407590a451745074a954b154b054705440715470b450745054bab075407554a0b450b0a5a0755480847087505140 box11987_14_gram9_run0_eq (run_from_eq row11987Orientation.signs 32 31 0xb9629271b251b9809780b17091702170b850725097407240713092b642b690b6b27687b580b59785b075b9a491a49084a174517460745074b154b054705460b24071b451b25176b064705470b17051702170b85074507250713051b7b2768475b0754075b1a4a17451745074b0547054a18360b26072407176b05470b170 box11987_14_gram9_run32_eq (box11987_14_gram9_run64_eq))

def box11987_14_gram9 : Tree 12 := .close 95 0xb9629271b251b9809780b17091702170b850725097407240713092b642b690b6b27687b580b59785b075b9a491a49084a174517460745074b154b054705460b24071b451b25176b064705470b17051702170b85074507250713051b7b2768475b0754075b1a4a17451745074b0547054a18360b26072407176b05470b1708170b4507450b2507250a1507130b276b075407590a451745074a954b154b054705440715470b450745054bab075407554a0b450b0a5a0755480847087505140
private theorem box11987_14_gram9_checked : box11987_14_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram9_run (by decide +kernel)

def box11987_14_gram7 : Tree 12 := .split 6 0x54808470a074607240717130 0 5 (92612717514093) box11987_14_gram8 box11987_14_gram9
private theorem box11987_14_gram7_checked : box11987_14_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram7_run box11987_14_gram7_left_eq box11987_14_gram7_right_eq box11987_14_gram8_checked box11987_14_gram9_checked

def box11987_14_gram5 : Tree 12 := .split 2 0xa0854250 0 7 (54124480686024) box11987_14_gram6 box11987_14_gram7
private theorem box11987_14_gram5_checked : box11987_14_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram5_run box11987_14_gram5_left_eq box11987_14_gram5_right_eq box11987_14_gram6_checked box11987_14_gram7_checked

def box11987_14_gram3 : Tree 12 := .split 4 0x4270421040712170 0 5 (71334599095632) box11987_14_gram4 box11987_14_gram5
theorem box11987_14_gram3_checked : box11987_14_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram3_run box11987_14_gram3_left_eq box11987_14_gram3_right_eq box11987_14_gram4_checked box11987_14_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
