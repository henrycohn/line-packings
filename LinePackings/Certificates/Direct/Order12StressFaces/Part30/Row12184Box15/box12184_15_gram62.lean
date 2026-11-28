module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

/-! # Gram checks for row 12184 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_15_gram62_run : box12184_15_gram61_left.bind (run row12184Orientation.signs 0 0x0) = box12184_15_gram61_left :=
  run_from_zero row12184Orientation.signs 0 box12184_15_gram61_left

private def box12184_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram61_left 0 0 0 5 (142265425513499) false).map Grid.toRows)
private def box12184_15_gram62_left : Option (Grid 12) := box12184_15_gram62_leftRows.map Grid.ofRows
private theorem box12184_15_gram62_left_eq : splitChild? row12184Orientation.signs box12184_15_gram61_left 0 0 0 5 (142265425513499) false = box12184_15_gram62_left := by decide +kernel

private def box12184_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram61_left 0 0 0 5 (142265425513499) true).map Grid.toRows)
private def box12184_15_gram62_right : Option (Grid 12) := box12184_15_gram62_rightRows.map Grid.ofRows
private theorem box12184_15_gram62_right_eq : splitChild? row12184Orientation.signs box12184_15_gram61_left 0 0 0 5 (142265425513499) true = box12184_15_gram62_right := by decide +kernel

private def box12184_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram62_left.bind (run row12184Orientation.signs 4 0x5310512021707250))).map Grid.toRows)
private def box12184_15_gram63_run0 : Option (Grid 12) := box12184_15_gram63_run0Rows.map Grid.ofRows
private theorem box12184_15_gram63_run0_eq : (box12184_15_gram62_left.bind (run row12184Orientation.signs 4 0x5310512021707250)) = box12184_15_gram63_run0 := by decide +kernel

private theorem box12184_15_gram63_run : box12184_15_gram62_left.bind (run row12184Orientation.signs 4 0x5310512021707250) = box12184_15_gram63_run0 :=
  box12184_15_gram63_run0_eq

private def box12184_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram63_run0 0 0 0 7 (143719492372233) false).map Grid.toRows)
private def box12184_15_gram63_left : Option (Grid 12) := box12184_15_gram63_leftRows.map Grid.ofRows
private theorem box12184_15_gram63_left_eq : splitChild? row12184Orientation.signs box12184_15_gram63_run0 0 0 0 7 (143719492372233) false = box12184_15_gram63_left := by decide +kernel

private def box12184_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram63_run0 0 0 0 7 (143719492372233) true).map Grid.toRows)
private def box12184_15_gram63_right : Option (Grid 12) := box12184_15_gram63_rightRows.map Grid.ofRows
private theorem box12184_15_gram63_right_eq : splitChild? row12184Orientation.signs box12184_15_gram63_run0 0 0 0 7 (143719492372233) true = box12184_15_gram63_right := by decide +kernel

private def box12184_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram63_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_15_gram64_run0 : Option (Grid 12) := box12184_15_gram64_run0Rows.map Grid.ofRows
private theorem box12184_15_gram64_run0_eq : (box12184_15_gram63_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_15_gram64_run0 := by decide +kernel

private theorem box12184_15_gram64_run : box12184_15_gram63_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_15_gram64_run0 :=
  box12184_15_gram64_run0_eq

def box12184_15_gram64 : Tree 12 := .close 2 0x70535370
private theorem box12184_15_gram64_checked : box12184_15_gram64.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram64_run (by decide +kernel)

private def box12184_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram63_right.bind (run row12184Orientation.signs 13 0x7150713051305073705351325370531032705170217072507130))).map Grid.toRows)
private def box12184_15_gram65_run0 : Option (Grid 12) := box12184_15_gram65_run0Rows.map Grid.ofRows
private theorem box12184_15_gram65_run0_eq : (box12184_15_gram63_right.bind (run row12184Orientation.signs 13 0x7150713051305073705351325370531032705170217072507130)) = box12184_15_gram65_run0 := by decide +kernel

private theorem box12184_15_gram65_run : box12184_15_gram63_right.bind (run row12184Orientation.signs 13 0x7150713051305073705351325370531032705170217072507130) = box12184_15_gram65_run0 :=
  box12184_15_gram65_run0_eq

def box12184_15_gram65 : Tree 12 := .close 13 0x7150713051305073705351325370531032705170217072507130
private theorem box12184_15_gram65_checked : box12184_15_gram65.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram65_run (by decide +kernel)

def box12184_15_gram63 : Tree 12 := .split 4 0x5310512021707250 0 7 (143719492372233) box12184_15_gram64 box12184_15_gram65
private theorem box12184_15_gram63_checked : box12184_15_gram63.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram63_run box12184_15_gram63_left_eq box12184_15_gram63_right_eq box12184_15_gram64_checked box12184_15_gram65_checked

private def box12184_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram62_right.bind (run row12184Orientation.signs 4 0xb0a5a075a0526052))).map Grid.toRows)
private def box12184_15_gram66_run0 : Option (Grid 12) := box12184_15_gram66_run0Rows.map Grid.ofRows
private theorem box12184_15_gram66_run0_eq : (box12184_15_gram62_right.bind (run row12184Orientation.signs 4 0xb0a5a075a0526052)) = box12184_15_gram66_run0 := by decide +kernel

private theorem box12184_15_gram66_run : box12184_15_gram62_right.bind (run row12184Orientation.signs 4 0xb0a5a075a0526052) = box12184_15_gram66_run0 :=
  box12184_15_gram66_run0_eq

private def box12184_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram66_run0 0 0 0 7 (143719492372233) false).map Grid.toRows)
private def box12184_15_gram66_left : Option (Grid 12) := box12184_15_gram66_leftRows.map Grid.ofRows
private theorem box12184_15_gram66_left_eq : splitChild? row12184Orientation.signs box12184_15_gram66_run0 0 0 0 7 (143719492372233) false = box12184_15_gram66_left := by decide +kernel

private def box12184_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram66_run0 0 0 0 7 (143719492372233) true).map Grid.toRows)
private def box12184_15_gram66_right : Option (Grid 12) := box12184_15_gram66_rightRows.map Grid.ofRows
private theorem box12184_15_gram66_right_eq : splitChild? row12184Orientation.signs box12184_15_gram66_run0 0 0 0 7 (143719492372233) true = box12184_15_gram66_right := by decide +kernel

private def box12184_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram66_left.bind (run row12184Orientation.signs 15 0x51b7b183817387b0b37587b353b7b3a5537053105120b075217072507130))).map Grid.toRows)
private def box12184_15_gram67_run0 : Option (Grid 12) := box12184_15_gram67_run0Rows.map Grid.ofRows
private theorem box12184_15_gram67_run0_eq : (box12184_15_gram66_left.bind (run row12184Orientation.signs 15 0x51b7b183817387b0b37587b353b7b3a5537053105120b075217072507130)) = box12184_15_gram67_run0 := by decide +kernel

private theorem box12184_15_gram67_run : box12184_15_gram66_left.bind (run row12184Orientation.signs 15 0x51b7b183817387b0b37587b353b7b3a5537053105120b075217072507130) = box12184_15_gram67_run0 :=
  box12184_15_gram67_run0_eq

private def box12184_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram67_run0 0 0 0 5 (153504330869489) false).map Grid.toRows)
private def box12184_15_gram67_left : Option (Grid 12) := box12184_15_gram67_leftRows.map Grid.ofRows
private theorem box12184_15_gram67_left_eq : splitChild? row12184Orientation.signs box12184_15_gram67_run0 0 0 0 5 (153504330869489) false = box12184_15_gram67_left := by decide +kernel

private def box12184_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram67_run0 0 0 0 5 (153504330869489) true).map Grid.toRows)
private def box12184_15_gram67_right : Option (Grid 12) := box12184_15_gram67_rightRows.map Grid.ofRows
private theorem box12184_15_gram67_right_eq : splitChild? row12184Orientation.signs box12184_15_gram67_run0 0 0 0 5 (153504330869489) true = box12184_15_gram67_right := by decide +kernel

private def box12184_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram67_left.bind (run row12184Orientation.signs 3 0x105351705130))).map Grid.toRows)
private def box12184_15_gram68_run0 : Option (Grid 12) := box12184_15_gram68_run0Rows.map Grid.ofRows
private theorem box12184_15_gram68_run0_eq : (box12184_15_gram67_left.bind (run row12184Orientation.signs 3 0x105351705130)) = box12184_15_gram68_run0 := by decide +kernel

private theorem box12184_15_gram68_run : box12184_15_gram67_left.bind (run row12184Orientation.signs 3 0x105351705130) = box12184_15_gram68_run0 :=
  box12184_15_gram68_run0_eq

def box12184_15_gram68 : Tree 12 := .close 3 0x105351705130
private theorem box12184_15_gram68_checked : box12184_15_gram68.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram68_run (by decide +kernel)

private def box12184_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram67_right.bind (run row12184Orientation.signs 6 0xb183b375b075607560525370))).map Grid.toRows)
private def box12184_15_gram69_run0 : Option (Grid 12) := box12184_15_gram69_run0Rows.map Grid.ofRows
private theorem box12184_15_gram69_run0_eq : (box12184_15_gram67_right.bind (run row12184Orientation.signs 6 0xb183b375b075607560525370)) = box12184_15_gram69_run0 := by decide +kernel

private theorem box12184_15_gram69_run : box12184_15_gram67_right.bind (run row12184Orientation.signs 6 0xb183b375b075607560525370) = box12184_15_gram69_run0 :=
  box12184_15_gram69_run0_eq

private def box12184_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram69_run0 0 0 0 7 (132722931492699) false).map Grid.toRows)
private def box12184_15_gram69_left : Option (Grid 12) := box12184_15_gram69_leftRows.map Grid.ofRows
private theorem box12184_15_gram69_left_eq : splitChild? row12184Orientation.signs box12184_15_gram69_run0 0 0 0 7 (132722931492699) false = box12184_15_gram69_left := by decide +kernel

private def box12184_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram69_run0 0 0 0 7 (132722931492699) true).map Grid.toRows)
private def box12184_15_gram69_right : Option (Grid 12) := box12184_15_gram69_rightRows.map Grid.ofRows
private theorem box12184_15_gram69_right_eq : splitChild? row12184Orientation.signs box12184_15_gram69_run0 0 0 0 7 (132722931492699) true = box12184_15_gram69_right := by decide +kernel

private def box12184_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram69_left.bind (run row12184Orientation.signs 32 0x217661a464b02170649886a78496607240a17251a8b064b084a08670a1b751b7b6a786a7a67587a3b18380736072653240a17251a8b087b0a6b0637032702170a3b7a1b751b7b3756375b175b075a075b073807360726532725187b06370537032705170217072507130))).map Grid.toRows)
private def box12184_15_gram70_run0 : Option (Grid 12) := box12184_15_gram70_run0Rows.map Grid.ofRows
private theorem box12184_15_gram70_run0_eq : (box12184_15_gram69_left.bind (run row12184Orientation.signs 32 0x217661a464b02170649886a78496607240a17251a8b064b084a08670a1b751b7b6a786a7a67587a3b18380736072653240a17251a8b087b0a6b0637032702170a3b7a1b751b7b3756375b175b075a075b073807360726532725187b06370537032705170217072507130)) = box12184_15_gram70_run0 := by decide +kernel

private def box12184_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram70_run0.bind (run row12184Orientation.signs 21 0x217661a464b02170649886a78496607240a17251a8b064b084a08670a1b751b7b6a786a7a67587a3b183))).map Grid.toRows)
private def box12184_15_gram70_run32 : Option (Grid 12) := box12184_15_gram70_run32Rows.map Grid.ofRows
private theorem box12184_15_gram70_run32_eq : (box12184_15_gram70_run0.bind (run row12184Orientation.signs 21 0x217661a464b02170649886a78496607240a17251a8b064b084a08670a1b751b7b6a786a7a67587a3b183)) = box12184_15_gram70_run32 := by decide +kernel

private theorem box12184_15_gram70_run : box12184_15_gram69_left.bind (run row12184Orientation.signs 53 0x217661a464b02170649886a78496607240a17251a8b064b084a08670a1b751b7b6a786a7a67587a3b18380736072653240a17251a8b087b0a6b0637032702170a3b7a1b751b7b3756375b175b075a075b073807360726532725187b06370537032705170217072507130) = box12184_15_gram70_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0x217661a464b02170649886a78496607240a17251a8b064b084a08670a1b751b7b6a786a7a67587a3b18380736072653240a17251a8b087b0a6b0637032702170a3b7a1b751b7b3756375b175b075a075b073807360726532725187b06370537032705170217072507130 box12184_15_gram70_run0_eq (box12184_15_gram70_run32_eq)

def box12184_15_gram70 : Tree 12 := .close 53 0x217661a464b02170649886a78496607240a17251a8b064b084a08670a1b751b7b6a786a7a67587a3b18380736072653240a17251a8b087b0a6b0637032702170a3b7a1b751b7b3756375b175b075a075b073807360726532725187b06370537032705170217072507130
private theorem box12184_15_gram70_checked : box12184_15_gram70.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram70_run (by decide +kernel)

private def box12184_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram69_right.bind (run row12184Orientation.signs 32 0x86b9b98686b9b6a786a7b986a6756375617561a48073653240b1a8b087b064b0b4a063758073653240b1b6a786a7a675637587a3b1836532a8b087b0a6b032a0a250a3b7a1b7b3756375b175b075a0756075b0738073653287b0637053703270517072507130))).map Grid.toRows)
private def box12184_15_gram71_run0 : Option (Grid 12) := box12184_15_gram71_run0Rows.map Grid.ofRows
private theorem box12184_15_gram71_run0_eq : (box12184_15_gram69_right.bind (run row12184Orientation.signs 32 0x86b9b98686b9b6a786a7b986a6756375617561a48073653240b1a8b087b064b0b4a063758073653240b1b6a786a7a675637587a3b1836532a8b087b0a6b032a0a250a3b7a1b7b3756375b175b075a0756075b0738073653287b0637053703270517072507130)) = box12184_15_gram71_run0 := by decide +kernel

private def box12184_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram71_run0.bind (run row12184Orientation.signs 19 0x86b9b98686b9b6a786a7b986a6756375617561a48073653240b1a8b087b064b0b4a063758073))).map Grid.toRows)
private def box12184_15_gram71_run32 : Option (Grid 12) := box12184_15_gram71_run32Rows.map Grid.ofRows
private theorem box12184_15_gram71_run32_eq : (box12184_15_gram71_run0.bind (run row12184Orientation.signs 19 0x86b9b98686b9b6a786a7b986a6756375617561a48073653240b1a8b087b064b0b4a063758073)) = box12184_15_gram71_run32 := by decide +kernel

private theorem box12184_15_gram71_run : box12184_15_gram69_right.bind (run row12184Orientation.signs 51 0x86b9b98686b9b6a786a7b986a6756375617561a48073653240b1a8b087b064b0b4a063758073653240b1b6a786a7a675637587a3b1836532a8b087b0a6b032a0a250a3b7a1b7b3756375b175b075a0756075b0738073653287b0637053703270517072507130) = box12184_15_gram71_run32 :=
  run_from_eq row12184Orientation.signs 32 19 0x86b9b98686b9b6a786a7b986a6756375617561a48073653240b1a8b087b064b0b4a063758073653240b1b6a786a7a675637587a3b1836532a8b087b0a6b032a0a250a3b7a1b7b3756375b175b075a0756075b0738073653287b0637053703270517072507130 box12184_15_gram71_run0_eq (box12184_15_gram71_run32_eq)

private def box12184_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram71_run32 0 0 0 5 (159123783547484) false).map Grid.toRows)
private def box12184_15_gram71_left : Option (Grid 12) := box12184_15_gram71_leftRows.map Grid.ofRows
private theorem box12184_15_gram71_left_eq : splitChild? row12184Orientation.signs box12184_15_gram71_run32 0 0 0 5 (159123783547484) false = box12184_15_gram71_left := by decide +kernel

private def box12184_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram71_run32 0 0 0 5 (159123783547484) true).map Grid.toRows)
private def box12184_15_gram71_right : Option (Grid 12) := box12184_15_gram71_rightRows.map Grid.ofRows
private theorem box12184_15_gram71_right_eq : splitChild? row12184Orientation.signs box12184_15_gram71_run32 0 0 0 5 (159123783547484) true = box12184_15_gram71_right := by decide +kernel

private def box12184_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram71_left.bind (run row12184Orientation.signs 21 0x649886a78496a675653287b086b084b064b0b4a032a0a25040b66375b075a07560726532537032707250))).map Grid.toRows)
private def box12184_15_gram72_run0 : Option (Grid 12) := box12184_15_gram72_run0Rows.map Grid.ofRows
private theorem box12184_15_gram72_run0_eq : (box12184_15_gram71_left.bind (run row12184Orientation.signs 21 0x649886a78496a675653287b086b084b064b0b4a032a0a25040b66375b075a07560726532537032707250)) = box12184_15_gram72_run0 := by decide +kernel

private theorem box12184_15_gram72_run : box12184_15_gram71_left.bind (run row12184Orientation.signs 21 0x649886a78496a675653287b086b084b064b0b4a032a0a25040b66375b075a07560726532537032707250) = box12184_15_gram72_run0 :=
  box12184_15_gram72_run0_eq

def box12184_15_gram72 : Tree 12 := .close 21 0x649886a78496a675653287b086b084b064b0b4a032a0a25040b66375b075a07560726532537032707250
private theorem box12184_15_gram72_checked : box12184_15_gram72.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram72_run (by decide +kernel)

private def box12184_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram71_right.bind (run row12184Orientation.signs 32 0xa1646172726164b0b4a06498a1b7b6a786a740b68496a67561a4b183653240b187b086b064b0b4a084a032a0a25086b96498a1b7b6a786a78496b986a675b3756375b075a07560756072653240b164b0b4a084a05370327021707250))).map Grid.toRows)
private def box12184_15_gram73_run0 : Option (Grid 12) := box12184_15_gram73_run0Rows.map Grid.ofRows
private theorem box12184_15_gram73_run0_eq : (box12184_15_gram71_right.bind (run row12184Orientation.signs 32 0xa1646172726164b0b4a06498a1b7b6a786a740b68496a67561a4b183653240b187b086b064b0b4a084a032a0a25086b96498a1b7b6a786a78496b986a675b3756375b075a07560756072653240b164b0b4a084a05370327021707250)) = box12184_15_gram73_run0 := by decide +kernel

private def box12184_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram73_run0.bind (run row12184Orientation.signs 14 0xa1646172726164b0b4a06498a1b7b6a786a740b68496a67561a4b183))).map Grid.toRows)
private def box12184_15_gram73_run32 : Option (Grid 12) := box12184_15_gram73_run32Rows.map Grid.ofRows
private theorem box12184_15_gram73_run32_eq : (box12184_15_gram73_run0.bind (run row12184Orientation.signs 14 0xa1646172726164b0b4a06498a1b7b6a786a740b68496a67561a4b183)) = box12184_15_gram73_run32 := by decide +kernel

private theorem box12184_15_gram73_run : box12184_15_gram71_right.bind (run row12184Orientation.signs 46 0xa1646172726164b0b4a06498a1b7b6a786a740b68496a67561a4b183653240b187b086b064b0b4a084a032a0a25086b96498a1b7b6a786a78496b986a675b3756375b075a07560756072653240b164b0b4a084a05370327021707250) = box12184_15_gram73_run32 :=
  run_from_eq row12184Orientation.signs 32 14 0xa1646172726164b0b4a06498a1b7b6a786a740b68496a67561a4b183653240b187b086b064b0b4a084a032a0a25086b96498a1b7b6a786a78496b986a675b3756375b075a07560756072653240b164b0b4a084a05370327021707250 box12184_15_gram73_run0_eq (box12184_15_gram73_run32_eq)

def box12184_15_gram73 : Tree 12 := .close 46 0xa1646172726164b0b4a06498a1b7b6a786a740b68496a67561a4b183653240b187b086b064b0b4a084a032a0a25086b96498a1b7b6a786a78496b986a675b3756375b075a07560756072653240b164b0b4a084a05370327021707250
private theorem box12184_15_gram73_checked : box12184_15_gram73.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram73_run (by decide +kernel)

def box12184_15_gram71 : Tree 12 := .split 51 0x86b9b98686b9b6a786a7b986a6756375617561a48073653240b1a8b087b064b0b4a063758073653240b1b6a786a7a675637587a3b1836532a8b087b0a6b032a0a250a3b7a1b7b3756375b175b075a0756075b0738073653287b0637053703270517072507130 0 5 (159123783547484) box12184_15_gram72 box12184_15_gram73
private theorem box12184_15_gram71_checked : box12184_15_gram71.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram71_run box12184_15_gram71_left_eq box12184_15_gram71_right_eq box12184_15_gram72_checked box12184_15_gram73_checked

def box12184_15_gram69 : Tree 12 := .split 6 0xb183b375b075607560525370 0 7 (132722931492699) box12184_15_gram70 box12184_15_gram71
private theorem box12184_15_gram69_checked : box12184_15_gram69.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram69_run box12184_15_gram69_left_eq box12184_15_gram69_right_eq box12184_15_gram70_checked box12184_15_gram71_checked

def box12184_15_gram67 : Tree 12 := .split 15 0x51b7b183817387b0b37587b353b7b3a5537053105120b075217072507130 0 5 (153504330869489) box12184_15_gram68 box12184_15_gram69
private theorem box12184_15_gram67_checked : box12184_15_gram67.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram67_run box12184_15_gram67_left_eq box12184_15_gram67_right_eq box12184_15_gram68_checked box12184_15_gram69_checked

private def box12184_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram66_right.bind (run row12184Orientation.signs 5 0x61306370607551707130))).map Grid.toRows)
private def box12184_15_gram74_run0 : Option (Grid 12) := box12184_15_gram74_run0Rows.map Grid.ofRows
private theorem box12184_15_gram74_run0_eq : (box12184_15_gram66_right.bind (run row12184Orientation.signs 5 0x61306370607551707130)) = box12184_15_gram74_run0 := by decide +kernel

private theorem box12184_15_gram74_run : box12184_15_gram66_right.bind (run row12184Orientation.signs 5 0x61306370607551707130) = box12184_15_gram74_run0 :=
  box12184_15_gram74_run0_eq

private def box12184_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram74_run0 0 0 0 5 (153504330869489) false).map Grid.toRows)
private def box12184_15_gram74_left : Option (Grid 12) := box12184_15_gram74_leftRows.map Grid.ofRows
private theorem box12184_15_gram74_left_eq : splitChild? row12184Orientation.signs box12184_15_gram74_run0 0 0 0 5 (153504330869489) false = box12184_15_gram74_left := by decide +kernel

private def box12184_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram74_run0 0 0 0 5 (153504330869489) true).map Grid.toRows)
private def box12184_15_gram74_right : Option (Grid 12) := box12184_15_gram74_rightRows.map Grid.ofRows
private theorem box12184_15_gram74_right_eq : splitChild? row12184Orientation.signs box12184_15_gram74_run0 0 0 0 5 (153504330869489) true = box12184_15_gram74_right := by decide +kernel

private def box12184_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram74_left.bind (run row12184Orientation.signs 32 0x86b9b6a7a6756375653240b1637587a3b183b0736532a3b7b3756375817332505310b9a8653240a187b0a6b05130a175b075b073513232a05170a250512053b7b3a5b0a5a0755370217072505310))).map Grid.toRows)
private def box12184_15_gram75_run0 : Option (Grid 12) := box12184_15_gram75_run0Rows.map Grid.ofRows
private theorem box12184_15_gram75_run0_eq : (box12184_15_gram74_left.bind (run row12184Orientation.signs 32 0x86b9b6a7a6756375653240b1637587a3b183b0736532a3b7b3756375817332505310b9a8653240a187b0a6b05130a175b075b073513232a05170a250512053b7b3a5b0a5a0755370217072505310)) = box12184_15_gram75_run0 := by decide +kernel

private def box12184_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram75_run0.bind (run row12184Orientation.signs 7 0x86b9b6a7a6756375653240b16375))).map Grid.toRows)
private def box12184_15_gram75_run32 : Option (Grid 12) := box12184_15_gram75_run32Rows.map Grid.ofRows
private theorem box12184_15_gram75_run32_eq : (box12184_15_gram75_run0.bind (run row12184Orientation.signs 7 0x86b9b6a7a6756375653240b16375)) = box12184_15_gram75_run32 := by decide +kernel

private theorem box12184_15_gram75_run : box12184_15_gram74_left.bind (run row12184Orientation.signs 39 0x86b9b6a7a6756375653240b1637587a3b183b0736532a3b7b3756375817332505310b9a8653240a187b0a6b05130a175b075b073513232a05170a250512053b7b3a5b0a5a0755370217072505310) = box12184_15_gram75_run32 :=
  run_from_eq row12184Orientation.signs 32 7 0x86b9b6a7a6756375653240b1637587a3b183b0736532a3b7b3756375817332505310b9a8653240a187b0a6b05130a175b075b073513232a05170a250512053b7b3a5b0a5a0755370217072505310 box12184_15_gram75_run0_eq (box12184_15_gram75_run32_eq)

private def box12184_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram75_run32 0 0 0 7 (154716053251767) false).map Grid.toRows)
private def box12184_15_gram75_left : Option (Grid 12) := box12184_15_gram75_leftRows.map Grid.ofRows
private theorem box12184_15_gram75_left_eq : splitChild? row12184Orientation.signs box12184_15_gram75_run32 0 0 0 7 (154716053251767) false = box12184_15_gram75_left := by decide +kernel

private def box12184_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram75_run32 0 0 0 7 (154716053251767) true).map Grid.toRows)
private def box12184_15_gram75_right : Option (Grid 12) := box12184_15_gram75_rightRows.map Grid.ofRows
private theorem box12184_15_gram75_right_eq : splitChild? row12184Orientation.signs box12184_15_gram75_run32 0 0 0 7 (154716053251767) true = box12184_15_gram75_right := by decide +kernel

private def box12184_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram75_left.bind (run row12184Orientation.signs 26 0x649886a764a78496a6756532745187b086b084b064b0b4a054a032707250325051305310b075a0756075b0735073537051707130))).map Grid.toRows)
private def box12184_15_gram76_run0 : Option (Grid 12) := box12184_15_gram76_run0Rows.map Grid.ofRows
private theorem box12184_15_gram76_run0_eq : (box12184_15_gram75_left.bind (run row12184Orientation.signs 26 0x649886a764a78496a6756532745187b086b084b064b0b4a054a032707250325051305310b075a0756075b0735073537051707130)) = box12184_15_gram76_run0 := by decide +kernel

private theorem box12184_15_gram76_run : box12184_15_gram75_left.bind (run row12184Orientation.signs 26 0x649886a764a78496a6756532745187b086b084b064b0b4a054a032707250325051305310b075a0756075b0735073537051707130) = box12184_15_gram76_run0 :=
  box12184_15_gram76_run0_eq

def box12184_15_gram76 : Tree 12 := .close 26 0x649886a764a78496a6756532745187b086b084b064b0b4a054a032707250325051305310b075a0756075b0735073537051707130
private theorem box12184_15_gram76_checked : box12184_15_gram76.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram75_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram76_run (by decide +kernel)

private def box12184_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram75_right.bind (run row12184Orientation.signs 32 0x649886a78496a6758694653287b086b084b064b0b4a032a06498b6a786a78496a6756375607580a38073a253653240b1a8b087b086b084b064b0b4a032a0531086b9b6a7b986a6756375b175b075a0756075b173b0738073a253653240b186b03270b170517072507130))).map Grid.toRows)
private def box12184_15_gram77_run0 : Option (Grid 12) := box12184_15_gram77_run0Rows.map Grid.ofRows
private theorem box12184_15_gram77_run0_eq : (box12184_15_gram75_right.bind (run row12184Orientation.signs 32 0x649886a78496a6758694653287b086b084b064b0b4a032a06498b6a786a78496a6756375607580a38073a253653240b1a8b087b086b084b064b0b4a032a0531086b9b6a7b986a6756375b175b075a0756075b173b0738073a253653240b186b03270b170517072507130)) = box12184_15_gram77_run0 := by decide +kernel

private def box12184_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram77_run0.bind (run row12184Orientation.signs 21 0x649886a78496a6758694653287b086b084b064b0b4a032a06498b6a786a78496a6756375607580a38073))).map Grid.toRows)
private def box12184_15_gram77_run32 : Option (Grid 12) := box12184_15_gram77_run32Rows.map Grid.ofRows
private theorem box12184_15_gram77_run32_eq : (box12184_15_gram77_run0.bind (run row12184Orientation.signs 21 0x649886a78496a6758694653287b086b084b064b0b4a032a06498b6a786a78496a6756375607580a38073)) = box12184_15_gram77_run32 := by decide +kernel

private theorem box12184_15_gram77_run : box12184_15_gram75_right.bind (run row12184Orientation.signs 53 0x649886a78496a6758694653287b086b084b064b0b4a032a06498b6a786a78496a6756375607580a38073a253653240b1a8b087b086b084b064b0b4a032a0531086b9b6a7b986a6756375b175b075a0756075b173b0738073a253653240b186b03270b170517072507130) = box12184_15_gram77_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0x649886a78496a6758694653287b086b084b064b0b4a032a06498b6a786a78496a6756375607580a38073a253653240b1a8b087b086b084b064b0b4a032a0531086b9b6a7b986a6756375b175b075a0756075b173b0738073a253653240b186b03270b170517072507130 box12184_15_gram77_run0_eq (box12184_15_gram77_run32_eq)

def box12184_15_gram77 : Tree 12 := .close 53 0x649886a78496a6758694653287b086b084b064b0b4a032a06498b6a786a78496a6756375607580a38073a253653240b1a8b087b086b084b064b0b4a032a0531086b9b6a7b986a6756375b175b075a0756075b173b0738073a253653240b186b03270b170517072507130
private theorem box12184_15_gram77_checked : box12184_15_gram77.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram75_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram77_run (by decide +kernel)

def box12184_15_gram75 : Tree 12 := .split 39 0x86b9b6a7a6756375653240b1637587a3b183b0736532a3b7b3756375817332505310b9a8653240a187b0a6b05130a175b075b073513232a05170a250512053b7b3a5b0a5a0755370217072505310 0 7 (154716053251767) box12184_15_gram76 box12184_15_gram77
private theorem box12184_15_gram75_checked : box12184_15_gram75.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram74_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram75_run box12184_15_gram75_left_eq box12184_15_gram75_right_eq box12184_15_gram76_checked box12184_15_gram77_checked

private def box12184_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram74_right.bind (run row12184Orientation.signs 20 0xa6b0b130513086b953b7b375b075b3a032a05370b3605360a2506520b0a56375a0756075a0526052))).map Grid.toRows)
private def box12184_15_gram78_run0 : Option (Grid 12) := box12184_15_gram78_run0Rows.map Grid.ofRows
private theorem box12184_15_gram78_run0_eq : (box12184_15_gram74_right.bind (run row12184Orientation.signs 20 0xa6b0b130513086b953b7b375b075b3a032a05370b3605360a2506520b0a56375a0756075a0526052)) = box12184_15_gram78_run0 := by decide +kernel

private theorem box12184_15_gram78_run : box12184_15_gram74_right.bind (run row12184Orientation.signs 20 0xa6b0b130513086b953b7b375b075b3a032a05370b3605360a2506520b0a56375a0756075a0526052) = box12184_15_gram78_run0 :=
  box12184_15_gram78_run0_eq

private def box12184_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram78_run0 0 0 0 7 (154716053251767) false).map Grid.toRows)
private def box12184_15_gram78_left : Option (Grid 12) := box12184_15_gram78_leftRows.map Grid.ofRows
private theorem box12184_15_gram78_left_eq : splitChild? row12184Orientation.signs box12184_15_gram78_run0 0 0 0 7 (154716053251767) false = box12184_15_gram78_left := by decide +kernel

private def box12184_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram78_run0 0 0 0 7 (154716053251767) true).map Grid.toRows)
private def box12184_15_gram78_right : Option (Grid 12) := box12184_15_gram78_rightRows.map Grid.ofRows
private theorem box12184_15_gram78_right_eq : splitChild? row12184Orientation.signs box12184_15_gram78_run0 0 0 0 7 (154716053251767) true = box12184_15_gram78_right := by decide +kernel

private def box12184_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram78_left.bind (run row12184Orientation.signs 32 0x63759062653240b1a8b092b690b6b98686b0b4a0b2a032a086b9b6a7b986a6756375b18381738073a253653240b140a187b086b032a0b170a250a3b7a1b7b6a7a675b3756375b075a075b073653263705370b1707130))).map Grid.toRows)
private def box12184_15_gram79_run0 : Option (Grid 12) := box12184_15_gram79_run0Rows.map Grid.ofRows
private theorem box12184_15_gram79_run0_eq : (box12184_15_gram78_left.bind (run row12184Orientation.signs 32 0x63759062653240b1a8b092b690b6b98686b0b4a0b2a032a086b9b6a7b986a6756375b18381738073a253653240b140a187b086b032a0b170a250a3b7a1b7b6a7a675b3756375b075a075b073653263705370b1707130)) = box12184_15_gram79_run0 := by decide +kernel

private def box12184_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram79_run0.bind (run row12184Orientation.signs 11 0x63759062653240b1a8b092b690b6b98686b0b4a0b2a0))).map Grid.toRows)
private def box12184_15_gram79_run32 : Option (Grid 12) := box12184_15_gram79_run32Rows.map Grid.ofRows
private theorem box12184_15_gram79_run32_eq : (box12184_15_gram79_run0.bind (run row12184Orientation.signs 11 0x63759062653240b1a8b092b690b6b98686b0b4a0b2a0)) = box12184_15_gram79_run32 := by decide +kernel

private theorem box12184_15_gram79_run : box12184_15_gram78_left.bind (run row12184Orientation.signs 43 0x63759062653240b1a8b092b690b6b98686b0b4a0b2a032a086b9b6a7b986a6756375b18381738073a253653240b140a187b086b032a0b170a250a3b7a1b7b6a7a675b3756375b075a075b073653263705370b1707130) = box12184_15_gram79_run32 :=
  run_from_eq row12184Orientation.signs 32 11 0x63759062653240b1a8b092b690b6b98686b0b4a0b2a032a086b9b6a7b986a6756375b18381738073a253653240b140a187b086b032a0b170a250a3b7a1b7b6a7a675b3756375b075a075b073653263705370b1707130 box12184_15_gram79_run0_eq (box12184_15_gram79_run32_eq)

private def box12184_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram79_run32 0 0 0 5 (159123783547484) false).map Grid.toRows)
private def box12184_15_gram79_left : Option (Grid 12) := box12184_15_gram79_leftRows.map Grid.ofRows
private theorem box12184_15_gram79_left_eq : splitChild? row12184Orientation.signs box12184_15_gram79_run32 0 0 0 5 (159123783547484) false = box12184_15_gram79_left := by decide +kernel

private def box12184_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram79_run32 0 0 0 5 (159123783547484) true).map Grid.toRows)
private def box12184_15_gram79_right : Option (Grid 12) := box12184_15_gram79_rightRows.map Grid.ofRows
private theorem box12184_15_gram79_right_eq : splitChild? row12184Orientation.signs box12184_15_gram79_run32 0 0 0 5 (159123783547484) true = box12184_15_gram79_right := by decide +kernel

private def box12184_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram79_left.bind (run row12184Orientation.signs 32 0x61a4a1838173a8b064b0b4a06498b6a786a78496a675617560758073653240b187b086b064b0b4a084a032a0a25086b9a3b7b6a7a675b3756375b175b075a0756072653240b1b4a032a0b980537032705170a2507250))).map Grid.toRows)
private def box12184_15_gram80_run0 : Option (Grid 12) := box12184_15_gram80_run0Rows.map Grid.ofRows
private theorem box12184_15_gram80_run0_eq : (box12184_15_gram79_left.bind (run row12184Orientation.signs 32 0x61a4a1838173a8b064b0b4a06498b6a786a78496a675617560758073653240b187b086b064b0b4a084a032a0a25086b9a3b7b6a7a675b3756375b175b075a0756072653240b1b4a032a0b980537032705170a2507250)) = box12184_15_gram80_run0 := by decide +kernel

private def box12184_15_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram80_run0.bind (run row12184Orientation.signs 11 0x61a4a1838173a8b064b0b4a06498b6a786a78496a675))).map Grid.toRows)
private def box12184_15_gram80_run32 : Option (Grid 12) := box12184_15_gram80_run32Rows.map Grid.ofRows
private theorem box12184_15_gram80_run32_eq : (box12184_15_gram80_run0.bind (run row12184Orientation.signs 11 0x61a4a1838173a8b064b0b4a06498b6a786a78496a675)) = box12184_15_gram80_run32 := by decide +kernel

private theorem box12184_15_gram80_run : box12184_15_gram79_left.bind (run row12184Orientation.signs 43 0x61a4a1838173a8b064b0b4a06498b6a786a78496a675617560758073653240b187b086b064b0b4a084a032a0a25086b9a3b7b6a7a675b3756375b175b075a0756072653240b1b4a032a0b980537032705170a2507250) = box12184_15_gram80_run32 :=
  run_from_eq row12184Orientation.signs 32 11 0x61a4a1838173a8b064b0b4a06498b6a786a78496a675617560758073653240b187b086b064b0b4a084a032a0a25086b9a3b7b6a7a675b3756375b175b075a0756072653240b1b4a032a0b980537032705170a2507250 box12184_15_gram80_run0_eq (box12184_15_gram80_run32_eq)

def box12184_15_gram80 : Tree 12 := .close 43 0x61a4a1838173a8b064b0b4a06498b6a786a78496a675617560758073653240b187b086b064b0b4a084a032a0a25086b9a3b7b6a7a675b3756375b175b075a0756072653240b1b4a032a0b980537032705170a2507250
private theorem box12184_15_gram80_checked : box12184_15_gram80.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram80_run (by decide +kernel)

private def box12184_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram79_right.bind (run row12184Orientation.signs 32 0x65416521542154a042a06150215051204210649840b68496217661a4869440b186b064b0b4a084a06498b6a78496a675b1836052653240b1a8b086b064b0b4a084a032a0a250a13086b9b6a7a675b3756375b075a07560756052653240b1b4a0b9805370327051707250))).map Grid.toRows)
private def box12184_15_gram81_run0 : Option (Grid 12) := box12184_15_gram81_run0Rows.map Grid.ofRows
private theorem box12184_15_gram81_run0_eq : (box12184_15_gram79_right.bind (run row12184Orientation.signs 32 0x65416521542154a042a06150215051204210649840b68496217661a4869440b186b064b0b4a084a06498b6a78496a675b1836052653240b1a8b086b064b0b4a084a032a0a250a13086b9b6a7a675b3756375b075a07560756052653240b1b4a0b9805370327051707250)) = box12184_15_gram81_run0 := by decide +kernel

private def box12184_15_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram81_run0.bind (run row12184Orientation.signs 21 0x65416521542154a042a06150215051204210649840b68496217661a4869440b186b064b0b4a084a06498))).map Grid.toRows)
private def box12184_15_gram81_run32 : Option (Grid 12) := box12184_15_gram81_run32Rows.map Grid.ofRows
private theorem box12184_15_gram81_run32_eq : (box12184_15_gram81_run0.bind (run row12184Orientation.signs 21 0x65416521542154a042a06150215051204210649840b68496217661a4869440b186b064b0b4a084a06498)) = box12184_15_gram81_run32 := by decide +kernel

private theorem box12184_15_gram81_run : box12184_15_gram79_right.bind (run row12184Orientation.signs 53 0x65416521542154a042a06150215051204210649840b68496217661a4869440b186b064b0b4a084a06498b6a78496a675b1836052653240b1a8b086b064b0b4a084a032a0a250a13086b9b6a7a675b3756375b075a07560756052653240b1b4a0b9805370327051707250) = box12184_15_gram81_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0x65416521542154a042a06150215051204210649840b68496217661a4869440b186b064b0b4a084a06498b6a78496a675b1836052653240b1a8b086b064b0b4a084a032a0a250a13086b9b6a7a675b3756375b075a07560756052653240b1b4a0b9805370327051707250 box12184_15_gram81_run0_eq (box12184_15_gram81_run32_eq)

def box12184_15_gram81 : Tree 12 := .close 53 0x65416521542154a042a06150215051204210649840b68496217661a4869440b186b064b0b4a084a06498b6a78496a675b1836052653240b1a8b086b064b0b4a084a032a0a250a13086b9b6a7a675b3756375b075a07560756052653240b1b4a0b9805370327051707250
private theorem box12184_15_gram81_checked : box12184_15_gram81.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram81_run (by decide +kernel)

def box12184_15_gram79 : Tree 12 := .split 43 0x63759062653240b1a8b092b690b6b98686b0b4a0b2a032a086b9b6a7b986a6756375b18381738073a253653240b140a187b086b032a0b170a250a3b7a1b7b6a7a675b3756375b075a075b073653263705370b1707130 0 5 (159123783547484) box12184_15_gram80 box12184_15_gram81
private theorem box12184_15_gram79_checked : box12184_15_gram79.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram78_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram79_run box12184_15_gram79_left_eq box12184_15_gram79_right_eq box12184_15_gram80_checked box12184_15_gram81_checked

private def box12184_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram78_right.bind (run row12184Orientation.signs 32 0xb19691a491b0b980a98090b690a4b980a98090b6a8b0b980b6a790b6b986a67580a3b0739062653240b1a8b086b0b17086b9a3b7b6a792b6b986a675b375637580a3653240a1a8b086b0b2a032a06370a250a1305310a3b7b6a7a6756375b075a0756075b0736532637032706170517072507130))).map Grid.toRows)
private def box12184_15_gram82_run0 : Option (Grid 12) := box12184_15_gram82_run0Rows.map Grid.ofRows
private theorem box12184_15_gram82_run0_eq : (box12184_15_gram78_right.bind (run row12184Orientation.signs 32 0xb19691a491b0b980a98090b690a4b980a98090b6a8b0b980b6a790b6b986a67580a3b0739062653240b1a8b086b0b17086b9a3b7b6a792b6b986a675b375637580a3653240a1a8b086b0b2a032a06370a250a1305310a3b7b6a7a6756375b075a0756075b0736532637032706170517072507130)) = box12184_15_gram82_run0 := by decide +kernel

private def box12184_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram82_run0.bind (run row12184Orientation.signs 26 0xb19691a491b0b980a98090b690a4b980a98090b6a8b0b980b6a790b6b986a67580a3b0739062653240b1a8b086b0b17086b9a3b7))).map Grid.toRows)
private def box12184_15_gram82_run32 : Option (Grid 12) := box12184_15_gram82_run32Rows.map Grid.ofRows
private theorem box12184_15_gram82_run32_eq : (box12184_15_gram82_run0.bind (run row12184Orientation.signs 26 0xb19691a491b0b980a98090b690a4b980a98090b6a8b0b980b6a790b6b986a67580a3b0739062653240b1a8b086b0b17086b9a3b7)) = box12184_15_gram82_run32 := by decide +kernel

private theorem box12184_15_gram82_run : box12184_15_gram78_right.bind (run row12184Orientation.signs 58 0xb19691a491b0b980a98090b690a4b980a98090b6a8b0b980b6a790b6b986a67580a3b0739062653240b1a8b086b0b17086b9a3b7b6a792b6b986a675b375637580a3653240a1a8b086b0b2a032a06370a250a1305310a3b7b6a7a6756375b075a0756075b0736532637032706170517072507130) = box12184_15_gram82_run32 :=
  run_from_eq row12184Orientation.signs 32 26 0xb19691a491b0b980a98090b690a4b980a98090b6a8b0b980b6a790b6b986a67580a3b0739062653240b1a8b086b0b17086b9a3b7b6a792b6b986a675b375637580a3653240a1a8b086b0b2a032a06370a250a1305310a3b7b6a7a6756375b075a0756075b0736532637032706170517072507130 box12184_15_gram82_run0_eq (box12184_15_gram82_run32_eq)

def box12184_15_gram82 : Tree 12 := .close 58 0xb19691a491b0b980a98090b690a4b980a98090b6a8b0b980b6a790b6b986a67580a3b0739062653240b1a8b086b0b17086b9a3b7b6a792b6b986a675b375637580a3653240a1a8b086b0b2a032a06370a250a1305310a3b7b6a7a6756375b075a0756075b0736532637032706170517072507130
private theorem box12184_15_gram82_checked : box12184_15_gram82.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram82_run (by decide +kernel)

def box12184_15_gram78 : Tree 12 := .split 20 0xa6b0b130513086b953b7b375b075b3a032a05370b3605360a2506520b0a56375a0756075a0526052 0 7 (154716053251767) box12184_15_gram79 box12184_15_gram82
private theorem box12184_15_gram78_checked : box12184_15_gram78.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram78_run box12184_15_gram78_left_eq box12184_15_gram78_right_eq box12184_15_gram79_checked box12184_15_gram82_checked

def box12184_15_gram74 : Tree 12 := .split 5 0x61306370607551707130 0 5 (153504330869489) box12184_15_gram75 box12184_15_gram78
private theorem box12184_15_gram74_checked : box12184_15_gram74.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram74_run box12184_15_gram74_left_eq box12184_15_gram74_right_eq box12184_15_gram75_checked box12184_15_gram78_checked

def box12184_15_gram66 : Tree 12 := .split 4 0xb0a5a075a0526052 0 7 (143719492372233) box12184_15_gram67 box12184_15_gram74
private theorem box12184_15_gram66_checked : box12184_15_gram66.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram66_run box12184_15_gram66_left_eq box12184_15_gram66_right_eq box12184_15_gram67_checked box12184_15_gram74_checked

def box12184_15_gram62 : Tree 12 := .split 0 0x0 0 5 (142265425513499) box12184_15_gram63 box12184_15_gram66
theorem box12184_15_gram62_checked : box12184_15_gram62.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram62_run box12184_15_gram62_left_eq box12184_15_gram62_right_eq box12184_15_gram63_checked box12184_15_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
