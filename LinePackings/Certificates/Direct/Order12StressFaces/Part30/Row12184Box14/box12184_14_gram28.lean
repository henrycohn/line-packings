module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds

/-! # Gram checks for row 12184 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram27_left.bind (run row12184Orientation.signs 2 0xb0a5a075))).map Grid.toRows)
private def box12184_14_gram28_run0 : Option (Grid 12) := box12184_14_gram28_run0Rows.map Grid.ofRows
private theorem box12184_14_gram28_run0_eq : (box12184_14_gram27_left.bind (run row12184Orientation.signs 2 0xb0a5a075)) = box12184_14_gram28_run0 := by decide +kernel

private theorem box12184_14_gram28_run : box12184_14_gram27_left.bind (run row12184Orientation.signs 2 0xb0a5a075) = box12184_14_gram28_run0 :=
  box12184_14_gram28_run0_eq

private def box12184_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram28_run0 0 0 0 7 (98946982422611) false).map Grid.toRows)
private def box12184_14_gram28_left : Option (Grid 12) := box12184_14_gram28_leftRows.map Grid.ofRows
private theorem box12184_14_gram28_left_eq : splitChild? row12184Orientation.signs box12184_14_gram28_run0 0 0 0 7 (98946982422611) false = box12184_14_gram28_left := by decide +kernel

private def box12184_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram28_run0 0 0 0 7 (98946982422611) true).map Grid.toRows)
private def box12184_14_gram28_right : Option (Grid 12) := box12184_14_gram28_rightRows.map Grid.ofRows
private theorem box12184_14_gram28_right_eq : splitChild? row12184Orientation.signs box12184_14_gram28_run0 0 0 0 7 (98946982422611) true = box12184_14_gram28_right := by decide +kernel

private def box12184_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram28_left.bind (run row12184Orientation.signs 10 0x8750873085b77083807387b0873080b7b0758730))).map Grid.toRows)
private def box12184_14_gram29_run0 : Option (Grid 12) := box12184_14_gram29_run0Rows.map Grid.ofRows
private theorem box12184_14_gram29_run0_eq : (box12184_14_gram28_left.bind (run row12184Orientation.signs 10 0x8750873085b77083807387b0873080b7b0758730)) = box12184_14_gram29_run0 := by decide +kernel

private theorem box12184_14_gram29_run : box12184_14_gram28_left.bind (run row12184Orientation.signs 10 0x8750873085b77083807387b0873080b7b0758730) = box12184_14_gram29_run0 :=
  box12184_14_gram29_run0_eq

def box12184_14_gram29 : Tree 12 := .close 10 0x8750873085b77083807387b0873080b7b0758730
private theorem box12184_14_gram29_checked : box12184_14_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram29_run (by decide +kernel)

private def box12184_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram28_right.bind (run row12184Orientation.signs 19 0x817387b0b3a5b1a5a175b075537051705320612051203210b0a5a07543713270217072507130))).map Grid.toRows)
private def box12184_14_gram30_run0 : Option (Grid 12) := box12184_14_gram30_run0Rows.map Grid.ofRows
private theorem box12184_14_gram30_run0_eq : (box12184_14_gram28_right.bind (run row12184Orientation.signs 19 0x817387b0b3a5b1a5a175b075537051705320612051203210b0a5a07543713270217072507130)) = box12184_14_gram30_run0 := by decide +kernel

private theorem box12184_14_gram30_run : box12184_14_gram28_right.bind (run row12184Orientation.signs 19 0x817387b0b3a5b1a5a175b075537051705320612051203210b0a5a07543713270217072507130) = box12184_14_gram30_run0 :=
  box12184_14_gram30_run0_eq

private def box12184_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram30_run0 0 0 0 5 (175476098089294) false).map Grid.toRows)
private def box12184_14_gram30_left : Option (Grid 12) := box12184_14_gram30_leftRows.map Grid.ofRows
private theorem box12184_14_gram30_left_eq : splitChild? row12184Orientation.signs box12184_14_gram30_run0 0 0 0 5 (175476098089294) false = box12184_14_gram30_left := by decide +kernel

private def box12184_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram30_run0 0 0 0 5 (175476098089294) true).map Grid.toRows)
private def box12184_14_gram30_right : Option (Grid 12) := box12184_14_gram30_rightRows.map Grid.ofRows
private theorem box12184_14_gram30_right_eq : splitChild? row12184Orientation.signs box12184_14_gram30_run0 0 0 0 5 (175476098089294) true = box12184_14_gram30_right := by decide +kernel

private def box12184_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram30_left.bind (run row12184Orientation.signs 32 0x61b460b461a454a36072a6714351725164b02170a8b785b7a67540b154a17251617021708730a1b751b7b18380736072725187b0b375b175b0755370517021707250))).map Grid.toRows)
private def box12184_14_gram31_run0 : Option (Grid 12) := box12184_14_gram31_run0Rows.map Grid.ofRows
private theorem box12184_14_gram31_run0_eq : (box12184_14_gram30_left.bind (run row12184Orientation.signs 32 0x61b460b461a454a36072a6714351725164b02170a8b785b7a67540b154a17251617021708730a1b751b7b18380736072725187b0b375b175b0755370517021707250)) = box12184_14_gram31_run0 := by decide +kernel

private def box12184_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram31_run0.bind (run row12184Orientation.signs 1 0x61b4))).map Grid.toRows)
private def box12184_14_gram31_run32 : Option (Grid 12) := box12184_14_gram31_run32Rows.map Grid.ofRows
private theorem box12184_14_gram31_run32_eq : (box12184_14_gram31_run0.bind (run row12184Orientation.signs 1 0x61b4)) = box12184_14_gram31_run32 := by decide +kernel

private theorem box12184_14_gram31_run : box12184_14_gram30_left.bind (run row12184Orientation.signs 33 0x61b460b461a454a36072a6714351725164b02170a8b785b7a67540b154a17251617021708730a1b751b7b18380736072725187b0b375b175b0755370517021707250) = box12184_14_gram31_run32 :=
  run_from_eq row12184Orientation.signs 32 1 0x61b460b461a454a36072a6714351725164b02170a8b785b7a67540b154a17251617021708730a1b751b7b18380736072725187b0b375b175b0755370517021707250 box12184_14_gram31_run0_eq (box12184_14_gram31_run32_eq)

private def box12184_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram31_run32 0 0 0 7 (109985226354600) false).map Grid.toRows)
private def box12184_14_gram31_left : Option (Grid 12) := box12184_14_gram31_leftRows.map Grid.ofRows
private theorem box12184_14_gram31_left_eq : splitChild? row12184Orientation.signs box12184_14_gram31_run32 0 0 0 7 (109985226354600) false = box12184_14_gram31_left := by decide +kernel

private def box12184_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram31_run32 0 0 0 7 (109985226354600) true).map Grid.toRows)
private def box12184_14_gram31_right : Option (Grid 12) := box12184_14_gram31_rightRows.map Grid.ofRows
private theorem box12184_14_gram31_right_eq : splitChild? row12184Orientation.signs box12184_14_gram31_run32 0 0 0 7 (109985226354600) true = box12184_14_gram31_right := by decide +kernel

private def box12184_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram31_left.bind (run row12184Orientation.signs 22 0xb6406498b6a786a784a7b087a8b587b5a6756072a671857174517251652187b0817061705170217087307130))).map Grid.toRows)
private def box12184_14_gram32_run0 : Option (Grid 12) := box12184_14_gram32_run0Rows.map Grid.ofRows
private theorem box12184_14_gram32_run0_eq : (box12184_14_gram31_left.bind (run row12184Orientation.signs 22 0xb6406498b6a786a784a7b087a8b587b5a6756072a671857174517251652187b0817061705170217087307130)) = box12184_14_gram32_run0 := by decide +kernel

private theorem box12184_14_gram32_run : box12184_14_gram31_left.bind (run row12184Orientation.signs 22 0xb6406498b6a786a784a7b087a8b587b5a6756072a671857174517251652187b0817061705170217087307130) = box12184_14_gram32_run0 :=
  box12184_14_gram32_run0_eq

def box12184_14_gram32 : Tree 12 := .close 22 0xb6406498b6a786a784a7b087a8b587b5a6756072a671857174517251652187b0817061705170217087307130
private theorem box12184_14_gram32_checked : box12184_14_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram32_run (by decide +kernel)

private def box12184_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram31_right.bind (run row12184Orientation.signs 32 0xa162a64164b0617021706498a1b786a78496a675b17561a4b183607240a17251652187b086b064b084a061702170a250a8b7a1b751b7b6a786a740b6a675b375b075a075b0736072a67160717251652164b0537061705170217087307130))).map Grid.toRows)
private def box12184_14_gram33_run0 : Option (Grid 12) := box12184_14_gram33_run0Rows.map Grid.ofRows
private theorem box12184_14_gram33_run0_eq : (box12184_14_gram31_right.bind (run row12184Orientation.signs 32 0xa162a64164b0617021706498a1b786a78496a675b17561a4b183607240a17251652187b086b064b084a061702170a250a8b7a1b751b7b6a786a740b6a675b375b075a075b0736072a67160717251652164b0537061705170217087307130)) = box12184_14_gram33_run0 := by decide +kernel

private def box12184_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram33_run0.bind (run row12184Orientation.signs 15 0xa162a64164b0617021706498a1b786a78496a675b17561a4b183607240a1))).map Grid.toRows)
private def box12184_14_gram33_run32 : Option (Grid 12) := box12184_14_gram33_run32Rows.map Grid.ofRows
private theorem box12184_14_gram33_run32_eq : (box12184_14_gram33_run0.bind (run row12184Orientation.signs 15 0xa162a64164b0617021706498a1b786a78496a675b17561a4b183607240a1)) = box12184_14_gram33_run32 := by decide +kernel

private theorem box12184_14_gram33_run : box12184_14_gram31_right.bind (run row12184Orientation.signs 47 0xa162a64164b0617021706498a1b786a78496a675b17561a4b183607240a17251652187b086b064b084a061702170a250a8b7a1b751b7b6a786a740b6a675b375b075a075b0736072a67160717251652164b0537061705170217087307130) = box12184_14_gram33_run32 :=
  run_from_eq row12184Orientation.signs 32 15 0xa162a64164b0617021706498a1b786a78496a675b17561a4b183607240a17251652187b086b064b084a061702170a250a8b7a1b751b7b6a786a740b6a675b375b075a075b0736072a67160717251652164b0537061705170217087307130 box12184_14_gram33_run0_eq (box12184_14_gram33_run32_eq)

def box12184_14_gram33 : Tree 12 := .close 47 0xa162a64164b0617021706498a1b786a78496a675b17561a4b183607240a17251652187b086b064b084a061702170a250a8b7a1b751b7b6a786a740b6a675b375b075a075b0736072a67160717251652164b0537061705170217087307130
private theorem box12184_14_gram33_checked : box12184_14_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram33_run (by decide +kernel)

def box12184_14_gram31 : Tree 12 := .split 33 0x61b460b461a454a36072a6714351725164b02170a8b785b7a67540b154a17251617021708730a1b751b7b18380736072725187b0b375b175b0755370517021707250 0 7 (109985226354600) box12184_14_gram32 box12184_14_gram33
private theorem box12184_14_gram31_checked : box12184_14_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram31_run box12184_14_gram31_left_eq box12184_14_gram31_right_eq box12184_14_gram32_checked box12184_14_gram33_checked

private def box12184_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram30_right.bind (run row12184Orientation.signs 13 0x64b040a1a1b7b183807387b0b375b175b075a075607553705120))).map Grid.toRows)
private def box12184_14_gram34_run0 : Option (Grid 12) := box12184_14_gram34_run0Rows.map Grid.ofRows
private theorem box12184_14_gram34_run0_eq : (box12184_14_gram30_right.bind (run row12184Orientation.signs 13 0x64b040a1a1b7b183807387b0b375b175b075a075607553705120)) = box12184_14_gram34_run0 := by decide +kernel

private theorem box12184_14_gram34_run : box12184_14_gram30_right.bind (run row12184Orientation.signs 13 0x64b040a1a1b7b183807387b0b375b175b075a075607553705120) = box12184_14_gram34_run0 :=
  box12184_14_gram34_run0_eq

private def box12184_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram34_run0 0 0 0 7 (109985226354600) false).map Grid.toRows)
private def box12184_14_gram34_left : Option (Grid 12) := box12184_14_gram34_leftRows.map Grid.ofRows
private theorem box12184_14_gram34_left_eq : splitChild? row12184Orientation.signs box12184_14_gram34_run0 0 0 0 7 (109985226354600) false = box12184_14_gram34_left := by decide +kernel

private def box12184_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram34_run0 0 0 0 7 (109985226354600) true).map Grid.toRows)
private def box12184_14_gram34_right : Option (Grid 12) := box12184_14_gram34_rightRows.map Grid.ofRows
private theorem box12184_14_gram34_right_eq : splitChild? row12184Orientation.signs box12184_14_gram34_run0 0 0 0 7 (109985226354600) true = box12184_14_gram34_right := by decide +kernel

private def box12184_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram34_left.bind (run row12184Orientation.signs 32 0x217661a4a671725164b05180617021707130649885b7a1b7b6a786a7b187b0878496a67570838073607240a1a6716571725187b064b084a086706170217087308130a8b7a1b786a740b6a675b175b075a07580736072a671725187b0617051702170725087307130))).map Grid.toRows)
private def box12184_14_gram35_run0 : Option (Grid 12) := box12184_14_gram35_run0Rows.map Grid.ofRows
private theorem box12184_14_gram35_run0_eq : (box12184_14_gram34_left.bind (run row12184Orientation.signs 32 0x217661a4a671725164b05180617021707130649885b7a1b7b6a786a7b187b0878496a67570838073607240a1a6716571725187b064b084a086706170217087308130a8b7a1b786a740b6a675b175b075a07580736072a671725187b0617051702170725087307130)) = box12184_14_gram35_run0 := by decide +kernel

private def box12184_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram35_run0.bind (run row12184Orientation.signs 20 0x217661a4a671725164b05180617021707130649885b7a1b7b6a786a7b187b0878496a67570838073))).map Grid.toRows)
private def box12184_14_gram35_run32 : Option (Grid 12) := box12184_14_gram35_run32Rows.map Grid.ofRows
private theorem box12184_14_gram35_run32_eq : (box12184_14_gram35_run0.bind (run row12184Orientation.signs 20 0x217661a4a671725164b05180617021707130649885b7a1b7b6a786a7b187b0878496a67570838073)) = box12184_14_gram35_run32 := by decide +kernel

private theorem box12184_14_gram35_run : box12184_14_gram34_left.bind (run row12184Orientation.signs 52 0x217661a4a671725164b05180617021707130649885b7a1b7b6a786a7b187b0878496a67570838073607240a1a6716571725187b064b084a086706170217087308130a8b7a1b786a740b6a675b175b075a07580736072a671725187b0617051702170725087307130) = box12184_14_gram35_run32 :=
  run_from_eq row12184Orientation.signs 32 20 0x217661a4a671725164b05180617021707130649885b7a1b7b6a786a7b187b0878496a67570838073607240a1a6716571725187b064b084a086706170217087308130a8b7a1b786a740b6a675b175b075a07580736072a671725187b0617051702170725087307130 box12184_14_gram35_run0_eq (box12184_14_gram35_run32_eq)

def box12184_14_gram35 : Tree 12 := .close 52 0x217661a4a671725164b05180617021707130649885b7a1b7b6a786a7b187b0878496a67570838073607240a1a6716571725187b064b084a086706170217087308130a8b7a1b786a740b6a675b175b075a07580736072a671725187b0617051702170725087307130
private theorem box12184_14_gram35_checked : box12184_14_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram35_run (by decide +kernel)

private def box12184_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram34_right.bind (run row12184Orientation.signs 22 0x61a440a1a67164b061708730a1b7a675b18380736052653240a187b0a1b7b3756375b075a075637053707130))).map Grid.toRows)
private def box12184_14_gram36_run0 : Option (Grid 12) := box12184_14_gram36_run0Rows.map Grid.ofRows
private theorem box12184_14_gram36_run0_eq : (box12184_14_gram34_right.bind (run row12184Orientation.signs 22 0x61a440a1a67164b061708730a1b7a675b18380736052653240a187b0a1b7b3756375b075a075637053707130)) = box12184_14_gram36_run0 := by decide +kernel

private theorem box12184_14_gram36_run : box12184_14_gram34_right.bind (run row12184Orientation.signs 22 0x61a440a1a67164b061708730a1b7a675b18380736052653240a187b0a1b7b3756375b075a075637053707130) = box12184_14_gram36_run0 :=
  box12184_14_gram36_run0_eq

private def box12184_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram36_run0 0 0 0 5 (181118318698162) false).map Grid.toRows)
private def box12184_14_gram36_left : Option (Grid 12) := box12184_14_gram36_leftRows.map Grid.ofRows
private theorem box12184_14_gram36_left_eq : splitChild? row12184Orientation.signs box12184_14_gram36_run0 0 0 0 5 (181118318698162) false = box12184_14_gram36_left := by decide +kernel

private def box12184_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram36_run0 0 0 0 5 (181118318698162) true).map Grid.toRows)
private def box12184_14_gram36_right : Option (Grid 12) := box12184_14_gram36_rightRows.map Grid.ofRows
private theorem box12184_14_gram36_right_eq : splitChild? row12184Orientation.signs box12184_14_gram36_run0 0 0 0 5 (181118318698162) true = box12184_14_gram36_right := by decide +kernel

private def box12184_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram36_left.bind (run row12184Orientation.signs 32 0x649886a78496a6758694652186b064b084a0b6a740b6849661a4807340a1a8b087b0a6b086b064b06170a1b786a7a675b175b075a07560726521517021707250))).map Grid.toRows)
private def box12184_14_gram37_run0 : Option (Grid 12) := box12184_14_gram37_run0Rows.map Grid.ofRows
private theorem box12184_14_gram37_run0_eq : (box12184_14_gram36_left.bind (run row12184Orientation.signs 32 0x649886a78496a6758694652186b064b084a0b6a740b6849661a4807340a1a8b087b0a6b086b064b06170a1b786a7a675b175b075a07560726521517021707250)) = box12184_14_gram37_run0 := by decide +kernel

private theorem box12184_14_gram37_run : box12184_14_gram36_left.bind (run row12184Orientation.signs 32 0x649886a78496a6758694652186b064b084a0b6a740b6849661a4807340a1a8b087b0a6b086b064b06170a1b786a7a675b175b075a07560726521517021707250) = box12184_14_gram37_run0 :=
  box12184_14_gram37_run0_eq

def box12184_14_gram37 : Tree 12 := .close 32 0x649886a78496a6758694652186b064b084a0b6a740b6849661a4807340a1a8b087b0a6b086b064b06170a1b786a7a675b175b075a07560726521517021707250
private theorem box12184_14_gram37_checked : box12184_14_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram37_run (by decide +kernel)

private def box12184_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram36_right.bind (run row12184Orientation.signs 32 0x217661a464b0b4a06498b6a786a740b68496a67540a1652186b064b0b4a084a08730a1b7b6a786a740b6a67561a4b1838073653240a1a8b087b0a6b064b063706170a1b7a675b3756375b175b075a07560756072652153703270517021707250))).map Grid.toRows)
private def box12184_14_gram38_run0 : Option (Grid 12) := box12184_14_gram38_run0Rows.map Grid.ofRows
private theorem box12184_14_gram38_run0_eq : (box12184_14_gram36_right.bind (run row12184Orientation.signs 32 0x217661a464b0b4a06498b6a786a740b68496a67540a1652186b064b0b4a084a08730a1b7b6a786a740b6a67561a4b1838073653240a1a8b087b0a6b064b063706170a1b7a675b3756375b175b075a07560756072652153703270517021707250)) = box12184_14_gram38_run0 := by decide +kernel

private def box12184_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram38_run0.bind (run row12184Orientation.signs 16 0x217661a464b0b4a06498b6a786a740b68496a67540a1652186b064b0b4a084a0))).map Grid.toRows)
private def box12184_14_gram38_run32 : Option (Grid 12) := box12184_14_gram38_run32Rows.map Grid.ofRows
private theorem box12184_14_gram38_run32_eq : (box12184_14_gram38_run0.bind (run row12184Orientation.signs 16 0x217661a464b0b4a06498b6a786a740b68496a67540a1652186b064b0b4a084a0)) = box12184_14_gram38_run32 := by decide +kernel

private theorem box12184_14_gram38_run : box12184_14_gram36_right.bind (run row12184Orientation.signs 48 0x217661a464b0b4a06498b6a786a740b68496a67540a1652186b064b0b4a084a08730a1b7b6a786a740b6a67561a4b1838073653240a1a8b087b0a6b064b063706170a1b7a675b3756375b175b075a07560756072652153703270517021707250) = box12184_14_gram38_run32 :=
  run_from_eq row12184Orientation.signs 32 16 0x217661a464b0b4a06498b6a786a740b68496a67540a1652186b064b0b4a084a08730a1b7b6a786a740b6a67561a4b1838073653240a1a8b087b0a6b064b063706170a1b7a675b3756375b175b075a07560756072652153703270517021707250 box12184_14_gram38_run0_eq (box12184_14_gram38_run32_eq)

def box12184_14_gram38 : Tree 12 := .close 48 0x217661a464b0b4a06498b6a786a740b68496a67540a1652186b064b0b4a084a08730a1b7b6a786a740b6a67561a4b1838073653240a1a8b087b0a6b064b063706170a1b7a675b3756375b175b075a07560756072652153703270517021707250
private theorem box12184_14_gram38_checked : box12184_14_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram38_run (by decide +kernel)

def box12184_14_gram36 : Tree 12 := .split 22 0x61a440a1a67164b061708730a1b7a675b18380736052653240a187b0a1b7b3756375b075a075637053707130 0 5 (181118318698162) box12184_14_gram37 box12184_14_gram38
private theorem box12184_14_gram36_checked : box12184_14_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram36_run box12184_14_gram36_left_eq box12184_14_gram36_right_eq box12184_14_gram37_checked box12184_14_gram38_checked

def box12184_14_gram34 : Tree 12 := .split 13 0x64b040a1a1b7b183807387b0b375b175b075a075607553705120 0 7 (109985226354600) box12184_14_gram35 box12184_14_gram36
private theorem box12184_14_gram34_checked : box12184_14_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram34_run box12184_14_gram34_left_eq box12184_14_gram34_right_eq box12184_14_gram35_checked box12184_14_gram36_checked

def box12184_14_gram30 : Tree 12 := .split 19 0x817387b0b3a5b1a5a175b075537051705320612051203210b0a5a07543713270217072507130 0 5 (175476098089294) box12184_14_gram31 box12184_14_gram34
private theorem box12184_14_gram30_checked : box12184_14_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram30_run box12184_14_gram30_left_eq box12184_14_gram30_right_eq box12184_14_gram31_checked box12184_14_gram34_checked

def box12184_14_gram28 : Tree 12 := .split 2 0xb0a5a075 0 7 (98946982422611) box12184_14_gram29 box12184_14_gram30
theorem box12184_14_gram28_checked : box12184_14_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram28_run box12184_14_gram28_left_eq box12184_14_gram28_right_eq box12184_14_gram29_checked box12184_14_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
