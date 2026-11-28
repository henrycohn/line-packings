module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box10.Bounds

/-! # Gram checks for row 12184 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram52_left.bind (run row12184Orientation.signs 1 0x6370))).map Grid.toRows)
private def box12184_10_gram53_run0 : Option (Grid 12) := box12184_10_gram53_run0Rows.map Grid.ofRows
private theorem box12184_10_gram53_run0_eq : (box12184_10_gram52_left.bind (run row12184Orientation.signs 1 0x6370)) = box12184_10_gram53_run0 := by decide +kernel

private theorem box12184_10_gram53_run : box12184_10_gram52_left.bind (run row12184Orientation.signs 1 0x6370) = box12184_10_gram53_run0 :=
  box12184_10_gram53_run0_eq

private def box12184_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram53_run0 0 0 0 5 (184920933208458) false).map Grid.toRows)
private def box12184_10_gram53_left : Option (Grid 12) := box12184_10_gram53_leftRows.map Grid.ofRows
private theorem box12184_10_gram53_left_eq : splitChild? row12184Orientation.signs box12184_10_gram53_run0 0 0 0 5 (184920933208458) false = box12184_10_gram53_left := by decide +kernel

private def box12184_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram53_run0 0 0 0 5 (184920933208458) true).map Grid.toRows)
private def box12184_10_gram53_right : Option (Grid 12) := box12184_10_gram53_rightRows.map Grid.ofRows
private theorem box12184_10_gram53_right_eq : splitChild? row12184Orientation.signs box12184_10_gram53_run0 0 0 0 5 (184920933208458) true = box12184_10_gram53_right := by decide +kernel

private def box12184_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram53_left.bind (run row12184Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12184_10_gram54_run0 : Option (Grid 12) := box12184_10_gram54_run0Rows.map Grid.ofRows
private theorem box12184_10_gram54_run0_eq : (box12184_10_gram53_left.bind (run row12184Orientation.signs 1 0xa052)) = box12184_10_gram54_run0 := by decide +kernel

private theorem box12184_10_gram54_run : box12184_10_gram53_left.bind (run row12184Orientation.signs 1 0xa052) = box12184_10_gram54_run0 :=
  box12184_10_gram54_run0_eq

private def box12184_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram54_run0 0 0 0 7 (140027228652221) false).map Grid.toRows)
private def box12184_10_gram54_left : Option (Grid 12) := box12184_10_gram54_leftRows.map Grid.ofRows
private theorem box12184_10_gram54_left_eq : splitChild? row12184Orientation.signs box12184_10_gram54_run0 0 0 0 7 (140027228652221) false = box12184_10_gram54_left := by decide +kernel

private def box12184_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram54_run0 0 0 0 7 (140027228652221) true).map Grid.toRows)
private def box12184_10_gram54_right : Option (Grid 12) := box12184_10_gram54_rightRows.map Grid.ofRows
private theorem box12184_10_gram54_right_eq : splitChild? row12184Orientation.signs box12184_10_gram54_run0 0 0 0 7 (140027228652221) true = box12184_10_gram54_right := by decide +kernel

private def box12184_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram54_left.bind (run row12184Orientation.signs 7 0x61205120b0a5a075217072507130))).map Grid.toRows)
private def box12184_10_gram55_run0 : Option (Grid 12) := box12184_10_gram55_run0Rows.map Grid.ofRows
private theorem box12184_10_gram55_run0_eq : (box12184_10_gram54_left.bind (run row12184Orientation.signs 7 0x61205120b0a5a075217072507130)) = box12184_10_gram55_run0 := by decide +kernel

private theorem box12184_10_gram55_run : box12184_10_gram54_left.bind (run row12184Orientation.signs 7 0x61205120b0a5a075217072507130) = box12184_10_gram55_run0 :=
  box12184_10_gram55_run0_eq

private def box12184_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram55_run0 0 0 0 5 (173455560755300) false).map Grid.toRows)
private def box12184_10_gram55_left : Option (Grid 12) := box12184_10_gram55_leftRows.map Grid.ofRows
private theorem box12184_10_gram55_left_eq : splitChild? row12184Orientation.signs box12184_10_gram55_run0 0 0 0 5 (173455560755300) false = box12184_10_gram55_left := by decide +kernel

private def box12184_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram55_run0 0 0 0 5 (173455560755300) true).map Grid.toRows)
private def box12184_10_gram55_right : Option (Grid 12) := box12184_10_gram55_rightRows.map Grid.ofRows
private theorem box12184_10_gram55_right_eq : splitChild? row12184Orientation.signs box12184_10_gram55_run0 0 0 0 5 (173455560755300) true = box12184_10_gram55_right := by decide +kernel

private def box12184_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram55_left.bind (run row12184Orientation.signs 32 0x86b9b986637561b460527261652164b06170217086b97261b98661b460b461a440b1a6b086b084b064b0b18340b1b375a375b175b183a18385738173b073807387b053b7b3a7b3a5a675a375b07553705170217072505310))).map Grid.toRows)
private def box12184_10_gram56_run0 : Option (Grid 12) := box12184_10_gram56_run0Rows.map Grid.ofRows
private theorem box12184_10_gram56_run0_eq : (box12184_10_gram55_left.bind (run row12184Orientation.signs 32 0x86b9b986637561b460527261652164b06170217086b97261b98661b460b461a440b1a6b086b084b064b0b18340b1b375a375b175b183a18385738173b073807387b053b7b3a7b3a5a675a375b07553705170217072505310)) = box12184_10_gram56_run0 := by decide +kernel

private def box12184_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram56_run0.bind (run row12184Orientation.signs 12 0x86b9b986637561b460527261652164b06170217086b97261))).map Grid.toRows)
private def box12184_10_gram56_run32 : Option (Grid 12) := box12184_10_gram56_run32Rows.map Grid.ofRows
private theorem box12184_10_gram56_run32_eq : (box12184_10_gram56_run0.bind (run row12184Orientation.signs 12 0x86b9b986637561b460527261652164b06170217086b97261)) = box12184_10_gram56_run32 := by decide +kernel

private theorem box12184_10_gram56_run : box12184_10_gram55_left.bind (run row12184Orientation.signs 44 0x86b9b986637561b460527261652164b06170217086b97261b98661b460b461a440b1a6b086b084b064b0b18340b1b375a375b175b183a18385738173b073807387b053b7b3a7b3a5a675a375b07553705170217072505310) = box12184_10_gram56_run32 :=
  run_from_eq row12184Orientation.signs 32 12 0x86b9b986637561b460527261652164b06170217086b97261b98661b460b461a440b1a6b086b084b064b0b18340b1b375a375b175b183a18385738173b073807387b053b7b3a7b3a5a675a375b07553705170217072505310 box12184_10_gram56_run0_eq (box12184_10_gram56_run32_eq)

private def box12184_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram56_run32 0 0 0 7 (129126078954889) false).map Grid.toRows)
private def box12184_10_gram56_left : Option (Grid 12) := box12184_10_gram56_leftRows.map Grid.ofRows
private theorem box12184_10_gram56_left_eq : splitChild? row12184Orientation.signs box12184_10_gram56_run32 0 0 0 7 (129126078954889) false = box12184_10_gram56_left := by decide +kernel

private def box12184_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram56_run32 0 0 0 7 (129126078954889) true).map Grid.toRows)
private def box12184_10_gram56_right : Option (Grid 12) := box12184_10_gram56_rightRows.map Grid.ofRows
private theorem box12184_10_gram56_right_eq : splitChild? row12184Orientation.signs box12184_10_gram56_run32 0 0 0 7 (129126078954889) true = box12184_10_gram56_right := by decide +kernel

private def box12184_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram56_left.bind (run row12184Orientation.signs 21 0x649886a764a78496a675867585a36572657172617251652187b074b064b0537061705170217072507130))).map Grid.toRows)
private def box12184_10_gram57_run0 : Option (Grid 12) := box12184_10_gram57_run0Rows.map Grid.ofRows
private theorem box12184_10_gram57_run0_eq : (box12184_10_gram56_left.bind (run row12184Orientation.signs 21 0x649886a764a78496a675867585a36572657172617251652187b074b064b0537061705170217072507130)) = box12184_10_gram57_run0 := by decide +kernel

private theorem box12184_10_gram57_run : box12184_10_gram56_left.bind (run row12184Orientation.signs 21 0x649886a764a78496a675867585a36572657172617251652187b074b064b0537061705170217072507130) = box12184_10_gram57_run0 :=
  box12184_10_gram57_run0_eq

def box12184_10_gram57 : Tree 12 := .close 21 0x649886a764a78496a675867585a36572657172617251652187b074b064b0537061705170217072507130
private theorem box12184_10_gram57_checked : box12184_10_gram57.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram57_run (by decide +kernel)

private def box12184_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram56_right.bind (run row12184Orientation.signs 24 0x217661a464b021706498a1b7b6a786a78496a675b075b073a65360726532726187b086b064b063703270217072507130))).map Grid.toRows)
private def box12184_10_gram58_run0 : Option (Grid 12) := box12184_10_gram58_run0Rows.map Grid.ofRows
private theorem box12184_10_gram58_run0_eq : (box12184_10_gram56_right.bind (run row12184Orientation.signs 24 0x217661a464b021706498a1b7b6a786a78496a675b075b073a65360726532726187b086b064b063703270217072507130)) = box12184_10_gram58_run0 := by decide +kernel

private theorem box12184_10_gram58_run : box12184_10_gram56_right.bind (run row12184Orientation.signs 24 0x217661a464b021706498a1b7b6a786a78496a675b075b073a65360726532726187b086b064b063703270217072507130) = box12184_10_gram58_run0 :=
  box12184_10_gram58_run0_eq

def box12184_10_gram58 : Tree 12 := .close 24 0x217661a464b021706498a1b7b6a786a78496a675b075b073a65360726532726187b086b064b063703270217072507130
private theorem box12184_10_gram58_checked : box12184_10_gram58.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram58_run (by decide +kernel)

def box12184_10_gram56 : Tree 12 := .split 44 0x86b9b986637561b460527261652164b06170217086b97261b98661b460b461a440b1a6b086b084b064b0b18340b1b375a375b175b183a18385738173b073807387b053b7b3a7b3a5a675a375b07553705170217072505310 0 7 (129126078954889) box12184_10_gram57 box12184_10_gram58
private theorem box12184_10_gram56_checked : box12184_10_gram56.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram56_run box12184_10_gram56_left_eq box12184_10_gram56_right_eq box12184_10_gram57_checked box12184_10_gram58_checked

private def box12184_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram55_right.bind (run row12184Orientation.signs 32 0x86b9605265326071637561b464b0b98661a440b1a6b064b06370617086b9a1b7b986b1836052653240b140a186b06370a3b7a1b7a675b3756375b1836052653253b7b3a56375b17581738073653287b032a0637053705310b1a5a175b075a07560755170a250))).map Grid.toRows)
private def box12184_10_gram59_run0 : Option (Grid 12) := box12184_10_gram59_run0Rows.map Grid.ofRows
private theorem box12184_10_gram59_run0_eq : (box12184_10_gram55_right.bind (run row12184Orientation.signs 32 0x86b9605265326071637561b464b0b98661a440b1a6b064b06370617086b9a1b7b986b1836052653240b140a186b06370a3b7a1b7a675b3756375b1836052653253b7b3a56375b17581738073653287b032a0637053705310b1a5a175b075a07560755170a250)) = box12184_10_gram59_run0 := by decide +kernel

private def box12184_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram59_run0.bind (run row12184Orientation.signs 19 0x86b9605265326071637561b464b0b98661a440b1a6b064b06370617086b9a1b7b986b1836052))).map Grid.toRows)
private def box12184_10_gram59_run32 : Option (Grid 12) := box12184_10_gram59_run32Rows.map Grid.ofRows
private theorem box12184_10_gram59_run32_eq : (box12184_10_gram59_run0.bind (run row12184Orientation.signs 19 0x86b9605265326071637561b464b0b98661a440b1a6b064b06370617086b9a1b7b986b1836052)) = box12184_10_gram59_run32 := by decide +kernel

private theorem box12184_10_gram59_run : box12184_10_gram55_right.bind (run row12184Orientation.signs 51 0x86b9605265326071637561b464b0b98661a440b1a6b064b06370617086b9a1b7b986b1836052653240b140a186b06370a3b7a1b7a675b3756375b1836052653253b7b3a56375b17581738073653287b032a0637053705310b1a5a175b075a07560755170a250) = box12184_10_gram59_run32 :=
  run_from_eq row12184Orientation.signs 32 19 0x86b9605265326071637561b464b0b98661a440b1a6b064b06370617086b9a1b7b986b1836052653240b140a186b06370a3b7a1b7a675b3756375b1836052653253b7b3a56375b17581738073653287b032a0637053705310b1a5a175b075a07560755170a250 box12184_10_gram59_run0_eq (box12184_10_gram59_run32_eq)

private def box12184_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram59_run32 0 0 0 7 (129126078954889) false).map Grid.toRows)
private def box12184_10_gram59_left : Option (Grid 12) := box12184_10_gram59_leftRows.map Grid.ofRows
private theorem box12184_10_gram59_left_eq : splitChild? row12184Orientation.signs box12184_10_gram59_run32 0 0 0 7 (129126078954889) false = box12184_10_gram59_left := by decide +kernel

private def box12184_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram59_run32 0 0 0 7 (129126078954889) true).map Grid.toRows)
private def box12184_10_gram59_right : Option (Grid 12) := box12184_10_gram59_rightRows.map Grid.ofRows
private theorem box12184_10_gram59_right_eq : splitChild? row12184Orientation.signs box12184_10_gram59_run32 0 0 0 7 (129126078954889) true = box12184_10_gram59_right := by decide +kernel

private def box12184_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram59_left.bind (run row12184Orientation.signs 29 0x217661a421706498a1b786a78496a6757261652187b0a6b086b084b064b06170217086b940b6b986b07580736072607172615170217072507130))).map Grid.toRows)
private def box12184_10_gram60_run0 : Option (Grid 12) := box12184_10_gram60_run0Rows.map Grid.ofRows
private theorem box12184_10_gram60_run0_eq : (box12184_10_gram59_left.bind (run row12184Orientation.signs 29 0x217661a421706498a1b786a78496a6757261652187b0a6b086b084b064b06170217086b940b6b986b07580736072607172615170217072507130)) = box12184_10_gram60_run0 := by decide +kernel

private theorem box12184_10_gram60_run : box12184_10_gram59_left.bind (run row12184Orientation.signs 29 0x217661a421706498a1b786a78496a6757261652187b0a6b086b084b064b06170217086b940b6b986b07580736072607172615170217072507130) = box12184_10_gram60_run0 :=
  box12184_10_gram60_run0_eq

def box12184_10_gram60 : Tree 12 := .close 29 0x217661a421706498a1b786a78496a6757261652187b0a6b086b084b064b06170217086b940b6b986b07580736072607172615170217072507130
private theorem box12184_10_gram60_checked : box12184_10_gram60.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram60_run (by decide +kernel)

private def box12184_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram59_right.bind (run row12184Orientation.signs 32 0x217661a464b06498a1b7b6a78496a675b1836052653240a186b084b064b0637086b9a1b7b6a740b6b986a675b3756375b175b075a075a65360526532607186b063705370327061705170217072507130))).map Grid.toRows)
private def box12184_10_gram61_run0 : Option (Grid 12) := box12184_10_gram61_run0Rows.map Grid.ofRows
private theorem box12184_10_gram61_run0_eq : (box12184_10_gram59_right.bind (run row12184Orientation.signs 32 0x217661a464b06498a1b7b6a78496a675b1836052653240a186b084b064b0637086b9a1b7b6a740b6b986a675b3756375b175b075a075a65360526532607186b063705370327061705170217072507130)) = box12184_10_gram61_run0 := by decide +kernel

private def box12184_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram61_run0.bind (run row12184Orientation.signs 8 0x217661a464b06498a1b7b6a78496a675))).map Grid.toRows)
private def box12184_10_gram61_run32 : Option (Grid 12) := box12184_10_gram61_run32Rows.map Grid.ofRows
private theorem box12184_10_gram61_run32_eq : (box12184_10_gram61_run0.bind (run row12184Orientation.signs 8 0x217661a464b06498a1b7b6a78496a675)) = box12184_10_gram61_run32 := by decide +kernel

private theorem box12184_10_gram61_run : box12184_10_gram59_right.bind (run row12184Orientation.signs 40 0x217661a464b06498a1b7b6a78496a675b1836052653240a186b084b064b0637086b9a1b7b6a740b6b986a675b3756375b175b075a075a65360526532607186b063705370327061705170217072507130) = box12184_10_gram61_run32 :=
  run_from_eq row12184Orientation.signs 32 8 0x217661a464b06498a1b7b6a78496a675b1836052653240a186b084b064b0637086b9a1b7b6a740b6b986a675b3756375b175b075a075a65360526532607186b063705370327061705170217072507130 box12184_10_gram61_run0_eq (box12184_10_gram61_run32_eq)

def box12184_10_gram61 : Tree 12 := .close 40 0x217661a464b06498a1b7b6a78496a675b1836052653240a186b084b064b0637086b9a1b7b6a740b6b986a675b3756375b175b075a075a65360526532607186b063705370327061705170217072507130
private theorem box12184_10_gram61_checked : box12184_10_gram61.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram61_run (by decide +kernel)

def box12184_10_gram59 : Tree 12 := .split 51 0x86b9605265326071637561b464b0b98661a440b1a6b064b06370617086b9a1b7b986b1836052653240b140a186b06370a3b7a1b7a675b3756375b1836052653253b7b3a56375b17581738073653287b032a0637053705310b1a5a175b075a07560755170a250 0 7 (129126078954889) box12184_10_gram60 box12184_10_gram61
private theorem box12184_10_gram59_checked : box12184_10_gram59.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram59_run box12184_10_gram59_left_eq box12184_10_gram59_right_eq box12184_10_gram60_checked box12184_10_gram61_checked

def box12184_10_gram55 : Tree 12 := .split 7 0x61205120b0a5a075217072507130 0 5 (173455560755300) box12184_10_gram56 box12184_10_gram59
private theorem box12184_10_gram55_checked : box12184_10_gram55.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram55_run box12184_10_gram55_left_eq box12184_10_gram55_right_eq box12184_10_gram56_checked box12184_10_gram59_checked

private def box12184_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram54_right.bind (run row12184Orientation.signs 12 0xb2a563706170a250a0526052a25061306520a07560757130))).map Grid.toRows)
private def box12184_10_gram62_run0 : Option (Grid 12) := box12184_10_gram62_run0Rows.map Grid.ofRows
private theorem box12184_10_gram62_run0_eq : (box12184_10_gram54_right.bind (run row12184Orientation.signs 12 0xb2a563706170a250a0526052a25061306520a07560757130)) = box12184_10_gram62_run0 := by decide +kernel

private theorem box12184_10_gram62_run : box12184_10_gram54_right.bind (run row12184Orientation.signs 12 0xb2a563706170a250a0526052a25061306520a07560757130) = box12184_10_gram62_run0 :=
  box12184_10_gram62_run0_eq

private def box12184_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram62_run0 0 0 0 5 (173455560755300) false).map Grid.toRows)
private def box12184_10_gram62_left : Option (Grid 12) := box12184_10_gram62_leftRows.map Grid.ofRows
private theorem box12184_10_gram62_left_eq : splitChild? row12184Orientation.signs box12184_10_gram62_run0 0 0 0 5 (173455560755300) false = box12184_10_gram62_left := by decide +kernel

private def box12184_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram62_run0 0 0 0 5 (173455560755300) true).map Grid.toRows)
private def box12184_10_gram62_right : Option (Grid 12) := box12184_10_gram62_rightRows.map Grid.ofRows
private theorem box12184_10_gram62_right_eq : splitChild? row12184Orientation.signs box12184_10_gram62_run0 0 0 0 5 (173455560755300) true = box12184_10_gram62_right := by decide +kernel

private def box12184_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram62_left.bind (run row12184Orientation.signs 32 0x649840b6849661a484b0649840b6849684b0649840b6849684b086b9649840b6849684b0b980649840b68496906286b084b086b96498b6a792b640b68496a67586b084b064b0b980906260526532904140b186b9b6a792b6b986a6756375b183a1838173653240a1a8b087b086b0b2a032a06370b170a250a13086b9a3b7b6a7b986a675b3756375b07587b3b173b073a05260526532a6b086b032a06370a25053b7b0a5b3756375a075b3a2a0526052653232a053705360a250))).map Grid.toRows)
private def box12184_10_gram63_run0 : Option (Grid 12) := box12184_10_gram63_run0Rows.map Grid.ofRows
private theorem box12184_10_gram63_run0_eq : (box12184_10_gram62_left.bind (run row12184Orientation.signs 32 0x649840b6849661a484b0649840b6849684b0649840b6849684b086b9649840b6849684b0b980649840b68496906286b084b086b96498b6a792b640b68496a67586b084b064b0b980906260526532904140b186b9b6a792b6b986a6756375b183a1838173653240a1a8b087b086b0b2a032a06370b170a250a13086b9a3b7b6a7b986a675b3756375b07587b3b173b073a05260526532a6b086b032a06370a25053b7b0a5b3756375a075b3a2a0526052653232a053705360a250)) = box12184_10_gram63_run0 := by decide +kernel

private def box12184_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram63_run0.bind (run row12184Orientation.signs 32 0x649840b6849661a484b0649840b6849684b0649840b6849684b086b9649840b6849684b0b980649840b68496906286b084b086b96498b6a792b640b68496a67586b084b064b0b980906260526532904140b186b9b6a792b6b986a6756375b183a1838173653240a1a8b087b086b0b2a032a06370b170a250a130))).map Grid.toRows)
private def box12184_10_gram63_run32 : Option (Grid 12) := box12184_10_gram63_run32Rows.map Grid.ofRows
private theorem box12184_10_gram63_run32_eq : (box12184_10_gram63_run0.bind (run row12184Orientation.signs 32 0x649840b6849661a484b0649840b6849684b0649840b6849684b086b9649840b6849684b0b980649840b68496906286b084b086b96498b6a792b640b68496a67586b084b064b0b980906260526532904140b186b9b6a792b6b986a6756375b183a1838173653240a1a8b087b086b0b2a032a06370b170a250a130)) = box12184_10_gram63_run32 := by decide +kernel

private def box12184_10_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram63_run32.bind (run row12184Orientation.signs 29 0x649840b6849661a484b0649840b6849684b0649840b6849684b086b9649840b6849684b0b980649840b68496906286b084b086b96498b6a792b6))).map Grid.toRows)
private def box12184_10_gram63_run64 : Option (Grid 12) := box12184_10_gram63_run64Rows.map Grid.ofRows
private theorem box12184_10_gram63_run64_eq : (box12184_10_gram63_run32.bind (run row12184Orientation.signs 29 0x649840b6849661a484b0649840b6849684b0649840b6849684b086b9649840b6849684b0b980649840b68496906286b084b086b96498b6a792b6)) = box12184_10_gram63_run64 := by decide +kernel

private theorem box12184_10_gram63_run : box12184_10_gram62_left.bind (run row12184Orientation.signs 93 0x649840b6849661a484b0649840b6849684b0649840b6849684b086b9649840b6849684b0b980649840b68496906286b084b086b96498b6a792b640b68496a67586b084b064b0b980906260526532904140b186b9b6a792b6b986a6756375b183a1838173653240a1a8b087b086b0b2a032a06370b170a250a13086b9a3b7b6a7b986a675b3756375b07587b3b173b073a05260526532a6b086b032a06370a25053b7b0a5b3756375a075b3a2a0526052653232a053705360a250) = box12184_10_gram63_run64 :=
  run_from_eq row12184Orientation.signs 32 61 0x649840b6849661a484b0649840b6849684b0649840b6849684b086b9649840b6849684b0b980649840b68496906286b084b086b96498b6a792b640b68496a67586b084b064b0b980906260526532904140b186b9b6a792b6b986a6756375b183a1838173653240a1a8b087b086b0b2a032a06370b170a250a13086b9a3b7b6a7b986a675b3756375b07587b3b173b073a05260526532a6b086b032a06370a25053b7b0a5b3756375a075b3a2a0526052653232a053705360a250 box12184_10_gram63_run0_eq (run_from_eq row12184Orientation.signs 32 29 0x649840b6849661a484b0649840b6849684b0649840b6849684b086b9649840b6849684b0b980649840b68496906286b084b086b96498b6a792b640b68496a67586b084b064b0b980906260526532904140b186b9b6a792b6b986a6756375b183a1838173653240a1a8b087b086b0b2a032a06370b170a250a130 box12184_10_gram63_run32_eq (box12184_10_gram63_run64_eq))

private def box12184_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram63_run64 0 0 0 7 (150928378349553) false).map Grid.toRows)
private def box12184_10_gram63_left : Option (Grid 12) := box12184_10_gram63_leftRows.map Grid.ofRows
private theorem box12184_10_gram63_left_eq : splitChild? row12184Orientation.signs box12184_10_gram63_run64 0 0 0 7 (150928378349553) false = box12184_10_gram63_left := by decide +kernel

private def box12184_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram63_run64 0 0 0 7 (150928378349553) true).map Grid.toRows)
private def box12184_10_gram63_right : Option (Grid 12) := box12184_10_gram63_rightRows.map Grid.ofRows
private theorem box12184_10_gram63_right_eq : splitChild? row12184Orientation.signs box12184_10_gram63_run64 0 0 0 7 (150928378349553) true = box12184_10_gram63_right := by decide +kernel

private def box12184_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram63_left.bind (run row12184Orientation.signs 32 0xa64164b0b4a061706498a1b7b6a740b68496a67561a4b183a1836052653240b186b084b064b0a675b375a3756375b175b075a075b1838173b07380736052653240b187b0637053703270b170517072507130))).map Grid.toRows)
private def box12184_10_gram64_run0 : Option (Grid 12) := box12184_10_gram64_run0Rows.map Grid.ofRows
private theorem box12184_10_gram64_run0_eq : (box12184_10_gram63_left.bind (run row12184Orientation.signs 32 0xa64164b0b4a061706498a1b7b6a740b68496a67561a4b183a1836052653240b186b084b064b0a675b375a3756375b175b075a075b1838173b07380736052653240b187b0637053703270b170517072507130)) = box12184_10_gram64_run0 := by decide +kernel

private def box12184_10_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram64_run0.bind (run row12184Orientation.signs 9 0xa64164b0b4a061706498a1b7b6a740b68496))).map Grid.toRows)
private def box12184_10_gram64_run32 : Option (Grid 12) := box12184_10_gram64_run32Rows.map Grid.ofRows
private theorem box12184_10_gram64_run32_eq : (box12184_10_gram64_run0.bind (run row12184Orientation.signs 9 0xa64164b0b4a061706498a1b7b6a740b68496)) = box12184_10_gram64_run32 := by decide +kernel

private theorem box12184_10_gram64_run : box12184_10_gram63_left.bind (run row12184Orientation.signs 41 0xa64164b0b4a061706498a1b7b6a740b68496a67561a4b183a1836052653240b186b084b064b0a675b375a3756375b175b075a075b1838173b07380736052653240b187b0637053703270b170517072507130) = box12184_10_gram64_run32 :=
  run_from_eq row12184Orientation.signs 32 9 0xa64164b0b4a061706498a1b7b6a740b68496a67561a4b183a1836052653240b186b084b064b0a675b375a3756375b175b075a075b1838173b07380736052653240b187b0637053703270b170517072507130 box12184_10_gram64_run0_eq (box12184_10_gram64_run32_eq)

def box12184_10_gram64 : Tree 12 := .close 41 0xa64164b0b4a061706498a1b7b6a740b68496a67561a4b183a1836052653240b186b084b064b0a675b375a3756375b175b075a075b1838173b07380736052653240b187b0637053703270b170517072507130
private theorem box12184_10_gram64_checked : box12184_10_gram64.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram64_run (by decide +kernel)

private def box12184_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram63_right.bind (run row12184Orientation.signs 27 0x64988496869486b084b064b0b4a06498b6a740b68496a675b075a0756075b0736052653264b140b184b063703270b170617072507130))).map Grid.toRows)
private def box12184_10_gram65_run0 : Option (Grid 12) := box12184_10_gram65_run0Rows.map Grid.ofRows
private theorem box12184_10_gram65_run0_eq : (box12184_10_gram63_right.bind (run row12184Orientation.signs 27 0x64988496869486b084b064b0b4a06498b6a740b68496a675b075a0756075b0736052653264b140b184b063703270b170617072507130)) = box12184_10_gram65_run0 := by decide +kernel

private theorem box12184_10_gram65_run : box12184_10_gram63_right.bind (run row12184Orientation.signs 27 0x64988496869486b084b064b0b4a06498b6a740b68496a675b075a0756075b0736052653264b140b184b063703270b170617072507130) = box12184_10_gram65_run0 :=
  box12184_10_gram65_run0_eq

def box12184_10_gram65 : Tree 12 := .close 27 0x64988496869486b084b064b0b4a06498b6a740b68496a675b075a0756075b0736052653264b140b184b063703270b170617072507130
private theorem box12184_10_gram65_checked : box12184_10_gram65.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram65_run (by decide +kernel)

def box12184_10_gram63 : Tree 12 := .split 93 0x649840b6849661a484b0649840b6849684b0649840b6849684b086b9649840b6849684b0b980649840b68496906286b084b086b96498b6a792b640b68496a67586b084b064b0b980906260526532904140b186b9b6a792b6b986a6756375b183a1838173653240a1a8b087b086b0b2a032a06370b170a250a13086b9a3b7b6a7b986a675b3756375b07587b3b173b073a05260526532a6b086b032a06370a25053b7b0a5b3756375a075b3a2a0526052653232a053705360a250 0 7 (150928378349553) box12184_10_gram64 box12184_10_gram65
private theorem box12184_10_gram63_checked : box12184_10_gram63.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram62_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram63_run box12184_10_gram63_left_eq box12184_10_gram63_right_eq box12184_10_gram64_checked box12184_10_gram65_checked

private def box12184_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram62_right.bind (run row12184Orientation.signs 32 0xa19691a4a1946194a94164b091b0b980a98090b691a490a4b1a2605240a1b980a9802170a130613072baa3b7b6a790b6b2a5a675b375b98063705360a250652090b6b9869062a8b086b0b6a792b6b0a5b675a6756375b3a2a0526052a6b0b2a032a0a2506520b176b175b075a0756075a05260525170))).map Grid.toRows)
private def box12184_10_gram66_run0 : Option (Grid 12) := box12184_10_gram66_run0Rows.map Grid.ofRows
private theorem box12184_10_gram66_run0_eq : (box12184_10_gram62_right.bind (run row12184Orientation.signs 32 0xa19691a4a1946194a94164b091b0b980a98090b691a490a4b1a2605240a1b980a9802170a130613072baa3b7b6a790b6b2a5a675b375b98063705360a250652090b6b9869062a8b086b0b6a792b6b0a5b675a6756375b3a2a0526052a6b0b2a032a0a2506520b176b175b075a0756075a05260525170)) = box12184_10_gram66_run0 := by decide +kernel

private def box12184_10_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram66_run0.bind (run row12184Orientation.signs 27 0xa19691a4a1946194a94164b091b0b980a98090b691a490a4b1a2605240a1b980a9802170a130613072baa3b7b6a790b6b2a5a675b375))).map Grid.toRows)
private def box12184_10_gram66_run32 : Option (Grid 12) := box12184_10_gram66_run32Rows.map Grid.ofRows
private theorem box12184_10_gram66_run32_eq : (box12184_10_gram66_run0.bind (run row12184Orientation.signs 27 0xa19691a4a1946194a94164b091b0b980a98090b691a490a4b1a2605240a1b980a9802170a130613072baa3b7b6a790b6b2a5a675b375)) = box12184_10_gram66_run32 := by decide +kernel

private theorem box12184_10_gram66_run : box12184_10_gram62_right.bind (run row12184Orientation.signs 59 0xa19691a4a1946194a94164b091b0b980a98090b691a490a4b1a2605240a1b980a9802170a130613072baa3b7b6a790b6b2a5a675b375b98063705360a250652090b6b9869062a8b086b0b6a792b6b0a5b675a6756375b3a2a0526052a6b0b2a032a0a2506520b176b175b075a0756075a05260525170) = box12184_10_gram66_run32 :=
  run_from_eq row12184Orientation.signs 32 27 0xa19691a4a1946194a94164b091b0b980a98090b691a490a4b1a2605240a1b980a9802170a130613072baa3b7b6a790b6b2a5a675b375b98063705360a250652090b6b9869062a8b086b0b6a792b6b0a5b675a6756375b3a2a0526052a6b0b2a032a0a2506520b176b175b075a0756075a05260525170 box12184_10_gram66_run0_eq (box12184_10_gram66_run32_eq)

def box12184_10_gram66 : Tree 12 := .close 59 0xa19691a4a1946194a94164b091b0b980a98090b691a490a4b1a2605240a1b980a9802170a130613072baa3b7b6a790b6b2a5a675b375b98063705360a250652090b6b9869062a8b086b0b6a792b6b0a5b675a6756375b3a2a0526052a6b0b2a032a0a2506520b176b175b075a0756075a05260525170
private theorem box12184_10_gram66_checked : box12184_10_gram66.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram66_run (by decide +kernel)

def box12184_10_gram62 : Tree 12 := .split 12 0xb2a563706170a250a0526052a25061306520a07560757130 0 5 (173455560755300) box12184_10_gram63 box12184_10_gram66
private theorem box12184_10_gram62_checked : box12184_10_gram62.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram62_run box12184_10_gram62_left_eq box12184_10_gram62_right_eq box12184_10_gram63_checked box12184_10_gram66_checked

def box12184_10_gram54 : Tree 12 := .split 1 0xa052 0 7 (140027228652221) box12184_10_gram55 box12184_10_gram62
private theorem box12184_10_gram54_checked : box12184_10_gram54.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram54_run box12184_10_gram54_left_eq box12184_10_gram54_right_eq box12184_10_gram55_checked box12184_10_gram62_checked

private def box12184_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram53_right.bind (run row12184Orientation.signs 6 0xa0526130a2b5a0756075b265))).map Grid.toRows)
private def box12184_10_gram67_run0 : Option (Grid 12) := box12184_10_gram67_run0Rows.map Grid.ofRows
private theorem box12184_10_gram67_run0_eq : (box12184_10_gram53_right.bind (run row12184Orientation.signs 6 0xa0526130a2b5a0756075b265)) = box12184_10_gram67_run0 := by decide +kernel

private theorem box12184_10_gram67_run : box12184_10_gram53_right.bind (run row12184Orientation.signs 6 0xa0526130a2b5a0756075b265) = box12184_10_gram67_run0 :=
  box12184_10_gram67_run0_eq

private def box12184_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram67_run0 0 0 0 7 (140027228652221) false).map Grid.toRows)
private def box12184_10_gram67_left : Option (Grid 12) := box12184_10_gram67_leftRows.map Grid.ofRows
private theorem box12184_10_gram67_left_eq : splitChild? row12184Orientation.signs box12184_10_gram67_run0 0 0 0 7 (140027228652221) false = box12184_10_gram67_left := by decide +kernel

private def box12184_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram67_run0 0 0 0 7 (140027228652221) true).map Grid.toRows)
private def box12184_10_gram67_right : Option (Grid 12) := box12184_10_gram67_rightRows.map Grid.ofRows
private theorem box12184_10_gram67_right_eq : splitChild? row12184Orientation.signs box12184_10_gram67_run0 0 0 0 7 (140027228652221) true = box12184_10_gram67_right := by decide +kernel

private def box12184_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram67_left.bind (run row12184Orientation.signs 3 0x617551707130))).map Grid.toRows)
private def box12184_10_gram68_run0 : Option (Grid 12) := box12184_10_gram68_run0Rows.map Grid.ofRows
private theorem box12184_10_gram68_run0_eq : (box12184_10_gram67_left.bind (run row12184Orientation.signs 3 0x617551707130)) = box12184_10_gram68_run0 := by decide +kernel

private theorem box12184_10_gram68_run : box12184_10_gram67_left.bind (run row12184Orientation.signs 3 0x617551707130) = box12184_10_gram68_run0 :=
  box12184_10_gram68_run0_eq

private def box12184_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram68_run0 0 0 0 5 (196386305661616) false).map Grid.toRows)
private def box12184_10_gram68_left : Option (Grid 12) := box12184_10_gram68_leftRows.map Grid.ofRows
private theorem box12184_10_gram68_left_eq : splitChild? row12184Orientation.signs box12184_10_gram68_run0 0 0 0 5 (196386305661616) false = box12184_10_gram68_left := by decide +kernel

private def box12184_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram68_run0 0 0 0 5 (196386305661616) true).map Grid.toRows)
private def box12184_10_gram68_right : Option (Grid 12) := box12184_10_gram68_rightRows.map Grid.ofRows
private theorem box12184_10_gram68_right_eq : splitChild? row12184Orientation.signs box12184_10_gram68_run0 0 0 0 5 (196386305661616) true = box12184_10_gram68_right := by decide +kernel

private def box12184_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram68_left.bind (run row12184Orientation.signs 32 0x536086b9b98686b0637086b9b6a7b986a6756375b1a2a0526052403186b0a250a130652086b9b986b2a5a052605286b06520b6a7b176a675b0756052a6b06170a2506520b0a5b075a075a05260522170a250725065205310))).map Grid.toRows)
private def box12184_10_gram69_run0 : Option (Grid 12) := box12184_10_gram69_run0Rows.map Grid.ofRows
private theorem box12184_10_gram69_run0_eq : (box12184_10_gram68_left.bind (run row12184Orientation.signs 32 0x536086b9b98686b0637086b9b6a7b986a6756375b1a2a0526052403186b0a250a130652086b9b986b2a5a052605286b06520b6a7b176a675b0756052a6b06170a2506520b0a5b075a075a05260522170a250725065205310)) = box12184_10_gram69_run0 := by decide +kernel

private def box12184_10_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram69_run0.bind (run row12184Orientation.signs 12 0x536086b9b98686b0637086b9b6a7b986a6756375b1a2a052))).map Grid.toRows)
private def box12184_10_gram69_run32 : Option (Grid 12) := box12184_10_gram69_run32Rows.map Grid.ofRows
private theorem box12184_10_gram69_run32_eq : (box12184_10_gram69_run0.bind (run row12184Orientation.signs 12 0x536086b9b98686b0637086b9b6a7b986a6756375b1a2a052)) = box12184_10_gram69_run32 := by decide +kernel

private theorem box12184_10_gram69_run : box12184_10_gram68_left.bind (run row12184Orientation.signs 44 0x536086b9b98686b0637086b9b6a7b986a6756375b1a2a0526052403186b0a250a130652086b9b986b2a5a052605286b06520b6a7b176a675b0756052a6b06170a2506520b0a5b075a075a05260522170a250725065205310) = box12184_10_gram69_run32 :=
  run_from_eq row12184Orientation.signs 32 12 0x536086b9b98686b0637086b9b6a7b986a6756375b1a2a0526052403186b0a250a130652086b9b986b2a5a052605286b06520b6a7b176a675b0756052a6b06170a2506520b0a5b075a075a05260522170a250725065205310 box12184_10_gram69_run0_eq (box12184_10_gram69_run32_eq)

private def box12184_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram69_run32 0 0 0 7 (129126078954889) false).map Grid.toRows)
private def box12184_10_gram69_left : Option (Grid 12) := box12184_10_gram69_leftRows.map Grid.ofRows
private theorem box12184_10_gram69_left_eq : splitChild? row12184Orientation.signs box12184_10_gram69_run32 0 0 0 7 (129126078954889) false = box12184_10_gram69_left := by decide +kernel

private def box12184_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram69_run32 0 0 0 7 (129126078954889) true).map Grid.toRows)
private def box12184_10_gram69_right : Option (Grid 12) := box12184_10_gram69_rightRows.map Grid.ofRows
private theorem box12184_10_gram69_right_eq : splitChild? row12184Orientation.signs box12184_10_gram69_run32 0 0 0 7 (129126078954889) true = box12184_10_gram69_right := by decide +kernel

private def box12184_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram69_left.bind (run row12184Orientation.signs 32 0xa64164b061706498b6a78496a67561a486946052653286b084b064b03270b6a740b68496a67580736052653264b140a1726187b086b063706170a1b7b6a7a6756375b175b075a07561b46052653264b164b0637053703270b17061705170217072507130))).map Grid.toRows)
private def box12184_10_gram70_run0 : Option (Grid 12) := box12184_10_gram70_run0Rows.map Grid.ofRows
private theorem box12184_10_gram70_run0_eq : (box12184_10_gram69_left.bind (run row12184Orientation.signs 32 0xa64164b061706498b6a78496a67561a486946052653286b084b064b03270b6a740b68496a67580736052653264b140a1726187b086b063706170a1b7b6a7a6756375b175b075a07561b46052653264b164b0637053703270b17061705170217072507130)) = box12184_10_gram70_run0 := by decide +kernel

private def box12184_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram70_run0.bind (run row12184Orientation.signs 18 0xa64164b061706498b6a78496a67561a486946052653286b084b064b03270b6a740b68496))).map Grid.toRows)
private def box12184_10_gram70_run32 : Option (Grid 12) := box12184_10_gram70_run32Rows.map Grid.ofRows
private theorem box12184_10_gram70_run32_eq : (box12184_10_gram70_run0.bind (run row12184Orientation.signs 18 0xa64164b061706498b6a78496a67561a486946052653286b084b064b03270b6a740b68496)) = box12184_10_gram70_run32 := by decide +kernel

private theorem box12184_10_gram70_run : box12184_10_gram69_left.bind (run row12184Orientation.signs 50 0xa64164b061706498b6a78496a67561a486946052653286b084b064b03270b6a740b68496a67580736052653264b140a1726187b086b063706170a1b7b6a7a6756375b175b075a07561b46052653264b164b0637053703270b17061705170217072507130) = box12184_10_gram70_run32 :=
  run_from_eq row12184Orientation.signs 32 18 0xa64164b061706498b6a78496a67561a486946052653286b084b064b03270b6a740b68496a67580736052653264b140a1726187b086b063706170a1b7b6a7a6756375b175b075a07561b46052653264b164b0637053703270b17061705170217072507130 box12184_10_gram70_run0_eq (box12184_10_gram70_run32_eq)

def box12184_10_gram70 : Tree 12 := .close 50 0xa64164b061706498b6a78496a67561a486946052653286b084b064b03270b6a740b68496a67580736052653264b140a1726187b086b063706170a1b7b6a7a6756375b175b075a07561b46052653264b164b0637053703270b17061705170217072507130
private theorem box12184_10_gram70_checked : box12184_10_gram70.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram70_run (by decide +kernel)

private def box12184_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram69_right.bind (run row12184Orientation.signs 32 0xa176a67561a4a164a142653264b0b4a06370327061702170531072ba6498a1b7b6a742b640b68496a2b5b2a5a675b164a052605264b140b186b084b0b2a042a0b17061705170a2506520b6a740b65176a675b075a075607561b46052653264b140b164b0637053703270b170617072507130))).map Grid.toRows)
private def box12184_10_gram71_run0 : Option (Grid 12) := box12184_10_gram71_run0Rows.map Grid.ofRows
private theorem box12184_10_gram71_run0_eq : (box12184_10_gram69_right.bind (run row12184Orientation.signs 32 0xa176a67561a4a164a142653264b0b4a06370327061702170531072ba6498a1b7b6a742b640b68496a2b5b2a5a675b164a052605264b140b186b084b0b2a042a0b17061705170a2506520b6a740b65176a675b075a075607561b46052653264b140b164b0637053703270b170617072507130)) = box12184_10_gram71_run0 := by decide +kernel

private def box12184_10_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram71_run0.bind (run row12184Orientation.signs 25 0xa176a67561a4a164a142653264b0b4a06370327061702170531072ba6498a1b7b6a742b640b68496a2b5b2a5a675b164a052))).map Grid.toRows)
private def box12184_10_gram71_run32 : Option (Grid 12) := box12184_10_gram71_run32Rows.map Grid.ofRows
private theorem box12184_10_gram71_run32_eq : (box12184_10_gram71_run0.bind (run row12184Orientation.signs 25 0xa176a67561a4a164a142653264b0b4a06370327061702170531072ba6498a1b7b6a742b640b68496a2b5b2a5a675b164a052)) = box12184_10_gram71_run32 := by decide +kernel

private theorem box12184_10_gram71_run : box12184_10_gram69_right.bind (run row12184Orientation.signs 57 0xa176a67561a4a164a142653264b0b4a06370327061702170531072ba6498a1b7b6a742b640b68496a2b5b2a5a675b164a052605264b140b186b084b0b2a042a0b17061705170a2506520b6a740b65176a675b075a075607561b46052653264b140b164b0637053703270b170617072507130) = box12184_10_gram71_run32 :=
  run_from_eq row12184Orientation.signs 32 25 0xa176a67561a4a164a142653264b0b4a06370327061702170531072ba6498a1b7b6a742b640b68496a2b5b2a5a675b164a052605264b140b186b084b0b2a042a0b17061705170a2506520b6a740b65176a675b075a075607561b46052653264b140b164b0637053703270b170617072507130 box12184_10_gram71_run0_eq (box12184_10_gram71_run32_eq)

def box12184_10_gram71 : Tree 12 := .close 57 0xa176a67561a4a164a142653264b0b4a06370327061702170531072ba6498a1b7b6a742b640b68496a2b5b2a5a675b164a052605264b140b186b084b0b2a042a0b17061705170a2506520b6a740b65176a675b075a075607561b46052653264b140b164b0637053703270b170617072507130
private theorem box12184_10_gram71_checked : box12184_10_gram71.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram71_run (by decide +kernel)

def box12184_10_gram69 : Tree 12 := .split 44 0x536086b9b98686b0637086b9b6a7b986a6756375b1a2a0526052403186b0a250a130652086b9b986b2a5a052605286b06520b6a7b176a675b0756052a6b06170a2506520b0a5b075a075a05260522170a250725065205310 0 7 (129126078954889) box12184_10_gram70 box12184_10_gram71
private theorem box12184_10_gram69_checked : box12184_10_gram69.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram68_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram69_run box12184_10_gram69_left_eq box12184_10_gram69_right_eq box12184_10_gram70_checked box12184_10_gram71_checked

private def box12184_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram68_right.bind (run row12184Orientation.signs 32 0xb096b0a5a07590a4a96450a2a0524031432164b032a0b980a98021707250b6a742b690b6a2b572b5b2a5b0a5a675a07550a2a0526052a8b064b0b2a042a0b9806520b6a790b640b6b986a2b5b2a5b0a5a675a07550a29062a0526052403186b0b2a065204310b6a792b640b6a2b5b2a5b0a5b675a675a05260524031a6b0b2a0a2506520b075a0756075a05260526570a250))).map Grid.toRows)
private def box12184_10_gram72_run0 : Option (Grid 12) := box12184_10_gram72_run0Rows.map Grid.ofRows
private theorem box12184_10_gram72_run0_eq : (box12184_10_gram68_right.bind (run row12184Orientation.signs 32 0xb096b0a5a07590a4a96450a2a0524031432164b032a0b980a98021707250b6a742b690b6a2b572b5b2a5b0a5a675a07550a2a0526052a8b064b0b2a042a0b9806520b6a790b640b6b986a2b5b2a5b0a5a675a07550a29062a0526052403186b0b2a065204310b6a792b640b6a2b5b2a5b0a5b675a675a05260524031a6b0b2a0a2506520b075a0756075a05260526570a250)) = box12184_10_gram72_run0 := by decide +kernel

private def box12184_10_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram72_run0.bind (run row12184Orientation.signs 32 0xb096b0a5a07590a4a96450a2a0524031432164b032a0b980a98021707250b6a742b690b6a2b572b5b2a5b0a5a675a07550a2a0526052a8b064b0b2a042a0b9806520b6a790b640b6b986a2b5b2a5b0a5a675))).map Grid.toRows)
private def box12184_10_gram72_run32 : Option (Grid 12) := box12184_10_gram72_run32Rows.map Grid.ofRows
private theorem box12184_10_gram72_run32_eq : (box12184_10_gram72_run0.bind (run row12184Orientation.signs 32 0xb096b0a5a07590a4a96450a2a0524031432164b032a0b980a98021707250b6a742b690b6a2b572b5b2a5b0a5a675a07550a2a0526052a8b064b0b2a042a0b9806520b6a790b640b6b986a2b5b2a5b0a5a675)) = box12184_10_gram72_run32 := by decide +kernel

private def box12184_10_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram72_run32.bind (run row12184Orientation.signs 9 0xb096b0a5a07590a4a96450a2a05240314321))).map Grid.toRows)
private def box12184_10_gram72_run64 : Option (Grid 12) := box12184_10_gram72_run64Rows.map Grid.ofRows
private theorem box12184_10_gram72_run64_eq : (box12184_10_gram72_run32.bind (run row12184Orientation.signs 9 0xb096b0a5a07590a4a96450a2a05240314321)) = box12184_10_gram72_run64 := by decide +kernel

private theorem box12184_10_gram72_run : box12184_10_gram68_right.bind (run row12184Orientation.signs 73 0xb096b0a5a07590a4a96450a2a0524031432164b032a0b980a98021707250b6a742b690b6a2b572b5b2a5b0a5a675a07550a2a0526052a8b064b0b2a042a0b9806520b6a790b640b6b986a2b5b2a5b0a5a675a07550a29062a0526052403186b0b2a065204310b6a792b640b6a2b5b2a5b0a5b675a675a05260524031a6b0b2a0a2506520b075a0756075a05260526570a250) = box12184_10_gram72_run64 :=
  run_from_eq row12184Orientation.signs 32 41 0xb096b0a5a07590a4a96450a2a0524031432164b032a0b980a98021707250b6a742b690b6a2b572b5b2a5b0a5a675a07550a2a0526052a8b064b0b2a042a0b9806520b6a790b640b6b986a2b5b2a5b0a5a675a07550a29062a0526052403186b0b2a065204310b6a792b640b6a2b5b2a5b0a5b675a675a05260524031a6b0b2a0a2506520b075a0756075a05260526570a250 box12184_10_gram72_run0_eq (run_from_eq row12184Orientation.signs 32 9 0xb096b0a5a07590a4a96450a2a0524031432164b032a0b980a98021707250b6a742b690b6a2b572b5b2a5b0a5a675a07550a2a0526052a8b064b0b2a042a0b9806520b6a790b640b6b986a2b5b2a5b0a5a675 box12184_10_gram72_run32_eq (box12184_10_gram72_run64_eq))

def box12184_10_gram72 : Tree 12 := .close 73 0xb096b0a5a07590a4a96450a2a0524031432164b032a0b980a98021707250b6a742b690b6a2b572b5b2a5b0a5a675a07550a2a0526052a8b064b0b2a042a0b9806520b6a790b640b6b986a2b5b2a5b0a5a675a07550a29062a0526052403186b0b2a065204310b6a792b640b6a2b5b2a5b0a5b675a675a05260524031a6b0b2a0a2506520b075a0756075a05260526570a250
private theorem box12184_10_gram72_checked : box12184_10_gram72.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram72_run (by decide +kernel)

def box12184_10_gram68 : Tree 12 := .split 3 0x617551707130 0 5 (196386305661616) box12184_10_gram69 box12184_10_gram72
private theorem box12184_10_gram68_checked : box12184_10_gram68.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram67_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram68_run box12184_10_gram68_left_eq box12184_10_gram68_right_eq box12184_10_gram69_checked box12184_10_gram72_checked

private def box12184_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram67_right.bind (run row12184Orientation.signs 11 0xa570a052a250a0755062a052a250a0756075a052a250))).map Grid.toRows)
private def box12184_10_gram73_run0 : Option (Grid 12) := box12184_10_gram73_run0Rows.map Grid.ofRows
private theorem box12184_10_gram73_run0_eq : (box12184_10_gram67_right.bind (run row12184Orientation.signs 11 0xa570a052a250a0755062a052a250a0756075a052a250)) = box12184_10_gram73_run0 := by decide +kernel

private theorem box12184_10_gram73_run : box12184_10_gram67_right.bind (run row12184Orientation.signs 11 0xa570a052a250a0755062a052a250a0756075a052a250) = box12184_10_gram73_run0 :=
  box12184_10_gram73_run0_eq

def box12184_10_gram73 : Tree 12 := .close 11 0xa570a052a250a0755062a052a250a0756075a052a250
private theorem box12184_10_gram73_checked : box12184_10_gram73.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram73_run (by decide +kernel)

def box12184_10_gram67 : Tree 12 := .split 6 0xa0526130a2b5a0756075b265 0 7 (140027228652221) box12184_10_gram68 box12184_10_gram73
private theorem box12184_10_gram67_checked : box12184_10_gram67.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram67_run box12184_10_gram67_left_eq box12184_10_gram67_right_eq box12184_10_gram68_checked box12184_10_gram73_checked

def box12184_10_gram53 : Tree 12 := .split 1 0x6370 0 5 (184920933208458) box12184_10_gram54 box12184_10_gram67
theorem box12184_10_gram53_checked : box12184_10_gram53.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram53_run box12184_10_gram53_left_eq box12184_10_gram53_right_eq box12184_10_gram54_checked box12184_10_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
