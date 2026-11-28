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
private theorem box12184_10_gram33_run : box12184_10_gram32_left.bind (run row12184Orientation.signs 0 0x0) = box12184_10_gram32_left :=
  run_from_zero row12184Orientation.signs 0 box12184_10_gram32_left

private def box12184_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram32_left 0 0 0 7 (163038303686166) false).map Grid.toRows)
private def box12184_10_gram33_left : Option (Grid 12) := box12184_10_gram33_leftRows.map Grid.ofRows
private theorem box12184_10_gram33_left_eq : splitChild? row12184Orientation.signs box12184_10_gram32_left 0 0 0 7 (163038303686166) false = box12184_10_gram33_left := by decide +kernel

private def box12184_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram32_left 0 0 0 7 (163038303686166) true).map Grid.toRows)
private def box12184_10_gram33_right : Option (Grid 12) := box12184_10_gram33_rightRows.map Grid.ofRows
private theorem box12184_10_gram33_right_eq : splitChild? row12184Orientation.signs box12184_10_gram32_left 0 0 0 7 (163038303686166) true = box12184_10_gram33_right := by decide +kernel

private theorem box12184_10_gram34_run : box12184_10_gram33_left.bind (run row12184Orientation.signs 0 0x0) = box12184_10_gram33_left :=
  run_from_zero row12184Orientation.signs 0 box12184_10_gram33_left

private def box12184_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram33_left 0 0 0 5 (139059443395827) false).map Grid.toRows)
private def box12184_10_gram34_left : Option (Grid 12) := box12184_10_gram34_leftRows.map Grid.ofRows
private theorem box12184_10_gram34_left_eq : splitChild? row12184Orientation.signs box12184_10_gram33_left 0 0 0 5 (139059443395827) false = box12184_10_gram34_left := by decide +kernel

private def box12184_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram33_left 0 0 0 5 (139059443395827) true).map Grid.toRows)
private def box12184_10_gram34_right : Option (Grid 12) := box12184_10_gram34_rightRows.map Grid.ofRows
private theorem box12184_10_gram34_right_eq : splitChild? row12184Orientation.signs box12184_10_gram33_left 0 0 0 5 (139059443395827) true = box12184_10_gram34_right := by decide +kernel

private def box12184_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram34_left.bind (run row12184Orientation.signs 7 0x705353105120217072baa2757250))).map Grid.toRows)
private def box12184_10_gram35_run0 : Option (Grid 12) := box12184_10_gram35_run0Rows.map Grid.ofRows
private theorem box12184_10_gram35_run0_eq : (box12184_10_gram34_left.bind (run row12184Orientation.signs 7 0x705353105120217072baa2757250)) = box12184_10_gram35_run0 := by decide +kernel

private theorem box12184_10_gram35_run : box12184_10_gram34_left.bind (run row12184Orientation.signs 7 0x705353105120217072baa2757250) = box12184_10_gram35_run0 :=
  box12184_10_gram35_run0_eq

private def box12184_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram35_run0 0 0 0 7 (142160942043811) false).map Grid.toRows)
private def box12184_10_gram35_left : Option (Grid 12) := box12184_10_gram35_leftRows.map Grid.ofRows
private theorem box12184_10_gram35_left_eq : splitChild? row12184Orientation.signs box12184_10_gram35_run0 0 0 0 7 (142160942043811) false = box12184_10_gram35_left := by decide +kernel

private def box12184_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram35_run0 0 0 0 7 (142160942043811) true).map Grid.toRows)
private def box12184_10_gram35_right : Option (Grid 12) := box12184_10_gram35_rightRows.map Grid.ofRows
private theorem box12184_10_gram35_right_eq : splitChild? row12184Orientation.signs box12184_10_gram35_run0 0 0 0 7 (142160942043811) true = box12184_10_gram35_right := by decide +kernel

private def box12184_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram35_left.bind (run row12184Orientation.signs 9 0x105351323251537032705170217072507130))).map Grid.toRows)
private def box12184_10_gram36_run0 : Option (Grid 12) := box12184_10_gram36_run0Rows.map Grid.ofRows
private theorem box12184_10_gram36_run0_eq : (box12184_10_gram35_left.bind (run row12184Orientation.signs 9 0x105351323251537032705170217072507130)) = box12184_10_gram36_run0 := by decide +kernel

private theorem box12184_10_gram36_run : box12184_10_gram35_left.bind (run row12184Orientation.signs 9 0x105351323251537032705170217072507130) = box12184_10_gram36_run0 :=
  box12184_10_gram36_run0_eq

def box12184_10_gram36 : Tree 12 := .close 9 0x105351323251537032705170217072507130
private theorem box12184_10_gram36_checked : box12184_10_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram36_run (by decide +kernel)

private def box12184_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram35_right.bind (run row12184Orientation.signs 8 0x10535132537032705170217072507130))).map Grid.toRows)
private def box12184_10_gram37_run0 : Option (Grid 12) := box12184_10_gram37_run0Rows.map Grid.ofRows
private theorem box12184_10_gram37_run0_eq : (box12184_10_gram35_right.bind (run row12184Orientation.signs 8 0x10535132537032705170217072507130)) = box12184_10_gram37_run0 := by decide +kernel

private theorem box12184_10_gram37_run : box12184_10_gram35_right.bind (run row12184Orientation.signs 8 0x10535132537032705170217072507130) = box12184_10_gram37_run0 :=
  box12184_10_gram37_run0_eq

def box12184_10_gram37 : Tree 12 := .close 8 0x10535132537032705170217072507130
private theorem box12184_10_gram37_checked : box12184_10_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram37_run (by decide +kernel)

def box12184_10_gram35 : Tree 12 := .split 7 0x705353105120217072baa2757250 0 7 (142160942043811) box12184_10_gram36 box12184_10_gram37
private theorem box12184_10_gram35_checked : box12184_10_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram35_run box12184_10_gram35_left_eq box12184_10_gram35_right_eq box12184_10_gram36_checked box12184_10_gram37_checked

private def box12184_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram34_right.bind (run row12184Orientation.signs 4 0x5310a05260525120))).map Grid.toRows)
private def box12184_10_gram38_run0 : Option (Grid 12) := box12184_10_gram38_run0Rows.map Grid.ofRows
private theorem box12184_10_gram38_run0_eq : (box12184_10_gram34_right.bind (run row12184Orientation.signs 4 0x5310a05260525120)) = box12184_10_gram38_run0 := by decide +kernel

private theorem box12184_10_gram38_run : box12184_10_gram34_right.bind (run row12184Orientation.signs 4 0x5310a05260525120) = box12184_10_gram38_run0 :=
  box12184_10_gram38_run0_eq

private def box12184_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram38_run0 0 0 0 7 (140631616471862) false).map Grid.toRows)
private def box12184_10_gram38_left : Option (Grid 12) := box12184_10_gram38_leftRows.map Grid.ofRows
private theorem box12184_10_gram38_left_eq : splitChild? row12184Orientation.signs box12184_10_gram38_run0 0 0 0 7 (140631616471862) false = box12184_10_gram38_left := by decide +kernel

private def box12184_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram38_run0 0 0 0 7 (140631616471862) true).map Grid.toRows)
private def box12184_10_gram38_right : Option (Grid 12) := box12184_10_gram38_rightRows.map Grid.ofRows
private theorem box12184_10_gram38_right_eq : splitChild? row12184Orientation.signs box12184_10_gram38_run0 0 0 0 7 (140631616471862) true = box12184_10_gram38_right := by decide +kernel

private def box12184_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram38_left.bind (run row12184Orientation.signs 9 0x735050737053537053b7b3a5507370535370))).map Grid.toRows)
private def box12184_10_gram39_run0 : Option (Grid 12) := box12184_10_gram39_run0Rows.map Grid.ofRows
private theorem box12184_10_gram39_run0_eq : (box12184_10_gram38_left.bind (run row12184Orientation.signs 9 0x735050737053537053b7b3a5507370535370)) = box12184_10_gram39_run0 := by decide +kernel

private theorem box12184_10_gram39_run : box12184_10_gram38_left.bind (run row12184Orientation.signs 9 0x735050737053537053b7b3a5507370535370) = box12184_10_gram39_run0 :=
  box12184_10_gram39_run0_eq

def box12184_10_gram39 : Tree 12 := .close 9 0x735050737053537053b7b3a5507370535370
private theorem box12184_10_gram39_checked : box12184_10_gram39.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram39_run (by decide +kernel)

private def box12184_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram38_right.bind (run row12184Orientation.signs 32 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170725086b9b6a7b986a6756375a07560b4b183a1838173b0735073a25372536052653264b140b1a8b087b086b064b061b032a0537086b9a3b7b6a7b986b675a675b37563756175b075a075b1838173b07360735073a653a25360526532513240b187b032a05370b17086b9a3b7b986b3756375b075a07587b3b173b0735073a253653286b032a053b7b3a7a3756375b073a253b3a265325370613053106375b075b2656532403132a06370a25051205310b0a5a075607543715170217072507130))).map Grid.toRows)
private def box12184_10_gram40_run0 : Option (Grid 12) := box12184_10_gram40_run0Rows.map Grid.ofRows
private theorem box12184_10_gram40_run0_eq : (box12184_10_gram38_right.bind (run row12184Orientation.signs 32 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170725086b9b6a7b986a6756375a07560b4b183a1838173b0735073a25372536052653264b140b1a8b087b086b064b061b032a0537086b9a3b7b6a7b986b675a675b37563756175b075a075b1838173b07360735073a653a25360526532513240b187b032a05370b17086b9a3b7b986b3756375b075a07587b3b173b0735073a253653286b032a053b7b3a7a3756375b073a253b3a265325370613053106375b075b2656532403132a06370a25051205310b0a5a075607543715170217072507130)) = box12184_10_gram40_run0 := by decide +kernel

private def box12184_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram40_run0.bind (run row12184Orientation.signs 32 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170725086b9b6a7b986a6756375a07560b4b183a1838173b0735073a25372536052653264b140b1a8b087b086b064b061b032a0537086b9a3b7b6a7b986b675a675b37563756175b075a075b1838173b07360735073a653a25360526532513240b187b032a05370b17086b9a3b7b986b3756375b075a07587b3b173b0735073a253))).map Grid.toRows)
private def box12184_10_gram40_run32 : Option (Grid 12) := box12184_10_gram40_run32Rows.map Grid.ofRows
private theorem box12184_10_gram40_run32_eq : (box12184_10_gram40_run0.bind (run row12184Orientation.signs 32 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170725086b9b6a7b986a6756375a07560b4b183a1838173b0735073a25372536052653264b140b1a8b087b086b064b061b032a0537086b9a3b7b6a7b986b675a675b37563756175b075a075b1838173b07360735073a653a25360526532513240b187b032a05370b17086b9a3b7b986b3756375b075a07587b3b173b0735073a253)) = box12184_10_gram40_run32 := by decide +kernel

private def box12184_10_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram40_run32.bind (run row12184Orientation.signs 32 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170725086b9b6a7b986a6756375a07560b4b183a1838173b0735073a25372536052653264b140b1a8b087b086b064b061b032a0537086b9a3b7b6a7b986b675a675))).map Grid.toRows)
private def box12184_10_gram40_run64 : Option (Grid 12) := box12184_10_gram40_run64Rows.map Grid.ofRows
private theorem box12184_10_gram40_run64_eq : (box12184_10_gram40_run32.bind (run row12184Orientation.signs 32 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170725086b9b6a7b986a6756375a07560b4b183a1838173b0735073a25372536052653264b140b1a8b087b086b064b061b032a0537086b9a3b7b6a7b986b675a675)) = box12184_10_gram40_run64 := by decide +kernel

private def box12184_10_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram40_run64.bind (run row12184Orientation.signs 32 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170))).map Grid.toRows)
private def box12184_10_gram40_run96 : Option (Grid 12) := box12184_10_gram40_run96Rows.map Grid.ofRows
private theorem box12184_10_gram40_run96_eq : (box12184_10_gram40_run64.bind (run row12184Orientation.signs 32 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170)) = box12184_10_gram40_run96 := by decide +kernel

private def box12184_10_gram40_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram40_run96.bind (run row12184Orientation.signs 31 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694))).map Grid.toRows)
private def box12184_10_gram40_run128 : Option (Grid 12) := box12184_10_gram40_run128Rows.map Grid.ofRows
private theorem box12184_10_gram40_run128_eq : (box12184_10_gram40_run96.bind (run row12184Orientation.signs 31 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694)) = box12184_10_gram40_run128 := by decide +kernel

private theorem box12184_10_gram40_run : box12184_10_gram38_right.bind (run row12184Orientation.signs 159 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170725086b9b6a7b986a6756375a07560b4b183a1838173b0735073a25372536052653264b140b1a8b087b086b064b061b032a0537086b9a3b7b6a7b986b675a675b37563756175b075a075b1838173b07360735073a653a25360526532513240b187b032a05370b17086b9a3b7b986b3756375b075a07587b3b173b0735073a253653286b032a053b7b3a7a3756375b073a253b3a265325370613053106375b075b2656532403132a06370a25051205310b0a5a075607543715170217072507130) = box12184_10_gram40_run128 :=
  run_from_eq row12184Orientation.signs 32 127 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170725086b9b6a7b986a6756375a07560b4b183a1838173b0735073a25372536052653264b140b1a8b087b086b064b061b032a0537086b9a3b7b6a7b986b675a675b37563756175b075a075b1838173b07360735073a653a25360526532513240b187b032a05370b17086b9a3b7b986b3756375b075a07587b3b173b0735073a253653286b032a053b7b3a7a3756375b073a253b3a265325370613053106375b075b2656532403132a06370a25051205310b0a5a075607543715170217072507130 box12184_10_gram40_run0_eq (run_from_eq row12184Orientation.signs 32 95 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170725086b9b6a7b986a6756375a07560b4b183a1838173b0735073a25372536052653264b140b1a8b087b086b064b061b032a0537086b9a3b7b6a7b986b675a675b37563756175b075a075b1838173b07360735073a653a25360526532513240b187b032a05370b17086b9a3b7b986b3756375b075a07587b3b173b0735073a253 box12184_10_gram40_run32_eq (run_from_eq row12184Orientation.signs 32 63 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170725086b9b6a7b986a6756375a07560b4b183a1838173b0735073a25372536052653264b140b1a8b087b086b064b061b032a0537086b9a3b7b6a7b986b675a675 box12184_10_gram40_run64_eq (run_from_eq row12184Orientation.signs 32 31 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170 box12184_10_gram40_run96_eq (box12184_10_gram40_run128_eq))))

def box12184_10_gram40 : Tree 12 := .close 159 0x64a3a64343a26371a64164b043103210649842b640b6849642762176b2a5637560b461a4869486b084b074b064b061b06498b6a740b68496a67560b48694653286b064b06498b6a78496a675637560b4653286b084b064b086b96498b6a78496b986a6756375b07560b4a2536052653240b186b084b064b032a0b1702170725086b9b6a7b986a6756375a07560b4b183a1838173b0735073a25372536052653264b140b1a8b087b086b064b061b032a0537086b9a3b7b6a7b986b675a675b37563756175b075a075b1838173b07360735073a653a25360526532513240b187b032a05370b17086b9a3b7b986b3756375b075a07587b3b173b0735073a253653286b032a053b7b3a7a3756375b073a253b3a265325370613053106375b075b2656532403132a06370a25051205310b0a5a075607543715170217072507130
private theorem box12184_10_gram40_checked : box12184_10_gram40.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram40_run (by decide +kernel)

def box12184_10_gram38 : Tree 12 := .split 4 0x5310a05260525120 0 7 (140631616471862) box12184_10_gram39 box12184_10_gram40
private theorem box12184_10_gram38_checked : box12184_10_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram38_run box12184_10_gram38_left_eq box12184_10_gram38_right_eq box12184_10_gram39_checked box12184_10_gram40_checked

def box12184_10_gram34 : Tree 12 := .split 0 0x0 0 5 (139059443395827) box12184_10_gram35 box12184_10_gram38
private theorem box12184_10_gram34_checked : box12184_10_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram34_run box12184_10_gram34_left_eq box12184_10_gram34_right_eq box12184_10_gram35_checked box12184_10_gram38_checked

private theorem box12184_10_gram41_run : box12184_10_gram33_right.bind (run row12184Orientation.signs 0 0x0) = box12184_10_gram33_right :=
  run_from_zero row12184Orientation.signs 0 box12184_10_gram33_right

private def box12184_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram33_right 0 0 0 5 (139059443395827) false).map Grid.toRows)
private def box12184_10_gram41_left : Option (Grid 12) := box12184_10_gram41_leftRows.map Grid.ofRows
private theorem box12184_10_gram41_left_eq : splitChild? row12184Orientation.signs box12184_10_gram33_right 0 0 0 5 (139059443395827) false = box12184_10_gram41_left := by decide +kernel

private def box12184_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram33_right 0 0 0 5 (139059443395827) true).map Grid.toRows)
private def box12184_10_gram41_right : Option (Grid 12) := box12184_10_gram41_rightRows.map Grid.ofRows
private theorem box12184_10_gram41_right_eq : splitChild? row12184Orientation.signs box12184_10_gram33_right 0 0 0 5 (139059443395827) true = box12184_10_gram41_right := by decide +kernel

private def box12184_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram41_left.bind (run row12184Orientation.signs 16 0x53b7b375b3a232a05320b2a5a25332a0a2533250531032a051a0a250a130a075))).map Grid.toRows)
private def box12184_10_gram42_run0 : Option (Grid 12) := box12184_10_gram42_run0Rows.map Grid.ofRows
private theorem box12184_10_gram42_run0_eq : (box12184_10_gram41_left.bind (run row12184Orientation.signs 16 0x53b7b375b3a232a05320b2a5a25332a0a2533250531032a051a0a250a130a075)) = box12184_10_gram42_run0 := by decide +kernel

private theorem box12184_10_gram42_run : box12184_10_gram41_left.bind (run row12184Orientation.signs 16 0x53b7b375b3a232a05320b2a5a25332a0a2533250531032a051a0a250a130a075) = box12184_10_gram42_run0 :=
  box12184_10_gram42_run0_eq

private def box12184_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram42_run0 0 0 0 7 (185444990900470) false).map Grid.toRows)
private def box12184_10_gram42_left : Option (Grid 12) := box12184_10_gram42_leftRows.map Grid.ofRows
private theorem box12184_10_gram42_left_eq : splitChild? row12184Orientation.signs box12184_10_gram42_run0 0 0 0 7 (185444990900470) false = box12184_10_gram42_left := by decide +kernel

private def box12184_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram42_run0 0 0 0 7 (185444990900470) true).map Grid.toRows)
private def box12184_10_gram42_right : Option (Grid 12) := box12184_10_gram42_rightRows.map Grid.ofRows
private theorem box12184_10_gram42_right_eq : splitChild? row12184Orientation.signs box12184_10_gram42_run0 0 0 0 7 (185444990900470) true = box12184_10_gram42_right := by decide +kernel

private def box12184_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram42_left.bind (run row12184Orientation.signs 3 0x735050735370))).map Grid.toRows)
private def box12184_10_gram43_run0 : Option (Grid 12) := box12184_10_gram43_run0Rows.map Grid.ofRows
private theorem box12184_10_gram43_run0_eq : (box12184_10_gram42_left.bind (run row12184Orientation.signs 3 0x735050735370)) = box12184_10_gram43_run0 := by decide +kernel

private theorem box12184_10_gram43_run : box12184_10_gram42_left.bind (run row12184Orientation.signs 3 0x735050735370) = box12184_10_gram43_run0 :=
  box12184_10_gram43_run0_eq

def box12184_10_gram43 : Tree 12 := .close 3 0x735050735370
private theorem box12184_10_gram43_checked : box12184_10_gram43.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram43_run (by decide +kernel)

private def box12184_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram42_right.bind (run row12184Orientation.signs 32 0x86b992b8a3b7b6a754b6b986b2a5a675b3756375b175b06582a380a3b073a25360536532613240b186b032a021305320512086b9a3b7b6a7b986a675b3756375b065a2536053653286b032a02130532086b96375b06580a3b073a2536053653232a0a3b7b6a7a675b3756375a25365325320b17332a0b3756375a253653240a132a05320b1756175a2536152a63232a063705130a3b7b375a0756075a253517071305320))).map Grid.toRows)
private def box12184_10_gram44_run0 : Option (Grid 12) := box12184_10_gram44_run0Rows.map Grid.ofRows
private theorem box12184_10_gram44_run0_eq : (box12184_10_gram42_right.bind (run row12184Orientation.signs 32 0x86b992b8a3b7b6a754b6b986b2a5a675b3756375b175b06582a380a3b073a25360536532613240b186b032a021305320512086b9a3b7b6a7b986a675b3756375b065a2536053653286b032a02130532086b96375b06580a3b073a2536053653232a0a3b7b6a7a675b3756375a25365325320b17332a0b3756375a253653240a132a05320b1756175a2536152a63232a063705130a3b7b375a0756075a253517071305320)) = box12184_10_gram44_run0 := by decide +kernel

private def box12184_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram44_run0.bind (run row12184Orientation.signs 32 0x86b992b8a3b7b6a754b6b986b2a5a675b3756375b175b06582a380a3b073a25360536532613240b186b032a021305320512086b9a3b7b6a7b986a675b3756375b065a2536053653286b032a02130532086b96375b06580a3b073a2536053653232a0a3b7))).map Grid.toRows)
private def box12184_10_gram44_run32 : Option (Grid 12) := box12184_10_gram44_run32Rows.map Grid.ofRows
private theorem box12184_10_gram44_run32_eq : (box12184_10_gram44_run0.bind (run row12184Orientation.signs 32 0x86b992b8a3b7b6a754b6b986b2a5a675b3756375b175b06582a380a3b073a25360536532613240b186b032a021305320512086b9a3b7b6a7b986a675b3756375b065a2536053653286b032a02130532086b96375b06580a3b073a2536053653232a0a3b7)) = box12184_10_gram44_run32 := by decide +kernel

private def box12184_10_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram44_run32.bind (run row12184Orientation.signs 18 0x86b992b8a3b7b6a754b6b986b2a5a675b3756375b175b06582a380a3b073a25360536532))).map Grid.toRows)
private def box12184_10_gram44_run64 : Option (Grid 12) := box12184_10_gram44_run64Rows.map Grid.ofRows
private theorem box12184_10_gram44_run64_eq : (box12184_10_gram44_run32.bind (run row12184Orientation.signs 18 0x86b992b8a3b7b6a754b6b986b2a5a675b3756375b175b06582a380a3b073a25360536532)) = box12184_10_gram44_run64 := by decide +kernel

private theorem box12184_10_gram44_run : box12184_10_gram42_right.bind (run row12184Orientation.signs 82 0x86b992b8a3b7b6a754b6b986b2a5a675b3756375b175b06582a380a3b073a25360536532613240b186b032a021305320512086b9a3b7b6a7b986a675b3756375b065a2536053653286b032a02130532086b96375b06580a3b073a2536053653232a0a3b7b6a7a675b3756375a25365325320b17332a0b3756375a253653240a132a05320b1756175a2536152a63232a063705130a3b7b375a0756075a253517071305320) = box12184_10_gram44_run64 :=
  run_from_eq row12184Orientation.signs 32 50 0x86b992b8a3b7b6a754b6b986b2a5a675b3756375b175b06582a380a3b073a25360536532613240b186b032a021305320512086b9a3b7b6a7b986a675b3756375b065a2536053653286b032a02130532086b96375b06580a3b073a2536053653232a0a3b7b6a7a675b3756375a25365325320b17332a0b3756375a253653240a132a05320b1756175a2536152a63232a063705130a3b7b375a0756075a253517071305320 box12184_10_gram44_run0_eq (run_from_eq row12184Orientation.signs 32 18 0x86b992b8a3b7b6a754b6b986b2a5a675b3756375b175b06582a380a3b073a25360536532613240b186b032a021305320512086b9a3b7b6a7b986a675b3756375b065a2536053653286b032a02130532086b96375b06580a3b073a2536053653232a0a3b7 box12184_10_gram44_run32_eq (box12184_10_gram44_run64_eq))

private def box12184_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram44_run64 0 0 0 5 (127594070942669) false).map Grid.toRows)
private def box12184_10_gram44_left : Option (Grid 12) := box12184_10_gram44_leftRows.map Grid.ofRows
private theorem box12184_10_gram44_left_eq : splitChild? row12184Orientation.signs box12184_10_gram44_run64 0 0 0 5 (127594070942669) false = box12184_10_gram44_left := by decide +kernel

private def box12184_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram44_run64 0 0 0 5 (127594070942669) true).map Grid.toRows)
private def box12184_10_gram44_right : Option (Grid 12) := box12184_10_gram44_rightRows.map Grid.ofRows
private theorem box12184_10_gram44_right_eq : splitChild? row12184Orientation.signs box12184_10_gram44_run64 0 0 0 5 (127594070942669) true = box12184_10_gram44_right := by decide +kernel

private def box12184_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram44_left.bind (run row12184Orientation.signs 32 0xa194a164615454636532a132613264b1b4a054a0a98021305120431032106498b6a791b690b68496b98686b5b0a5a675637561a485a3b073a253a053605390626532a132613264b14051a8b084a054a02130532061205120321086b9a3b7a1b7b6a754b6b986a675b3756375b1756175b06580a3b073a053653264b1405186b054a032a021505130213053205120))).map Grid.toRows)
private def box12184_10_gram45_run0 : Option (Grid 12) := box12184_10_gram45_run0Rows.map Grid.ofRows
private theorem box12184_10_gram45_run0_eq : (box12184_10_gram44_left.bind (run row12184Orientation.signs 32 0xa194a164615454636532a132613264b1b4a054a0a98021305120431032106498b6a791b690b68496b98686b5b0a5a675637561a485a3b073a253a053605390626532a132613264b14051a8b084a054a02130532061205120321086b9a3b7a1b7b6a754b6b986a675b3756375b1756175b06580a3b073a053653264b1405186b054a032a021505130213053205120)) = box12184_10_gram45_run0 := by decide +kernel

private def box12184_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram45_run0.bind (run row12184Orientation.signs 32 0xa194a164615454636532a132613264b1b4a054a0a98021305120431032106498b6a791b690b68496b98686b5b0a5a675637561a485a3b073a253a053605390626532a132613264b14051a8b084a0))).map Grid.toRows)
private def box12184_10_gram45_run32 : Option (Grid 12) := box12184_10_gram45_run32Rows.map Grid.ofRows
private theorem box12184_10_gram45_run32_eq : (box12184_10_gram45_run0.bind (run row12184Orientation.signs 32 0xa194a164615454636532a132613264b1b4a054a0a98021305120431032106498b6a791b690b68496b98686b5b0a5a675637561a485a3b073a253a053605390626532a132613264b14051a8b084a0)) = box12184_10_gram45_run32 := by decide +kernel

private def box12184_10_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram45_run32.bind (run row12184Orientation.signs 7 0xa194a164615454636532a1326132))).map Grid.toRows)
private def box12184_10_gram45_run64 : Option (Grid 12) := box12184_10_gram45_run64Rows.map Grid.ofRows
private theorem box12184_10_gram45_run64_eq : (box12184_10_gram45_run32.bind (run row12184Orientation.signs 7 0xa194a164615454636532a1326132)) = box12184_10_gram45_run64 := by decide +kernel

private theorem box12184_10_gram45_run : box12184_10_gram44_left.bind (run row12184Orientation.signs 71 0xa194a164615454636532a132613264b1b4a054a0a98021305120431032106498b6a791b690b68496b98686b5b0a5a675637561a485a3b073a253a053605390626532a132613264b14051a8b084a054a02130532061205120321086b9a3b7a1b7b6a754b6b986a675b3756375b1756175b06580a3b073a053653264b1405186b054a032a021505130213053205120) = box12184_10_gram45_run64 :=
  run_from_eq row12184Orientation.signs 32 39 0xa194a164615454636532a132613264b1b4a054a0a98021305120431032106498b6a791b690b68496b98686b5b0a5a675637561a485a3b073a253a053605390626532a132613264b14051a8b084a054a02130532061205120321086b9a3b7a1b7b6a754b6b986a675b3756375b1756175b06580a3b073a053653264b1405186b054a032a021505130213053205120 box12184_10_gram45_run0_eq (run_from_eq row12184Orientation.signs 32 7 0xa194a164615454636532a132613264b1b4a054a0a98021305120431032106498b6a791b690b68496b98686b5b0a5a675637561a485a3b073a253a053605390626532a132613264b14051a8b084a0 box12184_10_gram45_run32_eq (box12184_10_gram45_run64_eq))

def box12184_10_gram45 : Tree 12 := .close 71 0xa194a164615454636532a132613264b1b4a054a0a98021305120431032106498b6a791b690b68496b98686b5b0a5a675637561a485a3b073a253a053605390626532a132613264b14051a8b084a054a02130532061205120321086b9a3b7a1b7b6a754b6b986a675b3756375b1756175b06580a3b073a053653264b1405186b054a032a021505130213053205120
private theorem box12184_10_gram45_checked : box12184_10_gram45.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram45_run (by decide +kernel)

private def box12184_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram44_right.bind (run row12184Orientation.signs 32 0x5096958686b560b495a490a48694b073653264b1403185a0b4a084a054a043a032a08490a980a9406130532043106498a3b7b6a795b685b654b690b68496a675b3756375b17561b490a480a3b073a2536053653264b140b1a8b086b0b4a084a053a032a0b980a9806150512086b9a3b7b6a7b986b0a5a675b3756375b175a07561b480a3b073a25360539062a0526052653264b140b186b032a05130213053205120))).map Grid.toRows)
private def box12184_10_gram46_run0 : Option (Grid 12) := box12184_10_gram46_run0Rows.map Grid.ofRows
private theorem box12184_10_gram46_run0_eq : (box12184_10_gram44_right.bind (run row12184Orientation.signs 32 0x5096958686b560b495a490a48694b073653264b1403185a0b4a084a054a043a032a08490a980a9406130532043106498a3b7b6a795b685b654b690b68496a675b3756375b17561b490a480a3b073a2536053653264b140b1a8b086b0b4a084a053a032a0b980a9806150512086b9a3b7b6a7b986b0a5a675b3756375b175a07561b480a3b073a25360539062a0526052653264b140b186b032a05130213053205120)) = box12184_10_gram46_run0 := by decide +kernel

private def box12184_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram46_run0.bind (run row12184Orientation.signs 32 0x5096958686b560b495a490a48694b073653264b1403185a0b4a084a054a043a032a08490a980a9406130532043106498a3b7b6a795b685b654b690b68496a675b3756375b17561b490a480a3b073a2536053653264b140b1a8b086b0b4a084a053a0))).map Grid.toRows)
private def box12184_10_gram46_run32 : Option (Grid 12) := box12184_10_gram46_run32Rows.map Grid.ofRows
private theorem box12184_10_gram46_run32_eq : (box12184_10_gram46_run0.bind (run row12184Orientation.signs 32 0x5096958686b560b495a490a48694b073653264b1403185a0b4a084a054a043a032a08490a980a9406130532043106498a3b7b6a795b685b654b690b68496a675b3756375b17561b490a480a3b073a2536053653264b140b1a8b086b0b4a084a053a0)) = box12184_10_gram46_run32 := by decide +kernel

private def box12184_10_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram46_run32.bind (run row12184Orientation.signs 17 0x5096958686b560b495a490a48694b073653264b1403185a0b4a084a054a043a032a0))).map Grid.toRows)
private def box12184_10_gram46_run64 : Option (Grid 12) := box12184_10_gram46_run64Rows.map Grid.ofRows
private theorem box12184_10_gram46_run64_eq : (box12184_10_gram46_run32.bind (run row12184Orientation.signs 17 0x5096958686b560b495a490a48694b073653264b1403185a0b4a084a054a043a032a0)) = box12184_10_gram46_run64 := by decide +kernel

private theorem box12184_10_gram46_run : box12184_10_gram44_right.bind (run row12184Orientation.signs 81 0x5096958686b560b495a490a48694b073653264b1403185a0b4a084a054a043a032a08490a980a9406130532043106498a3b7b6a795b685b654b690b68496a675b3756375b17561b490a480a3b073a2536053653264b140b1a8b086b0b4a084a053a032a0b980a9806150512086b9a3b7b6a7b986b0a5a675b3756375b175a07561b480a3b073a25360539062a0526052653264b140b186b032a05130213053205120) = box12184_10_gram46_run64 :=
  run_from_eq row12184Orientation.signs 32 49 0x5096958686b560b495a490a48694b073653264b1403185a0b4a084a054a043a032a08490a980a9406130532043106498a3b7b6a795b685b654b690b68496a675b3756375b17561b490a480a3b073a2536053653264b140b1a8b086b0b4a084a053a032a0b980a9806150512086b9a3b7b6a7b986b0a5a675b3756375b175a07561b480a3b073a25360539062a0526052653264b140b186b032a05130213053205120 box12184_10_gram46_run0_eq (run_from_eq row12184Orientation.signs 32 17 0x5096958686b560b495a490a48694b073653264b1403185a0b4a084a054a043a032a08490a980a9406130532043106498a3b7b6a795b685b654b690b68496a675b3756375b17561b490a480a3b073a2536053653264b140b1a8b086b0b4a084a053a0 box12184_10_gram46_run32_eq (box12184_10_gram46_run64_eq))

def box12184_10_gram46 : Tree 12 := .close 81 0x5096958686b560b495a490a48694b073653264b1403185a0b4a084a054a043a032a08490a980a9406130532043106498a3b7b6a795b685b654b690b68496a675b3756375b17561b490a480a3b073a2536053653264b140b1a8b086b0b4a084a053a032a0b980a9806150512086b9a3b7b6a7b986b0a5a675b3756375b175a07561b480a3b073a25360539062a0526052653264b140b186b032a05130213053205120
private theorem box12184_10_gram46_checked : box12184_10_gram46.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram46_run (by decide +kernel)

def box12184_10_gram44 : Tree 12 := .split 82 0x86b992b8a3b7b6a754b6b986b2a5a675b3756375b175b06582a380a3b073a25360536532613240b186b032a021305320512086b9a3b7b6a7b986a675b3756375b065a2536053653286b032a02130532086b96375b06580a3b073a2536053653232a0a3b7b6a7a675b3756375a25365325320b17332a0b3756375a253653240a132a05320b1756175a2536152a63232a063705130a3b7b375a0756075a253517071305320 0 5 (127594070942669) box12184_10_gram45 box12184_10_gram46
private theorem box12184_10_gram44_checked : box12184_10_gram44.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram44_run box12184_10_gram44_left_eq box12184_10_gram44_right_eq box12184_10_gram45_checked box12184_10_gram46_checked

def box12184_10_gram42 : Tree 12 := .split 16 0x53b7b375b3a232a05320b2a5a25332a0a2533250531032a051a0a250a130a075 0 7 (185444990900470) box12184_10_gram43 box12184_10_gram44
private theorem box12184_10_gram42_checked : box12184_10_gram42.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram42_run box12184_10_gram42_left_eq box12184_10_gram42_right_eq box12184_10_gram43_checked box12184_10_gram44_checked

private def box12184_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram41_right.bind (run row12184Orientation.signs 16 0xb37553b7b3a232a0b2a5a25353a032a0531051a0a250a130a0756075a0526052))).map Grid.toRows)
private def box12184_10_gram47_run0 : Option (Grid 12) := box12184_10_gram47_run0Rows.map Grid.ofRows
private theorem box12184_10_gram47_run0_eq : (box12184_10_gram41_right.bind (run row12184Orientation.signs 16 0xb37553b7b3a232a0b2a5a25353a032a0531051a0a250a130a0756075a0526052)) = box12184_10_gram47_run0 := by decide +kernel

private theorem box12184_10_gram47_run : box12184_10_gram41_right.bind (run row12184Orientation.signs 16 0xb37553b7b3a232a0b2a5a25353a032a0531051a0a250a130a0756075a0526052) = box12184_10_gram47_run0 :=
  box12184_10_gram47_run0_eq

private def box12184_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram47_run0 0 0 0 7 (185444990900470) false).map Grid.toRows)
private def box12184_10_gram47_left : Option (Grid 12) := box12184_10_gram47_leftRows.map Grid.ofRows
private theorem box12184_10_gram47_left_eq : splitChild? row12184Orientation.signs box12184_10_gram47_run0 0 0 0 7 (185444990900470) false = box12184_10_gram47_left := by decide +kernel

private def box12184_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram47_run0 0 0 0 7 (185444990900470) true).map Grid.toRows)
private def box12184_10_gram47_right : Option (Grid 12) := box12184_10_gram47_rightRows.map Grid.ofRows
private theorem box12184_10_gram47_right_eq : splitChild? row12184Orientation.signs box12184_10_gram47_run0 0 0 0 7 (185444990900470) true = box12184_10_gram47_right := by decide +kernel

private def box12184_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram47_left.bind (run row12184Orientation.signs 13 0x86b9b98686b9b986b6a7a675a6b56375b0736532637051707130))).map Grid.toRows)
private def box12184_10_gram48_run0 : Option (Grid 12) := box12184_10_gram48_run0Rows.map Grid.ofRows
private theorem box12184_10_gram48_run0_eq : (box12184_10_gram47_left.bind (run row12184Orientation.signs 13 0x86b9b98686b9b986b6a7a675a6b56375b0736532637051707130)) = box12184_10_gram48_run0 := by decide +kernel

private theorem box12184_10_gram48_run : box12184_10_gram47_left.bind (run row12184Orientation.signs 13 0x86b9b98686b9b986b6a7a675a6b56375b0736532637051707130) = box12184_10_gram48_run0 :=
  box12184_10_gram48_run0_eq

private def box12184_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram48_run0 0 0 0 5 (150524815848985) false).map Grid.toRows)
private def box12184_10_gram48_left : Option (Grid 12) := box12184_10_gram48_leftRows.map Grid.ofRows
private theorem box12184_10_gram48_left_eq : splitChild? row12184Orientation.signs box12184_10_gram48_run0 0 0 0 5 (150524815848985) false = box12184_10_gram48_left := by decide +kernel

private def box12184_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram48_run0 0 0 0 5 (150524815848985) true).map Grid.toRows)
private def box12184_10_gram48_right : Option (Grid 12) := box12184_10_gram48_rightRows.map Grid.ofRows
private theorem box12184_10_gram48_right_eq : splitChild? row12184Orientation.signs box12184_10_gram48_run0 0 0 0 5 (150524815848985) true = box12184_10_gram48_right := by decide +kernel

private def box12184_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram48_left.bind (run row12184Orientation.signs 32 0xa164a15464a354a35463a64343a2653264b061305120431064984098b6a742b690b684964296b986b2a5a675637590a46053653286b064b084a054a032a0a980213086b96498b6a78496b986a675637580a3a25360539062653240b1a8b086b084b064b032a086b992b8b6a7b986b2a5a6756375b07582a380a3b173b073a2536053653240b140a1a8b086b032a0b130a130a3b7b6a7b0a5a675b3756375b175a075a2536053653232a053705360a2505130))).map Grid.toRows)
private def box12184_10_gram49_run0 : Option (Grid 12) := box12184_10_gram49_run0Rows.map Grid.ofRows
private theorem box12184_10_gram49_run0_eq : (box12184_10_gram48_left.bind (run row12184Orientation.signs 32 0xa164a15464a354a35463a64343a2653264b061305120431064984098b6a742b690b684964296b986b2a5a675637590a46053653286b064b084a054a032a0a980213086b96498b6a78496b986a675637580a3a25360539062653240b1a8b086b084b064b032a086b992b8b6a7b986b2a5a6756375b07582a380a3b173b073a2536053653240b140a1a8b086b032a0b130a130a3b7b6a7b0a5a675b3756375b175a075a2536053653232a053705360a2505130)) = box12184_10_gram49_run0 := by decide +kernel

private def box12184_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram49_run0.bind (run row12184Orientation.signs 32 0xa164a15464a354a35463a64343a2653264b061305120431064984098b6a742b690b684964296b986b2a5a675637590a46053653286b064b084a054a032a0a980213086b96498b6a78496b986a675637580a3a25360539062653240b1a8b086b084b064b032a086b992b8b6a7b986b2a5a675))).map Grid.toRows)
private def box12184_10_gram49_run32 : Option (Grid 12) := box12184_10_gram49_run32Rows.map Grid.ofRows
private theorem box12184_10_gram49_run32_eq : (box12184_10_gram49_run0.bind (run row12184Orientation.signs 32 0xa164a15464a354a35463a64343a2653264b061305120431064984098b6a742b690b684964296b986b2a5a675637590a46053653286b064b084a054a032a0a980213086b96498b6a78496b986a675637580a3a25360539062653240b1a8b086b084b064b032a086b992b8b6a7b986b2a5a675)) = box12184_10_gram49_run32 := by decide +kernel

private def box12184_10_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram49_run32.bind (run row12184Orientation.signs 25 0xa164a15464a354a35463a64343a2653264b061305120431064984098b6a742b690b684964296b986b2a5a675637590a46053))).map Grid.toRows)
private def box12184_10_gram49_run64 : Option (Grid 12) := box12184_10_gram49_run64Rows.map Grid.ofRows
private theorem box12184_10_gram49_run64_eq : (box12184_10_gram49_run32.bind (run row12184Orientation.signs 25 0xa164a15464a354a35463a64343a2653264b061305120431064984098b6a742b690b684964296b986b2a5a675637590a46053)) = box12184_10_gram49_run64 := by decide +kernel

private theorem box12184_10_gram49_run : box12184_10_gram48_left.bind (run row12184Orientation.signs 89 0xa164a15464a354a35463a64343a2653264b061305120431064984098b6a742b690b684964296b986b2a5a675637590a46053653286b064b084a054a032a0a980213086b96498b6a78496b986a675637580a3a25360539062653240b1a8b086b084b064b032a086b992b8b6a7b986b2a5a6756375b07582a380a3b173b073a2536053653240b140a1a8b086b032a0b130a130a3b7b6a7b0a5a675b3756375b175a075a2536053653232a053705360a2505130) = box12184_10_gram49_run64 :=
  run_from_eq row12184Orientation.signs 32 57 0xa164a15464a354a35463a64343a2653264b061305120431064984098b6a742b690b684964296b986b2a5a675637590a46053653286b064b084a054a032a0a980213086b96498b6a78496b986a675637580a3a25360539062653240b1a8b086b084b064b032a086b992b8b6a7b986b2a5a6756375b07582a380a3b173b073a2536053653240b140a1a8b086b032a0b130a130a3b7b6a7b0a5a675b3756375b175a075a2536053653232a053705360a2505130 box12184_10_gram49_run0_eq (run_from_eq row12184Orientation.signs 32 25 0xa164a15464a354a35463a64343a2653264b061305120431064984098b6a742b690b684964296b986b2a5a675637590a46053653286b064b084a054a032a0a980213086b96498b6a78496b986a675637580a3a25360539062653240b1a8b086b084b064b032a086b992b8b6a7b986b2a5a675 box12184_10_gram49_run32_eq (box12184_10_gram49_run64_eq))

def box12184_10_gram49 : Tree 12 := .close 89 0xa164a15464a354a35463a64343a2653264b061305120431064984098b6a742b690b684964296b986b2a5a675637590a46053653286b064b084a054a032a0a980213086b96498b6a78496b986a675637580a3a25360539062653240b1a8b086b084b064b032a086b992b8b6a7b986b2a5a6756375b07582a380a3b173b073a2536053653240b140a1a8b086b032a0b130a130a3b7b6a7b0a5a675b3756375b175a075a2536053653232a053705360a2505130
private theorem box12184_10_gram49_checked : box12184_10_gram49.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram49_run (by decide +kernel)

private def box12184_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram48_right.bind (run row12184Orientation.signs 32 0xb1a0b190b980a140409890b691a490a480a3b17340a1a8b084a0b980a980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0a13086b992b8a3b7b6a7b986b2a5a675b3756375b17582a380a36532a8b086b053a032a06370a250a3b7b6a7b0a5a675b375b075a0756075a0526052653232a05170a2505310))).map Grid.toRows)
private def box12184_10_gram50_run0 : Option (Grid 12) := box12184_10_gram50_run0Rows.map Grid.ofRows
private theorem box12184_10_gram50_run0_eq : (box12184_10_gram48_right.bind (run row12184Orientation.signs 32 0xb1a0b190b980a140409890b691a490a480a3b17340a1a8b084a0b980a980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0a13086b992b8a3b7b6a7b986b2a5a675b3756375b17582a380a36532a8b086b053a032a06370a250a3b7b6a7b0a5a675b375b075a0756075a0526052653232a05170a2505310)) = box12184_10_gram50_run0 := by decide +kernel

private def box12184_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram50_run0.bind (run row12184Orientation.signs 32 0xb1a0b190b980a140409890b691a490a480a3b17340a1a8b084a0b980a980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0a13086b992b8))).map Grid.toRows)
private def box12184_10_gram50_run32 : Option (Grid 12) := box12184_10_gram50_run32Rows.map Grid.ofRows
private theorem box12184_10_gram50_run32_eq : (box12184_10_gram50_run0.bind (run row12184Orientation.signs 32 0xb1a0b190b980a140409890b691a490a480a3b17340a1a8b084a0b980a980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0a13086b992b8)) = box12184_10_gram50_run32 := by decide +kernel

private theorem box12184_10_gram50_run : box12184_10_gram48_right.bind (run row12184Orientation.signs 64 0xb1a0b190b980a140409890b691a490a480a3b17340a1a8b084a0b980a980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0a13086b992b8a3b7b6a7b986b2a5a675b3756375b17582a380a36532a8b086b053a032a06370a250a3b7b6a7b0a5a675b375b075a0756075a0526052653232a05170a2505310) = box12184_10_gram50_run32 :=
  run_from_eq row12184Orientation.signs 32 32 0xb1a0b190b980a140409890b691a490a480a3b17340a1a8b084a0b980a980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0a13086b992b8a3b7b6a7b986b2a5a675b3756375b17582a380a36532a8b086b053a032a06370a250a3b7b6a7b0a5a675b375b075a0756075a0526052653232a05170a2505310 box12184_10_gram50_run0_eq (box12184_10_gram50_run32_eq)

def box12184_10_gram50 : Tree 12 := .close 64 0xb1a0b190b980a140409890b691a490a480a3b17340a1a8b084a0b980a980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0a13086b992b8a3b7b6a7b986b2a5a675b3756375b17582a380a36532a8b086b053a032a06370a250a3b7b6a7b0a5a675b375b075a0756075a0526052653232a05170a2505310
private theorem box12184_10_gram50_checked : box12184_10_gram50.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram50_run (by decide +kernel)

def box12184_10_gram48 : Tree 12 := .split 13 0x86b9b98686b9b986b6a7a675a6b56375b0736532637051707130 0 5 (150524815848985) box12184_10_gram49 box12184_10_gram50
private theorem box12184_10_gram48_checked : box12184_10_gram48.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram47_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram48_run box12184_10_gram48_left_eq box12184_10_gram48_right_eq box12184_10_gram49_checked box12184_10_gram50_checked

private def box12184_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram47_right.bind (run row12184Orientation.signs 32 0x51b771b6b19691a461a4b1a2b980a980a1306130213051206498a3b7b6a790b6b986b2a5b0a5a675b3756375b075a07580a3a25350a2536290626532a8b086b064b084a053a032a0213086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a07582a380a3a25350a25362653240a1a8b0a6b086b053a032a06370a250a130b0a7b6756375b075a075607580a3b173a073653263707130))).map Grid.toRows)
private def box12184_10_gram51_run0 : Option (Grid 12) := box12184_10_gram51_run0Rows.map Grid.ofRows
private theorem box12184_10_gram51_run0_eq : (box12184_10_gram47_right.bind (run row12184Orientation.signs 32 0x51b771b6b19691a461a4b1a2b980a980a1306130213051206498a3b7b6a790b6b986b2a5b0a5a675b3756375b075a07580a3a25350a2536290626532a8b086b064b084a053a032a0213086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a07582a380a3a25350a25362653240a1a8b0a6b086b053a032a06370a250a130b0a7b6756375b075a075607580a3b173a073653263707130)) = box12184_10_gram51_run0 := by decide +kernel

private def box12184_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram51_run0.bind (run row12184Orientation.signs 32 0x51b771b6b19691a461a4b1a2b980a980a1306130213051206498a3b7b6a790b6b986b2a5b0a5a675b3756375b075a07580a3a25350a2536290626532a8b086b064b084a053a032a0213086b992b8a3b7b6a7b0a7b986b2a5b675))).map Grid.toRows)
private def box12184_10_gram51_run32 : Option (Grid 12) := box12184_10_gram51_run32Rows.map Grid.ofRows
private theorem box12184_10_gram51_run32_eq : (box12184_10_gram51_run0.bind (run row12184Orientation.signs 32 0x51b771b6b19691a461a4b1a2b980a980a1306130213051206498a3b7b6a790b6b986b2a5b0a5a675b3756375b075a07580a3a25350a2536290626532a8b086b064b084a053a032a0213086b992b8a3b7b6a7b0a7b986b2a5b675)) = box12184_10_gram51_run32 := by decide +kernel

private def box12184_10_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram51_run32.bind (run row12184Orientation.signs 13 0x51b771b6b19691a461a4b1a2b980a980a1306130213051206498))).map Grid.toRows)
private def box12184_10_gram51_run64 : Option (Grid 12) := box12184_10_gram51_run64Rows.map Grid.ofRows
private theorem box12184_10_gram51_run64_eq : (box12184_10_gram51_run32.bind (run row12184Orientation.signs 13 0x51b771b6b19691a461a4b1a2b980a980a1306130213051206498)) = box12184_10_gram51_run64 := by decide +kernel

private theorem box12184_10_gram51_run : box12184_10_gram47_right.bind (run row12184Orientation.signs 77 0x51b771b6b19691a461a4b1a2b980a980a1306130213051206498a3b7b6a790b6b986b2a5b0a5a675b3756375b075a07580a3a25350a2536290626532a8b086b064b084a053a032a0213086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a07582a380a3a25350a25362653240a1a8b0a6b086b053a032a06370a250a130b0a7b6756375b075a075607580a3b173a073653263707130) = box12184_10_gram51_run64 :=
  run_from_eq row12184Orientation.signs 32 45 0x51b771b6b19691a461a4b1a2b980a980a1306130213051206498a3b7b6a790b6b986b2a5b0a5a675b3756375b075a07580a3a25350a2536290626532a8b086b064b084a053a032a0213086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a07582a380a3a25350a25362653240a1a8b0a6b086b053a032a06370a250a130b0a7b6756375b075a075607580a3b173a073653263707130 box12184_10_gram51_run0_eq (run_from_eq row12184Orientation.signs 32 13 0x51b771b6b19691a461a4b1a2b980a980a1306130213051206498a3b7b6a790b6b986b2a5b0a5a675b3756375b075a07580a3a25350a2536290626532a8b086b064b084a053a032a0213086b992b8a3b7b6a7b0a7b986b2a5b675 box12184_10_gram51_run32_eq (box12184_10_gram51_run64_eq))

def box12184_10_gram51 : Tree 12 := .close 77 0x51b771b6b19691a461a4b1a2b980a980a1306130213051206498a3b7b6a790b6b986b2a5b0a5a675b3756375b075a07580a3a25350a2536290626532a8b086b064b084a053a032a0213086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a07582a380a3a25350a25362653240a1a8b0a6b086b053a032a06370a250a130b0a7b6756375b075a075607580a3b173a073653263707130
private theorem box12184_10_gram51_checked : box12184_10_gram51.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram51_run (by decide +kernel)

def box12184_10_gram47 : Tree 12 := .split 16 0xb37553b7b3a232a0b2a5a25353a032a0531051a0a250a130a0756075a0526052 0 7 (185444990900470) box12184_10_gram48 box12184_10_gram51
private theorem box12184_10_gram47_checked : box12184_10_gram47.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram47_run box12184_10_gram47_left_eq box12184_10_gram47_right_eq box12184_10_gram48_checked box12184_10_gram51_checked

def box12184_10_gram41 : Tree 12 := .split 0 0x0 0 5 (139059443395827) box12184_10_gram42 box12184_10_gram47
private theorem box12184_10_gram41_checked : box12184_10_gram41.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram41_run box12184_10_gram41_left_eq box12184_10_gram41_right_eq box12184_10_gram42_checked box12184_10_gram47_checked

def box12184_10_gram33 : Tree 12 := .split 0 0x0 0 7 (163038303686166) box12184_10_gram34 box12184_10_gram41
theorem box12184_10_gram33_checked : box12184_10_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram33_run box12184_10_gram33_left_eq box12184_10_gram33_right_eq box12184_10_gram34_checked box12184_10_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
