module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds

/-! # Gram checks for row 12184 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram71_left.bind (run row12184Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12184_12_gram72_run0 : Option (Grid 12) := box12184_12_gram72_run0Rows.map Grid.ofRows
private theorem box12184_12_gram72_run0_eq : (box12184_12_gram71_left.bind (run row12184Orientation.signs 1 0xa052)) = box12184_12_gram72_run0 := by decide +kernel

private theorem box12184_12_gram72_run : box12184_12_gram71_left.bind (run row12184Orientation.signs 1 0xa052) = box12184_12_gram72_run0 :=
  box12184_12_gram72_run0_eq

private def box12184_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram72_run0 0 0 0 7 (140689205139607) false).map Grid.toRows)
private def box12184_12_gram72_left : Option (Grid 12) := box12184_12_gram72_leftRows.map Grid.ofRows
private theorem box12184_12_gram72_left_eq : splitChild? row12184Orientation.signs box12184_12_gram72_run0 0 0 0 7 (140689205139607) false = box12184_12_gram72_left := by decide +kernel

private def box12184_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram72_run0 0 0 0 7 (140689205139607) true).map Grid.toRows)
private def box12184_12_gram72_right : Option (Grid 12) := box12184_12_gram72_rightRows.map Grid.ofRows
private theorem box12184_12_gram72_right_eq : splitChild? row12184Orientation.signs box12184_12_gram72_run0 0 0 0 7 (140689205139607) true = box12184_12_gram72_right := by decide +kernel

private def box12184_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram72_left.bind (run row12184Orientation.signs 7 0x61205120b0a5a075605221707130))).map Grid.toRows)
private def box12184_12_gram73_run0 : Option (Grid 12) := box12184_12_gram73_run0Rows.map Grid.ofRows
private theorem box12184_12_gram73_run0_eq : (box12184_12_gram72_left.bind (run row12184Orientation.signs 7 0x61205120b0a5a075605221707130)) = box12184_12_gram73_run0 := by decide +kernel

private theorem box12184_12_gram73_run : box12184_12_gram72_left.bind (run row12184Orientation.signs 7 0x61205120b0a5a075605221707130) = box12184_12_gram73_run0 :=
  box12184_12_gram73_run0_eq

private def box12184_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram73_run0 0 0 0 5 (174465102095355) false).map Grid.toRows)
private def box12184_12_gram73_left : Option (Grid 12) := box12184_12_gram73_leftRows.map Grid.ofRows
private theorem box12184_12_gram73_left_eq : splitChild? row12184Orientation.signs box12184_12_gram73_run0 0 0 0 5 (174465102095355) false = box12184_12_gram73_left := by decide +kernel

private def box12184_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram73_run0 0 0 0 5 (174465102095355) true).map Grid.toRows)
private def box12184_12_gram73_right : Option (Grid 12) := box12184_12_gram73_rightRows.map Grid.ofRows
private theorem box12184_12_gram73_right_eq : splitChild? row12184Orientation.signs box12184_12_gram73_run0 0 0 0 5 (174465102095355) true = box12184_12_gram73_right := by decide +kernel

private def box12184_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram73_left.bind (run row12184Orientation.signs 30 0x61b464b061a440b1a6b064b0a1b7a675b1836052653240b140a16370b375b175b183a1838173b07387b0b3a5a375b075a07553703270517072505310))).map Grid.toRows)
private def box12184_12_gram74_run0 : Option (Grid 12) := box12184_12_gram74_run0Rows.map Grid.ofRows
private theorem box12184_12_gram74_run0_eq : (box12184_12_gram73_left.bind (run row12184Orientation.signs 30 0x61b464b061a440b1a6b064b0a1b7a675b1836052653240b140a16370b375b175b183a1838173b07387b0b3a5a375b075a07553703270517072505310)) = box12184_12_gram74_run0 := by decide +kernel

private theorem box12184_12_gram74_run : box12184_12_gram73_left.bind (run row12184Orientation.signs 30 0x61b464b061a440b1a6b064b0a1b7a675b1836052653240b140a16370b375b175b183a1838173b07387b0b3a5a375b075a07553703270517072505310) = box12184_12_gram74_run0 :=
  box12184_12_gram74_run0_eq

private def box12184_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram74_run0 0 0 0 7 (130155394428405) false).map Grid.toRows)
private def box12184_12_gram74_left : Option (Grid 12) := box12184_12_gram74_leftRows.map Grid.ofRows
private theorem box12184_12_gram74_left_eq : splitChild? row12184Orientation.signs box12184_12_gram74_run0 0 0 0 7 (130155394428405) false = box12184_12_gram74_left := by decide +kernel

private def box12184_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram74_run0 0 0 0 7 (130155394428405) true).map Grid.toRows)
private def box12184_12_gram74_right : Option (Grid 12) := box12184_12_gram74_rightRows.map Grid.ofRows
private theorem box12184_12_gram74_right_eq : splitChild? row12184Orientation.signs box12184_12_gram74_run0 0 0 0 7 (130155394428405) true = box12184_12_gram74_right := by decide +kernel

private def box12184_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram74_left.bind (run row12184Orientation.signs 32 0x107661a46072726164b021706498a1b7b6a786a78496a67561a4b183607240a17261652187b0a6b086b084b064b061702170a1b740b6a675b375b175b075a075b0738073607240b160717261652187b05370b17061705170217072507130))).map Grid.toRows)
private def box12184_12_gram75_run0 : Option (Grid 12) := box12184_12_gram75_run0Rows.map Grid.ofRows
private theorem box12184_12_gram75_run0_eq : (box12184_12_gram74_left.bind (run row12184Orientation.signs 32 0x107661a46072726164b021706498a1b7b6a786a78496a67561a4b183607240a17261652187b0a6b086b084b064b061702170a1b740b6a675b375b175b075a075b0738073607240b160717261652187b05370b17061705170217072507130)) = box12184_12_gram75_run0 := by decide +kernel

private def box12184_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram75_run0.bind (run row12184Orientation.signs 15 0x107661a46072726164b021706498a1b7b6a786a78496a67561a4b1836072))).map Grid.toRows)
private def box12184_12_gram75_run32 : Option (Grid 12) := box12184_12_gram75_run32Rows.map Grid.ofRows
private theorem box12184_12_gram75_run32_eq : (box12184_12_gram75_run0.bind (run row12184Orientation.signs 15 0x107661a46072726164b021706498a1b7b6a786a78496a67561a4b1836072)) = box12184_12_gram75_run32 := by decide +kernel

private theorem box12184_12_gram75_run : box12184_12_gram74_left.bind (run row12184Orientation.signs 47 0x107661a46072726164b021706498a1b7b6a786a78496a67561a4b183607240a17261652187b0a6b086b084b064b061702170a1b740b6a675b375b175b075a075b0738073607240b160717261652187b05370b17061705170217072507130) = box12184_12_gram75_run32 :=
  run_from_eq row12184Orientation.signs 32 15 0x107661a46072726164b021706498a1b7b6a786a78496a67561a4b183607240a17261652187b0a6b086b084b064b061702170a1b740b6a675b375b175b075a075b0738073607240b160717261652187b05370b17061705170217072507130 box12184_12_gram75_run0_eq (box12184_12_gram75_run32_eq)

def box12184_12_gram75 : Tree 12 := .close 47 0x107661a46072726164b021706498a1b7b6a786a78496a67561a4b183607240a17261652187b0a6b086b084b064b061702170a1b740b6a675b375b175b075a075b0738073607240b160717261652187b05370b17061705170217072507130
private theorem box12184_12_gram75_checked : box12184_12_gram75.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram75_run (by decide +kernel)

private def box12184_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram74_right.bind (run row12184Orientation.signs 32 0x217661a46498849686b064b084a086b9a1b7b6a7b986b675a675b18380736052653240b16071a8b087b0a6b086b032a06170a250b3756375b075a075b07380736532637053703270217072507130))).map Grid.toRows)
private def box12184_12_gram76_run0 : Option (Grid 12) := box12184_12_gram76_run0Rows.map Grid.ofRows
private theorem box12184_12_gram76_run0_eq : (box12184_12_gram74_right.bind (run row12184Orientation.signs 32 0x217661a46498849686b064b084a086b9a1b7b6a7b986b675a675b18380736052653240b16071a8b087b0a6b086b032a06170a250b3756375b075a075b07380736532637053703270217072507130)) = box12184_12_gram76_run0 := by decide +kernel

private def box12184_12_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram76_run0.bind (run row12184Orientation.signs 7 0x217661a46498849686b064b084a0))).map Grid.toRows)
private def box12184_12_gram76_run32 : Option (Grid 12) := box12184_12_gram76_run32Rows.map Grid.ofRows
private theorem box12184_12_gram76_run32_eq : (box12184_12_gram76_run0.bind (run row12184Orientation.signs 7 0x217661a46498849686b064b084a0)) = box12184_12_gram76_run32 := by decide +kernel

private theorem box12184_12_gram76_run : box12184_12_gram74_right.bind (run row12184Orientation.signs 39 0x217661a46498849686b064b084a086b9a1b7b6a7b986b675a675b18380736052653240b16071a8b087b0a6b086b032a06170a250b3756375b075a075b07380736532637053703270217072507130) = box12184_12_gram76_run32 :=
  run_from_eq row12184Orientation.signs 32 7 0x217661a46498849686b064b084a086b9a1b7b6a7b986b675a675b18380736052653240b16071a8b087b0a6b086b032a06170a250b3756375b075a075b07380736532637053703270217072507130 box12184_12_gram76_run0_eq (box12184_12_gram76_run32_eq)

def box12184_12_gram76 : Tree 12 := .close 39 0x217661a46498849686b064b084a086b9a1b7b6a7b986b675a675b18380736052653240b16071a8b087b0a6b086b032a06170a250b3756375b075a075b07380736532637053703270217072507130
private theorem box12184_12_gram76_checked : box12184_12_gram76.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram76_run (by decide +kernel)

def box12184_12_gram74 : Tree 12 := .split 30 0x61b464b061a440b1a6b064b0a1b7a675b1836052653240b140a16370b375b175b183a1838173b07387b0b3a5a375b075a07553703270517072505310 0 7 (130155394428405) box12184_12_gram75 box12184_12_gram76
private theorem box12184_12_gram74_checked : box12184_12_gram74.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram74_run box12184_12_gram74_left_eq box12184_12_gram74_right_eq box12184_12_gram75_checked box12184_12_gram76_checked

private def box12184_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram73_right.bind (run row12184Orientation.signs 16 0x6375b183a6b08170652053b7b3a5605287b0537065205310b075a07560755170))).map Grid.toRows)
private def box12184_12_gram77_run0 : Option (Grid 12) := box12184_12_gram77_run0Rows.map Grid.ofRows
private theorem box12184_12_gram77_run0_eq : (box12184_12_gram73_right.bind (run row12184Orientation.signs 16 0x6375b183a6b08170652053b7b3a5605287b0537065205310b075a07560755170)) = box12184_12_gram77_run0 := by decide +kernel

private theorem box12184_12_gram77_run : box12184_12_gram73_right.bind (run row12184Orientation.signs 16 0x6375b183a6b08170652053b7b3a5605287b0537065205310b075a07560755170) = box12184_12_gram77_run0 :=
  box12184_12_gram77_run0_eq

private def box12184_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram77_run0 0 0 0 7 (130155394428405) false).map Grid.toRows)
private def box12184_12_gram77_left : Option (Grid 12) := box12184_12_gram77_leftRows.map Grid.ofRows
private theorem box12184_12_gram77_left_eq : splitChild? row12184Orientation.signs box12184_12_gram77_run0 0 0 0 7 (130155394428405) false = box12184_12_gram77_left := by decide +kernel

private def box12184_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram77_run0 0 0 0 7 (130155394428405) true).map Grid.toRows)
private def box12184_12_gram77_right : Option (Grid 12) := box12184_12_gram77_rightRows.map Grid.ofRows
private theorem box12184_12_gram77_right_eq : splitChild? row12184Orientation.signs box12184_12_gram77_run0 0 0 0 7 (130155394428405) true = box12184_12_gram77_right := by decide +kernel

private def box12184_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram77_left.bind (run row12184Orientation.signs 32 0x605265716071652161a464988496a675653286b084b064b06370327086b9b6a740b6a675605272616521b98061702170b98661a49062605260717261652164b0617086b9b6a792b6b986a67561a490a4a964653240a186b064b06370a1b7b6a7a675b18380736052653240a187b0a6b0b2a06370a250a1b7b3756375b175b075a075605265326370537032705170217072507130))).map Grid.toRows)
private def box12184_12_gram78_run0 : Option (Grid 12) := box12184_12_gram78_run0Rows.map Grid.ofRows
private theorem box12184_12_gram78_run0_eq : (box12184_12_gram77_left.bind (run row12184Orientation.signs 32 0x605265716071652161a464988496a675653286b084b064b06370327086b9b6a740b6a675605272616521b98061702170b98661a49062605260717261652164b0617086b9b6a792b6b986a67561a490a4a964653240a186b064b06370a1b7b6a7a675b18380736052653240a187b0a6b0b2a06370a250a1b7b3756375b175b075a075605265326370537032705170217072507130)) = box12184_12_gram78_run0 := by decide +kernel

private def box12184_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram78_run0.bind (run row12184Orientation.signs 32 0x605265716071652161a464988496a675653286b084b064b06370327086b9b6a740b6a675605272616521b98061702170b98661a49062605260717261652164b0617086b9b6a792b6b986a67561a490a4a9646532))).map Grid.toRows)
private def box12184_12_gram78_run32 : Option (Grid 12) := box12184_12_gram78_run32Rows.map Grid.ofRows
private theorem box12184_12_gram78_run32_eq : (box12184_12_gram78_run0.bind (run row12184Orientation.signs 32 0x605265716071652161a464988496a675653286b084b064b06370327086b9b6a740b6a675605272616521b98061702170b98661a49062605260717261652164b0617086b9b6a792b6b986a67561a490a4a9646532)) = box12184_12_gram78_run32 := by decide +kernel

private def box12184_12_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram78_run32.bind (run row12184Orientation.signs 10 0x605265716071652161a464988496a675653286b0))).map Grid.toRows)
private def box12184_12_gram78_run64 : Option (Grid 12) := box12184_12_gram78_run64Rows.map Grid.ofRows
private theorem box12184_12_gram78_run64_eq : (box12184_12_gram78_run32.bind (run row12184Orientation.signs 10 0x605265716071652161a464988496a675653286b0)) = box12184_12_gram78_run64 := by decide +kernel

private theorem box12184_12_gram78_run : box12184_12_gram77_left.bind (run row12184Orientation.signs 74 0x605265716071652161a464988496a675653286b084b064b06370327086b9b6a740b6a675605272616521b98061702170b98661a49062605260717261652164b0617086b9b6a792b6b986a67561a490a4a964653240a186b064b06370a1b7b6a7a675b18380736052653240a187b0a6b0b2a06370a250a1b7b3756375b175b075a075605265326370537032705170217072507130) = box12184_12_gram78_run64 :=
  run_from_eq row12184Orientation.signs 32 42 0x605265716071652161a464988496a675653286b084b064b06370327086b9b6a740b6a675605272616521b98061702170b98661a49062605260717261652164b0617086b9b6a792b6b986a67561a490a4a964653240a186b064b06370a1b7b6a7a675b18380736052653240a187b0a6b0b2a06370a250a1b7b3756375b175b075a075605265326370537032705170217072507130 box12184_12_gram78_run0_eq (run_from_eq row12184Orientation.signs 32 10 0x605265716071652161a464988496a675653286b084b064b06370327086b9b6a740b6a675605272616521b98061702170b98661a49062605260717261652164b0617086b9b6a792b6b986a67561a490a4a9646532 box12184_12_gram78_run32_eq (box12184_12_gram78_run64_eq))

def box12184_12_gram78 : Tree 12 := .close 74 0x605265716071652161a464988496a675653286b084b064b06370327086b9b6a740b6a675605272616521b98061702170b98661a49062605260717261652164b0617086b9b6a792b6b986a67561a490a4a964653240a186b064b06370a1b7b6a7a675b18380736052653240a187b0a6b0b2a06370a250a1b7b3756375b175b075a075605265326370537032705170217072507130
private theorem box12184_12_gram78_checked : box12184_12_gram78.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram78_run (by decide +kernel)

private def box12184_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram77_right.bind (run row12184Orientation.signs 32 0xa194a98091b690b691a461a4904164b091b0b980a98090b640b6b980b6a7b986a675906260526532a8b086b063706170a1b792b6637590a480736052653240b140a187b0b2a06370b170a2505310a1b7b6a7a6756375b075a07560756052653263703270517072507130))).map Grid.toRows)
private def box12184_12_gram79_run0 : Option (Grid 12) := box12184_12_gram79_run0Rows.map Grid.ofRows
private theorem box12184_12_gram79_run0_eq : (box12184_12_gram77_right.bind (run row12184Orientation.signs 32 0xa194a98091b690b691a461a4904164b091b0b980a98090b640b6b980b6a7b986a675906260526532a8b086b063706170a1b792b6637590a480736052653240b140a187b0b2a06370b170a2505310a1b7b6a7a6756375b075a07560756052653263703270517072507130)) = box12184_12_gram79_run0 := by decide +kernel

private def box12184_12_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram79_run0.bind (run row12184Orientation.signs 21 0xa194a98091b690b691a461a4904164b091b0b980a98090b640b6b980b6a7b986a675906260526532a8b0))).map Grid.toRows)
private def box12184_12_gram79_run32 : Option (Grid 12) := box12184_12_gram79_run32Rows.map Grid.ofRows
private theorem box12184_12_gram79_run32_eq : (box12184_12_gram79_run0.bind (run row12184Orientation.signs 21 0xa194a98091b690b691a461a4904164b091b0b980a98090b640b6b980b6a7b986a675906260526532a8b0)) = box12184_12_gram79_run32 := by decide +kernel

private theorem box12184_12_gram79_run : box12184_12_gram77_right.bind (run row12184Orientation.signs 53 0xa194a98091b690b691a461a4904164b091b0b980a98090b640b6b980b6a7b986a675906260526532a8b086b063706170a1b792b6637590a480736052653240b140a187b0b2a06370b170a2505310a1b7b6a7a6756375b075a07560756052653263703270517072507130) = box12184_12_gram79_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0xa194a98091b690b691a461a4904164b091b0b980a98090b640b6b980b6a7b986a675906260526532a8b086b063706170a1b792b6637590a480736052653240b140a187b0b2a06370b170a2505310a1b7b6a7a6756375b075a07560756052653263703270517072507130 box12184_12_gram79_run0_eq (box12184_12_gram79_run32_eq)

def box12184_12_gram79 : Tree 12 := .close 53 0xa194a98091b690b691a461a4904164b091b0b980a98090b640b6b980b6a7b986a675906260526532a8b086b063706170a1b792b6637590a480736052653240b140a187b0b2a06370b170a2505310a1b7b6a7a6756375b075a07560756052653263703270517072507130
private theorem box12184_12_gram79_checked : box12184_12_gram79.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram79_run (by decide +kernel)

def box12184_12_gram77 : Tree 12 := .split 16 0x6375b183a6b08170652053b7b3a5605287b0537065205310b075a07560755170 0 7 (130155394428405) box12184_12_gram78 box12184_12_gram79
private theorem box12184_12_gram77_checked : box12184_12_gram77.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram73_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram77_run box12184_12_gram77_left_eq box12184_12_gram77_right_eq box12184_12_gram78_checked box12184_12_gram79_checked

def box12184_12_gram73 : Tree 12 := .split 7 0x61205120b0a5a075605221707130 0 5 (174465102095355) box12184_12_gram74 box12184_12_gram77
private theorem box12184_12_gram73_checked : box12184_12_gram73.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram72_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram73_run box12184_12_gram73_left_eq box12184_12_gram73_right_eq box12184_12_gram74_checked box12184_12_gram77_checked

private def box12184_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram72_right.bind (run row12184Orientation.signs 10 0x6370617063756052613065206075605263707130))).map Grid.toRows)
private def box12184_12_gram80_run0 : Option (Grid 12) := box12184_12_gram80_run0Rows.map Grid.ofRows
private theorem box12184_12_gram80_run0_eq : (box12184_12_gram72_right.bind (run row12184Orientation.signs 10 0x6370617063756052613065206075605263707130)) = box12184_12_gram80_run0 := by decide +kernel

private theorem box12184_12_gram80_run : box12184_12_gram72_right.bind (run row12184Orientation.signs 10 0x6370617063756052613065206075605263707130) = box12184_12_gram80_run0 :=
  box12184_12_gram80_run0_eq

private def box12184_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram80_run0 0 0 0 5 (174465102095355) false).map Grid.toRows)
private def box12184_12_gram80_left : Option (Grid 12) := box12184_12_gram80_leftRows.map Grid.ofRows
private theorem box12184_12_gram80_left_eq : splitChild? row12184Orientation.signs box12184_12_gram80_run0 0 0 0 5 (174465102095355) false = box12184_12_gram80_left := by decide +kernel

private def box12184_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram80_run0 0 0 0 5 (174465102095355) true).map Grid.toRows)
private def box12184_12_gram80_right : Option (Grid 12) := box12184_12_gram80_rightRows.map Grid.ofRows
private theorem box12184_12_gram80_right_eq : splitChild? row12184Orientation.signs box12184_12_gram80_run0 0 0 0 5 (174465102095355) true = box12184_12_gram80_right := by decide +kernel

private def box12184_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram80_left.bind (run row12184Orientation.signs 32 0xb98686b992b6b98686b086b9b6a7b986a67563756052653240a1a8b086b0b2a032a06370a250a13086b9b986637587b3b173b073b375b075a05260526532a6b086b032a06370a25053b7b3a5b0a56375a0756052537053606520))).map Grid.toRows)
private def box12184_12_gram81_run0 : Option (Grid 12) := box12184_12_gram81_run0Rows.map Grid.ofRows
private theorem box12184_12_gram81_run0_eq : (box12184_12_gram80_left.bind (run row12184Orientation.signs 32 0xb98686b992b6b98686b086b9b6a7b986a67563756052653240a1a8b086b0b2a032a06370a250a13086b9b986637587b3b173b073b375b075a05260526532a6b086b032a06370a25053b7b3a5b0a56375a0756052537053606520)) = box12184_12_gram81_run0 := by decide +kernel

private def box12184_12_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram81_run0.bind (run row12184Orientation.signs 13 0xb98686b992b6b98686b086b9b6a7b986a67563756052653240a1))).map Grid.toRows)
private def box12184_12_gram81_run32 : Option (Grid 12) := box12184_12_gram81_run32Rows.map Grid.ofRows
private theorem box12184_12_gram81_run32_eq : (box12184_12_gram81_run0.bind (run row12184Orientation.signs 13 0xb98686b992b6b98686b086b9b6a7b986a67563756052653240a1)) = box12184_12_gram81_run32 := by decide +kernel

private theorem box12184_12_gram81_run : box12184_12_gram80_left.bind (run row12184Orientation.signs 45 0xb98686b992b6b98686b086b9b6a7b986a67563756052653240a1a8b086b0b2a032a06370a250a13086b9b986637587b3b173b073b375b075a05260526532a6b086b032a06370a25053b7b3a5b0a56375a0756052537053606520) = box12184_12_gram81_run32 :=
  run_from_eq row12184Orientation.signs 32 13 0xb98686b992b6b98686b086b9b6a7b986a67563756052653240a1a8b086b0b2a032a06370a250a13086b9b986637587b3b173b073b375b075a05260526532a6b086b032a06370a25053b7b3a5b0a56375a0756052537053606520 box12184_12_gram81_run0_eq (box12184_12_gram81_run32_eq)

private def box12184_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram81_run32 0 0 0 7 (151223015850809) false).map Grid.toRows)
private def box12184_12_gram81_left : Option (Grid 12) := box12184_12_gram81_leftRows.map Grid.ofRows
private theorem box12184_12_gram81_left_eq : splitChild? row12184Orientation.signs box12184_12_gram81_run32 0 0 0 7 (151223015850809) false = box12184_12_gram81_left := by decide +kernel

private def box12184_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram81_run32 0 0 0 7 (151223015850809) true).map Grid.toRows)
private def box12184_12_gram81_right : Option (Grid 12) := box12184_12_gram81_rightRows.map Grid.ofRows
private theorem box12184_12_gram81_right_eq : splitChild? row12184Orientation.signs box12184_12_gram81_run32 0 0 0 7 (151223015850809) true = box12184_12_gram81_right := by decide +kernel

private def box12184_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram81_left.bind (run row12184Orientation.signs 32 0x107661a4a164605264b0b4a0617064988496653240b186b064b0b4a084a032a086b9a1b7b6a740b6a6756375b18381738073a2536052653240b1a8b087b064b032a0b980b17090b6b375a3756375b075a075b0738073a25390626052653240b187b063705370b1707130))).map Grid.toRows)
private def box12184_12_gram82_run0 : Option (Grid 12) := box12184_12_gram82_run0Rows.map Grid.ofRows
private theorem box12184_12_gram82_run0_eq : (box12184_12_gram81_left.bind (run row12184Orientation.signs 32 0x107661a4a164605264b0b4a0617064988496653240b186b064b0b4a084a032a086b9a1b7b6a740b6a6756375b18381738073a2536052653240b1a8b087b064b032a0b980b17090b6b375a3756375b075a075b0738073a25390626052653240b187b063705370b1707130)) = box12184_12_gram82_run0 := by decide +kernel

private def box12184_12_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram82_run0.bind (run row12184Orientation.signs 21 0x107661a4a164605264b0b4a0617064988496653240b186b064b0b4a084a032a086b9a1b7b6a740b6a675))).map Grid.toRows)
private def box12184_12_gram82_run32 : Option (Grid 12) := box12184_12_gram82_run32Rows.map Grid.ofRows
private theorem box12184_12_gram82_run32_eq : (box12184_12_gram82_run0.bind (run row12184Orientation.signs 21 0x107661a4a164605264b0b4a0617064988496653240b186b064b0b4a084a032a086b9a1b7b6a740b6a675)) = box12184_12_gram82_run32 := by decide +kernel

private theorem box12184_12_gram82_run : box12184_12_gram81_left.bind (run row12184Orientation.signs 53 0x107661a4a164605264b0b4a0617064988496653240b186b064b0b4a084a032a086b9a1b7b6a740b6a6756375b18381738073a2536052653240b1a8b087b064b032a0b980b17090b6b375a3756375b075a075b0738073a25390626052653240b187b063705370b1707130) = box12184_12_gram82_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0x107661a4a164605264b0b4a0617064988496653240b186b064b0b4a084a032a086b9a1b7b6a740b6a6756375b18381738073a2536052653240b1a8b087b064b032a0b980b17090b6b375a3756375b075a075b0738073a25390626052653240b187b063705370b1707130 box12184_12_gram82_run0_eq (box12184_12_gram82_run32_eq)

def box12184_12_gram82 : Tree 12 := .close 53 0x107661a4a164605264b0b4a0617064988496653240b186b064b0b4a084a032a086b9a1b7b6a740b6a6756375b18381738073a2536052653240b1a8b087b064b032a0b980b17090b6b375a3756375b075a075b0738073a25390626052653240b187b063705370b1707130
private theorem box12184_12_gram82_checked : box12184_12_gram82.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram81_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram82_run (by decide +kernel)

private def box12184_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram81_right.bind (run row12184Orientation.signs 32 0x64988496869486b064b0b4a084a06498b6a740b68496a67580a36052653240b1a8b086b064b0b4a084a032a06370b170a250a3b7b6a7a675b375b075a0756075653240b1637053703270b17072507130))).map Grid.toRows)
private def box12184_12_gram83_run0 : Option (Grid 12) := box12184_12_gram83_run0Rows.map Grid.ofRows
private theorem box12184_12_gram83_run0_eq : (box12184_12_gram81_right.bind (run row12184Orientation.signs 32 0x64988496869486b064b0b4a084a06498b6a740b68496a67580a36052653240b1a8b086b064b0b4a084a032a06370b170a250a3b7b6a7a675b375b075a0756075653240b1637053703270b17072507130)) = box12184_12_gram83_run0 := by decide +kernel

private def box12184_12_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram83_run0.bind (run row12184Orientation.signs 8 0x64988496869486b064b0b4a084a06498))).map Grid.toRows)
private def box12184_12_gram83_run32 : Option (Grid 12) := box12184_12_gram83_run32Rows.map Grid.ofRows
private theorem box12184_12_gram83_run32_eq : (box12184_12_gram83_run0.bind (run row12184Orientation.signs 8 0x64988496869486b064b0b4a084a06498)) = box12184_12_gram83_run32 := by decide +kernel

private theorem box12184_12_gram83_run : box12184_12_gram81_right.bind (run row12184Orientation.signs 40 0x64988496869486b064b0b4a084a06498b6a740b68496a67580a36052653240b1a8b086b064b0b4a084a032a06370b170a250a3b7b6a7a675b375b075a0756075653240b1637053703270b17072507130) = box12184_12_gram83_run32 :=
  run_from_eq row12184Orientation.signs 32 8 0x64988496869486b064b0b4a084a06498b6a740b68496a67580a36052653240b1a8b086b064b0b4a084a032a06370b170a250a3b7b6a7a675b375b075a0756075653240b1637053703270b17072507130 box12184_12_gram83_run0_eq (box12184_12_gram83_run32_eq)

def box12184_12_gram83 : Tree 12 := .close 40 0x64988496869486b064b0b4a084a06498b6a740b68496a67580a36052653240b1a8b086b064b0b4a084a032a06370b170a250a3b7b6a7a675b375b075a0756075653240b1637053703270b17072507130
private theorem box12184_12_gram83_checked : box12184_12_gram83.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram83_run (by decide +kernel)

def box12184_12_gram81 : Tree 12 := .split 45 0xb98686b992b6b98686b086b9b6a7b986a67563756052653240a1a8b086b0b2a032a06370a250a13086b9b986637587b3b173b073b375b075a05260526532a6b086b032a06370a25053b7b3a5b0a56375a0756052537053606520 0 7 (151223015850809) box12184_12_gram82 box12184_12_gram83
private theorem box12184_12_gram81_checked : box12184_12_gram81.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram81_run box12184_12_gram81_left_eq box12184_12_gram81_right_eq box12184_12_gram82_checked box12184_12_gram83_checked

private def box12184_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram80_right.bind (run row12184Orientation.signs 32 0xb410409890b6b196b0a591a461a490a4b1a2a05291b084a0b980a9802170a130613072bab6a790b640b6a2b5b2a5b0a5a675b175b1a2a052605240a1a8b064b0b2a0b98063702170a1306520a3b7b6a790b6b986a2b5b2a5b0a5a675b3759062a052605240a186b0b2a05360a1306520b6a792b6a2b5b2a5b0a5b675a6756375b3a2a0526052a6b0b2a032a0a25065205310b176b075a0756075a05260525170))).map Grid.toRows)
private def box12184_12_gram84_run0 : Option (Grid 12) := box12184_12_gram84_run0Rows.map Grid.ofRows
private theorem box12184_12_gram84_run0_eq : (box12184_12_gram80_right.bind (run row12184Orientation.signs 32 0xb410409890b6b196b0a591a461a490a4b1a2a05291b084a0b980a9802170a130613072bab6a790b640b6a2b5b2a5b0a5a675b175b1a2a052605240a1a8b064b0b2a0b98063702170a1306520a3b7b6a790b6b986a2b5b2a5b0a5a675b3759062a052605240a186b0b2a05360a1306520b6a792b6a2b5b2a5b0a5b675a6756375b3a2a0526052a6b0b2a032a0a25065205310b176b075a0756075a05260525170)) = box12184_12_gram84_run0 := by decide +kernel

private def box12184_12_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram84_run0.bind (run row12184Orientation.signs 32 0xb410409890b6b196b0a591a461a490a4b1a2a05291b084a0b980a9802170a130613072bab6a790b640b6a2b5b2a5b0a5a675b175b1a2a052605240a1a8b064b0b2a0b98063702170a1306520a3b7b6a790b6b986a2b5b2a5b0a5a675b3759062))).map Grid.toRows)
private def box12184_12_gram84_run32 : Option (Grid 12) := box12184_12_gram84_run32Rows.map Grid.ofRows
private theorem box12184_12_gram84_run32_eq : (box12184_12_gram84_run0.bind (run row12184Orientation.signs 32 0xb410409890b6b196b0a591a461a490a4b1a2a05291b084a0b980a9802170a130613072bab6a790b640b6a2b5b2a5b0a5a675b175b1a2a052605240a1a8b064b0b2a0b98063702170a1306520a3b7b6a790b6b986a2b5b2a5b0a5a675b3759062)) = box12184_12_gram84_run32 := by decide +kernel

private def box12184_12_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram84_run32.bind (run row12184Orientation.signs 16 0xb410409890b6b196b0a591a461a490a4b1a2a05291b084a0b980a9802170a130))).map Grid.toRows)
private def box12184_12_gram84_run64 : Option (Grid 12) := box12184_12_gram84_run64Rows.map Grid.ofRows
private theorem box12184_12_gram84_run64_eq : (box12184_12_gram84_run32.bind (run row12184Orientation.signs 16 0xb410409890b6b196b0a591a461a490a4b1a2a05291b084a0b980a9802170a130)) = box12184_12_gram84_run64 := by decide +kernel

private theorem box12184_12_gram84_run : box12184_12_gram80_right.bind (run row12184Orientation.signs 80 0xb410409890b6b196b0a591a461a490a4b1a2a05291b084a0b980a9802170a130613072bab6a790b640b6a2b5b2a5b0a5a675b175b1a2a052605240a1a8b064b0b2a0b98063702170a1306520a3b7b6a790b6b986a2b5b2a5b0a5a675b3759062a052605240a186b0b2a05360a1306520b6a792b6a2b5b2a5b0a5b675a6756375b3a2a0526052a6b0b2a032a0a25065205310b176b075a0756075a05260525170) = box12184_12_gram84_run64 :=
  run_from_eq row12184Orientation.signs 32 48 0xb410409890b6b196b0a591a461a490a4b1a2a05291b084a0b980a9802170a130613072bab6a790b640b6a2b5b2a5b0a5a675b175b1a2a052605240a1a8b064b0b2a0b98063702170a1306520a3b7b6a790b6b986a2b5b2a5b0a5a675b3759062a052605240a186b0b2a05360a1306520b6a792b6a2b5b2a5b0a5b675a6756375b3a2a0526052a6b0b2a032a0a25065205310b176b075a0756075a05260525170 box12184_12_gram84_run0_eq (run_from_eq row12184Orientation.signs 32 16 0xb410409890b6b196b0a591a461a490a4b1a2a05291b084a0b980a9802170a130613072bab6a790b640b6a2b5b2a5b0a5a675b175b1a2a052605240a1a8b064b0b2a0b98063702170a1306520a3b7b6a790b6b986a2b5b2a5b0a5a675b3759062 box12184_12_gram84_run32_eq (box12184_12_gram84_run64_eq))

def box12184_12_gram84 : Tree 12 := .close 80 0xb410409890b6b196b0a591a461a490a4b1a2a05291b084a0b980a9802170a130613072bab6a790b640b6a2b5b2a5b0a5a675b175b1a2a052605240a1a8b064b0b2a0b98063702170a1306520a3b7b6a790b6b986a2b5b2a5b0a5a675b3759062a052605240a186b0b2a05360a1306520b6a792b6a2b5b2a5b0a5b675a6756375b3a2a0526052a6b0b2a032a0a25065205310b176b075a0756075a05260525170
private theorem box12184_12_gram84_checked : box12184_12_gram84.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram80_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram84_run (by decide +kernel)

def box12184_12_gram80 : Tree 12 := .split 10 0x6370617063756052613065206075605263707130 0 5 (174465102095355) box12184_12_gram81 box12184_12_gram84
private theorem box12184_12_gram80_checked : box12184_12_gram80.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram72_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram80_run box12184_12_gram80_left_eq box12184_12_gram80_right_eq box12184_12_gram81_checked box12184_12_gram84_checked

def box12184_12_gram72 : Tree 12 := .split 1 0xa052 0 7 (140689205139607) box12184_12_gram73 box12184_12_gram80
theorem box12184_12_gram72_checked : box12184_12_gram72.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram71_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram72_run box12184_12_gram72_left_eq box12184_12_gram72_right_eq box12184_12_gram73_checked box12184_12_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
