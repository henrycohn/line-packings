module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

/-! # Gram checks for row 12184 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram83_left.bind (run row12184Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12184_13_gram84_run0 : Option (Grid 12) := box12184_13_gram84_run0Rows.map Grid.ofRows
private theorem box12184_13_gram84_run0_eq : (box12184_13_gram83_left.bind (run row12184Orientation.signs 1 0xa052)) = box12184_13_gram84_run0 := by decide +kernel

private theorem box12184_13_gram84_run : box12184_13_gram83_left.bind (run row12184Orientation.signs 1 0xa052) = box12184_13_gram84_run0 :=
  box12184_13_gram84_run0_eq

private def box12184_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram84_run0 0 0 0 7 (141016684780464) false).map Grid.toRows)
private def box12184_13_gram84_left : Option (Grid 12) := box12184_13_gram84_leftRows.map Grid.ofRows
private theorem box12184_13_gram84_left_eq : splitChild? row12184Orientation.signs box12184_13_gram84_run0 0 0 0 7 (141016684780464) false = box12184_13_gram84_left := by decide +kernel

private def box12184_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram84_run0 0 0 0 7 (141016684780464) true).map Grid.toRows)
private def box12184_13_gram84_right : Option (Grid 12) := box12184_13_gram84_rightRows.map Grid.ofRows
private theorem box12184_13_gram84_right_eq : splitChild? row12184Orientation.signs box12184_13_gram84_run0 0 0 0 7 (141016684780464) true = box12184_13_gram84_right := by decide +kernel

private def box12184_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram84_left.bind (run row12184Orientation.signs 4 0xb0a5a07551707130))).map Grid.toRows)
private def box12184_13_gram85_run0 : Option (Grid 12) := box12184_13_gram85_run0Rows.map Grid.ofRows
private theorem box12184_13_gram85_run0_eq : (box12184_13_gram84_left.bind (run row12184Orientation.signs 4 0xb0a5a07551707130)) = box12184_13_gram85_run0 := by decide +kernel

private theorem box12184_13_gram85_run : box12184_13_gram84_left.bind (run row12184Orientation.signs 4 0xb0a5a07551707130) = box12184_13_gram85_run0 :=
  box12184_13_gram85_run0_eq

private def box12184_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram85_run0 0 0 0 5 (174970418260589) false).map Grid.toRows)
private def box12184_13_gram85_left : Option (Grid 12) := box12184_13_gram85_leftRows.map Grid.ofRows
private theorem box12184_13_gram85_left_eq : splitChild? row12184Orientation.signs box12184_13_gram85_run0 0 0 0 5 (174970418260589) false = box12184_13_gram85_left := by decide +kernel

private def box12184_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram85_run0 0 0 0 5 (174970418260589) true).map Grid.toRows)
private def box12184_13_gram85_right : Option (Grid 12) := box12184_13_gram85_rightRows.map Grid.ofRows
private theorem box12184_13_gram85_right_eq : splitChild? row12184Orientation.signs box12184_13_gram85_run0 0 0 0 5 (174970418260589) true = box12184_13_gram85_right := by decide +kernel

private def box12184_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram85_left.bind (run row12184Orientation.signs 23 0x86b96375b18360526532b986b37563758173b073653287b086b032a0a25086b953b7b9a7b3a5b075a07553705310))).map Grid.toRows)
private def box12184_13_gram86_run0 : Option (Grid 12) := box12184_13_gram86_run0Rows.map Grid.ofRows
private theorem box12184_13_gram86_run0_eq : (box12184_13_gram85_left.bind (run row12184Orientation.signs 23 0x86b96375b18360526532b986b37563758173b073653287b086b032a0a25086b953b7b9a7b3a5b075a07553705310)) = box12184_13_gram86_run0 := by decide +kernel

private theorem box12184_13_gram86_run : box12184_13_gram85_left.bind (run row12184Orientation.signs 23 0x86b96375b18360526532b986b37563758173b073653287b086b032a0a25086b953b7b9a7b3a5b075a07553705310) = box12184_13_gram86_run0 :=
  box12184_13_gram86_run0_eq

private def box12184_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram86_run0 0 0 0 7 (130669279384642) false).map Grid.toRows)
private def box12184_13_gram86_left : Option (Grid 12) := box12184_13_gram86_leftRows.map Grid.ofRows
private theorem box12184_13_gram86_left_eq : splitChild? row12184Orientation.signs box12184_13_gram86_run0 0 0 0 7 (130669279384642) false = box12184_13_gram86_left := by decide +kernel

private def box12184_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram86_run0 0 0 0 7 (130669279384642) true).map Grid.toRows)
private def box12184_13_gram86_right : Option (Grid 12) := box12184_13_gram86_rightRows.map Grid.ofRows
private theorem box12184_13_gram86_right_eq : splitChild? row12184Orientation.signs box12184_13_gram86_run0 0 0 0 7 (130669279384642) true = box12184_13_gram86_right := by decide +kernel

private def box12184_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram86_left.bind (run row12184Orientation.signs 32 0x217661a464b021706498b6a740b68496a675607260717261652186b084b064b0b6a740b6a67561a48073607240a1a67160717261652164b086b9a1b751b7b986a67561b460b461a4b183653240a1a67187b086b064b063706170a1b7a675b375b175b075a075b073607240b153703270b1705170217072507130))).map Grid.toRows)
private def box12184_13_gram87_run0 : Option (Grid 12) := box12184_13_gram87_run0Rows.map Grid.ofRows
private theorem box12184_13_gram87_run0_eq : (box12184_13_gram86_left.bind (run row12184Orientation.signs 32 0x217661a464b021706498b6a740b68496a675607260717261652186b084b064b0b6a740b6a67561a48073607240a1a67160717261652164b086b9a1b751b7b986a67561b460b461a4b183653240a1a67187b086b064b063706170a1b7a675b375b175b075a075b073607240b153703270b1705170217072507130)) = box12184_13_gram87_run0 := by decide +kernel

private def box12184_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram87_run0.bind (run row12184Orientation.signs 29 0x217661a464b021706498b6a740b68496a675607260717261652186b084b064b0b6a740b6a67561a48073607240a1a67160717261652164b086b9))).map Grid.toRows)
private def box12184_13_gram87_run32 : Option (Grid 12) := box12184_13_gram87_run32Rows.map Grid.ofRows
private theorem box12184_13_gram87_run32_eq : (box12184_13_gram87_run0.bind (run row12184Orientation.signs 29 0x217661a464b021706498b6a740b68496a675607260717261652186b084b064b0b6a740b6a67561a48073607240a1a67160717261652164b086b9)) = box12184_13_gram87_run32 := by decide +kernel

private theorem box12184_13_gram87_run : box12184_13_gram86_left.bind (run row12184Orientation.signs 61 0x217661a464b021706498b6a740b68496a675607260717261652186b084b064b0b6a740b6a67561a48073607240a1a67160717261652164b086b9a1b751b7b986a67561b460b461a4b183653240a1a67187b086b064b063706170a1b7a675b375b175b075a075b073607240b153703270b1705170217072507130) = box12184_13_gram87_run32 :=
  run_from_eq row12184Orientation.signs 32 29 0x217661a464b021706498b6a740b68496a675607260717261652186b084b064b0b6a740b6a67561a48073607240a1a67160717261652164b086b9a1b751b7b986a67561b460b461a4b183653240a1a67187b086b064b063706170a1b7a675b375b175b075a075b073607240b153703270b1705170217072507130 box12184_13_gram87_run0_eq (box12184_13_gram87_run32_eq)

def box12184_13_gram87 : Tree 12 := .close 61 0x217661a464b021706498b6a740b68496a675607260717261652186b084b064b0b6a740b6a67561a48073607240a1a67160717261652164b086b9a1b751b7b986a67561b460b461a4b183653240a1a67187b086b064b063706170a1b7a675b375b175b075a075b073607240b153703270b1705170217072507130
private theorem box12184_13_gram87_checked : box12184_13_gram87.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram87_run (by decide +kernel)

private def box12184_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram86_right.bind (run row12184Orientation.signs 32 0x5164615464a354a35463a643657253726172517263717261432164b042a0327021704310649886a742b684964276b2a5a6756375a27561a4657260726532726186b074b0327021706498b6a78496a675637561a46532726186b064b03270217086b96498b6a78496b986a675637561a4605265326071726186b064b084a0617086b9b6a7b986a675637561a480736052653240a1a8b087b086b064b086b9a1b7b6a7b986b675a6756375b18380736052653240a187b0a6b086b032a0a250a3b7a1b7b3756375b175b075a0756075b07380736052653287b06370537032705170217072507130))).map Grid.toRows)
private def box12184_13_gram88_run0 : Option (Grid 12) := box12184_13_gram88_run0Rows.map Grid.ofRows
private theorem box12184_13_gram88_run0_eq : (box12184_13_gram86_right.bind (run row12184Orientation.signs 32 0x5164615464a354a35463a643657253726172517263717261432164b042a0327021704310649886a742b684964276b2a5a6756375a27561a4657260726532726186b074b0327021706498b6a78496a675637561a46532726186b064b03270217086b96498b6a78496b986a675637561a4605265326071726186b064b084a0617086b9b6a7b986a675637561a480736052653240a1a8b087b086b064b086b9a1b7b6a7b986b675a6756375b18380736052653240a187b0a6b086b032a0a250a3b7a1b7b3756375b175b075a0756075b07380736052653287b06370537032705170217072507130)) = box12184_13_gram88_run0 := by decide +kernel

private def box12184_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram88_run0.bind (run row12184Orientation.signs 32 0x5164615464a354a35463a643657253726172517263717261432164b042a0327021704310649886a742b684964276b2a5a6756375a27561a4657260726532726186b074b0327021706498b6a78496a675637561a46532726186b064b03270217086b96498b6a78496b986a675637561a4605265326071726186b064b084a0617086b9b6a7b986a675637561a480736052653240a1a8b087b086b064b086b9a1b7b6a7b986b675))).map Grid.toRows)
private def box12184_13_gram88_run32 : Option (Grid 12) := box12184_13_gram88_run32Rows.map Grid.ofRows
private theorem box12184_13_gram88_run32_eq : (box12184_13_gram88_run0.bind (run row12184Orientation.signs 32 0x5164615464a354a35463a643657253726172517263717261432164b042a0327021704310649886a742b684964276b2a5a6756375a27561a4657260726532726186b074b0327021706498b6a78496a675637561a46532726186b064b03270217086b96498b6a78496b986a675637561a4605265326071726186b064b084a0617086b9b6a7b986a675637561a480736052653240a1a8b087b086b064b086b9a1b7b6a7b986b675)) = box12184_13_gram88_run32 := by decide +kernel

private def box12184_13_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram88_run32.bind (run row12184Orientation.signs 32 0x5164615464a354a35463a643657253726172517263717261432164b042a0327021704310649886a742b684964276b2a5a6756375a27561a4657260726532726186b074b0327021706498b6a78496a675637561a46532726186b064b03270217086b96498b6a7))).map Grid.toRows)
private def box12184_13_gram88_run64 : Option (Grid 12) := box12184_13_gram88_run64Rows.map Grid.ofRows
private theorem box12184_13_gram88_run64_eq : (box12184_13_gram88_run32.bind (run row12184Orientation.signs 32 0x5164615464a354a35463a643657253726172517263717261432164b042a0327021704310649886a742b684964276b2a5a6756375a27561a4657260726532726186b074b0327021706498b6a78496a675637561a46532726186b064b03270217086b96498b6a7)) = box12184_13_gram88_run64 := by decide +kernel

private def box12184_13_gram88_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram88_run64.bind (run row12184Orientation.signs 19 0x5164615464a354a35463a643657253726172517263717261432164b042a03270217043106498))).map Grid.toRows)
private def box12184_13_gram88_run96 : Option (Grid 12) := box12184_13_gram88_run96Rows.map Grid.ofRows
private theorem box12184_13_gram88_run96_eq : (box12184_13_gram88_run64.bind (run row12184Orientation.signs 19 0x5164615464a354a35463a643657253726172517263717261432164b042a03270217043106498)) = box12184_13_gram88_run96 := by decide +kernel

private theorem box12184_13_gram88_run : box12184_13_gram86_right.bind (run row12184Orientation.signs 115 0x5164615464a354a35463a643657253726172517263717261432164b042a0327021704310649886a742b684964276b2a5a6756375a27561a4657260726532726186b074b0327021706498b6a78496a675637561a46532726186b064b03270217086b96498b6a78496b986a675637561a4605265326071726186b064b084a0617086b9b6a7b986a675637561a480736052653240a1a8b087b086b064b086b9a1b7b6a7b986b675a6756375b18380736052653240a187b0a6b086b032a0a250a3b7a1b7b3756375b175b075a0756075b07380736052653287b06370537032705170217072507130) = box12184_13_gram88_run96 :=
  run_from_eq row12184Orientation.signs 32 83 0x5164615464a354a35463a643657253726172517263717261432164b042a0327021704310649886a742b684964276b2a5a6756375a27561a4657260726532726186b074b0327021706498b6a78496a675637561a46532726186b064b03270217086b96498b6a78496b986a675637561a4605265326071726186b064b084a0617086b9b6a7b986a675637561a480736052653240a1a8b087b086b064b086b9a1b7b6a7b986b675a6756375b18380736052653240a187b0a6b086b032a0a250a3b7a1b7b3756375b175b075a0756075b07380736052653287b06370537032705170217072507130 box12184_13_gram88_run0_eq (run_from_eq row12184Orientation.signs 32 51 0x5164615464a354a35463a643657253726172517263717261432164b042a0327021704310649886a742b684964276b2a5a6756375a27561a4657260726532726186b074b0327021706498b6a78496a675637561a46532726186b064b03270217086b96498b6a78496b986a675637561a4605265326071726186b064b084a0617086b9b6a7b986a675637561a480736052653240a1a8b087b086b064b086b9a1b7b6a7b986b675 box12184_13_gram88_run32_eq (run_from_eq row12184Orientation.signs 32 19 0x5164615464a354a35463a643657253726172517263717261432164b042a0327021704310649886a742b684964276b2a5a6756375a27561a4657260726532726186b074b0327021706498b6a78496a675637561a46532726186b064b03270217086b96498b6a7 box12184_13_gram88_run64_eq (box12184_13_gram88_run96_eq)))

def box12184_13_gram88 : Tree 12 := .close 115 0x5164615464a354a35463a643657253726172517263717261432164b042a0327021704310649886a742b684964276b2a5a6756375a27561a4657260726532726186b074b0327021706498b6a78496a675637561a46532726186b064b03270217086b96498b6a78496b986a675637561a4605265326071726186b064b084a0617086b9b6a7b986a675637561a480736052653240a1a8b087b086b064b086b9a1b7b6a7b986b675a6756375b18380736052653240a187b0a6b086b032a0a250a3b7a1b7b3756375b175b075a0756075b07380736052653287b06370537032705170217072507130
private theorem box12184_13_gram88_checked : box12184_13_gram88.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram88_run (by decide +kernel)

def box12184_13_gram86 : Tree 12 := .split 23 0x86b96375b18360526532b986b37563758173b073653287b086b032a0a25086b953b7b9a7b3a5b075a07553705310 0 7 (130669279384642) box12184_13_gram87 box12184_13_gram88
private theorem box12184_13_gram86_checked : box12184_13_gram86.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram86_run box12184_13_gram86_left_eq box12184_13_gram86_right_eq box12184_13_gram87_checked box12184_13_gram88_checked

private def box12184_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram85_right.bind (run row12184Orientation.signs 16 0xb3a5b1a56375a175a6b05370517051205310b075a07560526570517021707250))).map Grid.toRows)
private def box12184_13_gram89_run0 : Option (Grid 12) := box12184_13_gram89_run0Rows.map Grid.ofRows
private theorem box12184_13_gram89_run0_eq : (box12184_13_gram85_right.bind (run row12184Orientation.signs 16 0xb3a5b1a56375a175a6b05370517051205310b075a07560526570517021707250)) = box12184_13_gram89_run0 := by decide +kernel

private theorem box12184_13_gram89_run : box12184_13_gram85_right.bind (run row12184Orientation.signs 16 0xb3a5b1a56375a175a6b05370517051205310b075a07560526570517021707250) = box12184_13_gram89_run0 :=
  box12184_13_gram89_run0_eq

private def box12184_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram89_run0 0 0 0 7 (130669279384642) false).map Grid.toRows)
private def box12184_13_gram89_left : Option (Grid 12) := box12184_13_gram89_leftRows.map Grid.ofRows
private theorem box12184_13_gram89_left_eq : splitChild? row12184Orientation.signs box12184_13_gram89_run0 0 0 0 7 (130669279384642) false = box12184_13_gram89_left := by decide +kernel

private def box12184_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram89_run0 0 0 0 7 (130669279384642) true).map Grid.toRows)
private def box12184_13_gram89_right : Option (Grid 12) := box12184_13_gram89_rightRows.map Grid.ofRows
private theorem box12184_13_gram89_right_eq : splitChild? row12184Orientation.signs box12184_13_gram89_run0 0 0 0 7 (130669279384642) true = box12184_13_gram89_right := by decide +kernel

private def box12184_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram89_left.bind (run row12184Orientation.signs 32 0x86b9b6a7b986a675637561a460526532607186b064b06370617086b9b6a7b986a675637561a460526532607164b06370617086b9b6a7607161a464b0b986a67563756052653240a186b06370617086b9a1b7b6a7a6756375b183817380736052653287b0a6b0b3756375b175b075a0756532637053703270517072507130))).map Grid.toRows)
private def box12184_13_gram90_run0 : Option (Grid 12) := box12184_13_gram90_run0Rows.map Grid.ofRows
private theorem box12184_13_gram90_run0_eq : (box12184_13_gram89_left.bind (run row12184Orientation.signs 32 0x86b9b6a7b986a675637561a460526532607186b064b06370617086b9b6a7b986a675637561a460526532607164b06370617086b9b6a7607161a464b0b986a67563756052653240a186b06370617086b9a1b7b6a7a6756375b183817380736052653287b0a6b0b3756375b175b075a0756532637053703270517072507130)) = box12184_13_gram90_run0 := by decide +kernel

private def box12184_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram90_run0.bind (run row12184Orientation.signs 31 0x86b9b6a7b986a675637561a460526532607186b064b06370617086b9b6a7b986a675637561a460526532607164b06370617086b9b6a7607161a464b0b986))).map Grid.toRows)
private def box12184_13_gram90_run32 : Option (Grid 12) := box12184_13_gram90_run32Rows.map Grid.ofRows
private theorem box12184_13_gram90_run32_eq : (box12184_13_gram90_run0.bind (run row12184Orientation.signs 31 0x86b9b6a7b986a675637561a460526532607186b064b06370617086b9b6a7b986a675637561a460526532607164b06370617086b9b6a7607161a464b0b986)) = box12184_13_gram90_run32 := by decide +kernel

private theorem box12184_13_gram90_run : box12184_13_gram89_left.bind (run row12184Orientation.signs 63 0x86b9b6a7b986a675637561a460526532607186b064b06370617086b9b6a7b986a675637561a460526532607164b06370617086b9b6a7607161a464b0b986a67563756052653240a186b06370617086b9a1b7b6a7a6756375b183817380736052653287b0a6b0b3756375b175b075a0756532637053703270517072507130) = box12184_13_gram90_run32 :=
  run_from_eq row12184Orientation.signs 32 31 0x86b9b6a7b986a675637561a460526532607186b064b06370617086b9b6a7b986a675637561a460526532607164b06370617086b9b6a7607161a464b0b986a67563756052653240a186b06370617086b9a1b7b6a7a6756375b183817380736052653287b0a6b0b3756375b175b075a0756532637053703270517072507130 box12184_13_gram90_run0_eq (box12184_13_gram90_run32_eq)

private def box12184_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram90_run32 0 0 0 5 (180635346189753) false).map Grid.toRows)
private def box12184_13_gram90_left : Option (Grid 12) := box12184_13_gram90_leftRows.map Grid.ofRows
private theorem box12184_13_gram90_left_eq : splitChild? row12184Orientation.signs box12184_13_gram90_run32 0 0 0 5 (180635346189753) false = box12184_13_gram90_left := by decide +kernel

private def box12184_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram90_run32 0 0 0 5 (180635346189753) true).map Grid.toRows)
private def box12184_13_gram90_right : Option (Grid 12) := box12184_13_gram90_rightRows.map Grid.ofRows
private theorem box12184_13_gram90_right_eq : splitChild? row12184Orientation.signs box12184_13_gram90_run32 0 0 0 5 (180635346189753) true = box12184_13_gram90_right := by decide +kernel

private def box12184_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram90_left.bind (run row12184Orientation.signs 32 0xa052a261a64164b06498a1b78496a67561a4b18340a1652186b084b064b0b4a06170a25086b9a1b7b6a740b6b986a675b375b175b075a075607265215370517021707250))).map Grid.toRows)
private def box12184_13_gram91_run0 : Option (Grid 12) := box12184_13_gram91_run0Rows.map Grid.ofRows
private theorem box12184_13_gram91_run0_eq : (box12184_13_gram90_left.bind (run row12184Orientation.signs 32 0xa052a261a64164b06498a1b78496a67561a4b18340a1652186b084b064b0b4a06170a25086b9a1b7b6a740b6b986a675b375b175b075a075607265215370517021707250)) = box12184_13_gram91_run0 := by decide +kernel

private def box12184_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram91_run0.bind (run row12184Orientation.signs 2 0xa052a261))).map Grid.toRows)
private def box12184_13_gram91_run32 : Option (Grid 12) := box12184_13_gram91_run32Rows.map Grid.ofRows
private theorem box12184_13_gram91_run32_eq : (box12184_13_gram91_run0.bind (run row12184Orientation.signs 2 0xa052a261)) = box12184_13_gram91_run32 := by decide +kernel

private theorem box12184_13_gram91_run : box12184_13_gram90_left.bind (run row12184Orientation.signs 34 0xa052a261a64164b06498a1b78496a67561a4b18340a1652186b084b064b0b4a06170a25086b9a1b7b6a740b6b986a675b375b175b075a075607265215370517021707250) = box12184_13_gram91_run32 :=
  run_from_eq row12184Orientation.signs 32 2 0xa052a261a64164b06498a1b78496a67561a4b18340a1652186b084b064b0b4a06170a25086b9a1b7b6a740b6b986a675b375b175b075a075607265215370517021707250 box12184_13_gram91_run0_eq (box12184_13_gram91_run32_eq)

def box12184_13_gram91 : Tree 12 := .close 34 0xa052a261a64164b06498a1b78496a67561a4b18340a1652186b084b064b0b4a06170a25086b9a1b7b6a740b6b986a675b375b175b075a075607265215370517021707250
private theorem box12184_13_gram91_checked : box12184_13_gram91.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram91_run (by decide +kernel)

private def box12184_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram90_right.bind (run row12184Orientation.signs 32 0x1076716561a4657261726072726164b0b4a06498b6a740b68496a67561a46052653240a186b084b064b0b4a06370531086b9a1b7b6a740b6b986a6756375b175b075a07560756052653286b064b0637053703270517021707250))).map Grid.toRows)
private def box12184_13_gram92_run0 : Option (Grid 12) := box12184_13_gram92_run0Rows.map Grid.ofRows
private theorem box12184_13_gram92_run0_eq : (box12184_13_gram90_right.bind (run row12184Orientation.signs 32 0x1076716561a4657261726072726164b0b4a06498b6a740b68496a67561a46052653240a186b084b064b0b4a06370531086b9a1b7b6a740b6b986a6756375b175b075a07560756052653286b064b0637053703270517021707250)) = box12184_13_gram92_run0 := by decide +kernel

private def box12184_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram92_run0.bind (run row12184Orientation.signs 13 0x1076716561a4657261726072726164b0b4a06498b6a740b68496))).map Grid.toRows)
private def box12184_13_gram92_run32 : Option (Grid 12) := box12184_13_gram92_run32Rows.map Grid.ofRows
private theorem box12184_13_gram92_run32_eq : (box12184_13_gram92_run0.bind (run row12184Orientation.signs 13 0x1076716561a4657261726072726164b0b4a06498b6a740b68496)) = box12184_13_gram92_run32 := by decide +kernel

private theorem box12184_13_gram92_run : box12184_13_gram90_right.bind (run row12184Orientation.signs 45 0x1076716561a4657261726072726164b0b4a06498b6a740b68496a67561a46052653240a186b084b064b0b4a06370531086b9a1b7b6a740b6b986a6756375b175b075a07560756052653286b064b0637053703270517021707250) = box12184_13_gram92_run32 :=
  run_from_eq row12184Orientation.signs 32 13 0x1076716561a4657261726072726164b0b4a06498b6a740b68496a67561a46052653240a186b084b064b0b4a06370531086b9a1b7b6a740b6b986a6756375b175b075a07560756052653286b064b0637053703270517021707250 box12184_13_gram92_run0_eq (box12184_13_gram92_run32_eq)

def box12184_13_gram92 : Tree 12 := .close 45 0x1076716561a4657261726072726164b0b4a06498b6a740b68496a67561a46052653240a186b084b064b0b4a06370531086b9a1b7b6a740b6b986a6756375b175b075a07560756052653286b064b0637053703270517021707250
private theorem box12184_13_gram92_checked : box12184_13_gram92.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram92_run (by decide +kernel)

def box12184_13_gram90 : Tree 12 := .split 63 0x86b9b6a7b986a675637561a460526532607186b064b06370617086b9b6a7b986a675637561a460526532607164b06370617086b9b6a7607161a464b0b986a67563756052653240a186b06370617086b9a1b7b6a7a6756375b183817380736052653287b0a6b0b3756375b175b075a0756532637053703270517072507130 0 5 (180635346189753) box12184_13_gram91 box12184_13_gram92
private theorem box12184_13_gram90_checked : box12184_13_gram90.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram90_run box12184_13_gram90_left_eq box12184_13_gram90_right_eq box12184_13_gram91_checked box12184_13_gram92_checked

private def box12184_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram89_right.bind (run row12184Orientation.signs 32 0xa196a67591a4a1946532a941a980637091b690b69041a8b091b0b98090b6b9806170b6a790b640b6b986a675637561a49062a0526052653286b064b0637086b9a1b7b6a792b6a675637580736052653240b140a187b0b2a06370b170a2505310b6a7a675b075a075607560526532637053703270517072507130))).map Grid.toRows)
private def box12184_13_gram93_run0 : Option (Grid 12) := box12184_13_gram93_run0Rows.map Grid.ofRows
private theorem box12184_13_gram93_run0_eq : (box12184_13_gram89_right.bind (run row12184Orientation.signs 32 0xa196a67591a4a1946532a941a980637091b690b69041a8b091b0b98090b6b9806170b6a790b640b6b986a675637561a49062a0526052653286b064b0637086b9a1b7b6a792b6a675637580736052653240b140a187b0b2a06370b170a2505310b6a7a675b075a075607560526532637053703270517072507130)) = box12184_13_gram93_run0 := by decide +kernel

private def box12184_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram93_run0.bind (run row12184Orientation.signs 29 0xa196a67591a4a1946532a941a980637091b690b69041a8b091b0b98090b6b9806170b6a790b640b6b986a675637561a49062a0526052653286b0))).map Grid.toRows)
private def box12184_13_gram93_run32 : Option (Grid 12) := box12184_13_gram93_run32Rows.map Grid.ofRows
private theorem box12184_13_gram93_run32_eq : (box12184_13_gram93_run0.bind (run row12184Orientation.signs 29 0xa196a67591a4a1946532a941a980637091b690b69041a8b091b0b98090b6b9806170b6a790b640b6b986a675637561a49062a0526052653286b0)) = box12184_13_gram93_run32 := by decide +kernel

private theorem box12184_13_gram93_run : box12184_13_gram89_right.bind (run row12184Orientation.signs 61 0xa196a67591a4a1946532a941a980637091b690b69041a8b091b0b98090b6b9806170b6a790b640b6b986a675637561a49062a0526052653286b064b0637086b9a1b7b6a792b6a675637580736052653240b140a187b0b2a06370b170a2505310b6a7a675b075a075607560526532637053703270517072507130) = box12184_13_gram93_run32 :=
  run_from_eq row12184Orientation.signs 32 29 0xa196a67591a4a1946532a941a980637091b690b69041a8b091b0b98090b6b9806170b6a790b640b6b986a675637561a49062a0526052653286b064b0637086b9a1b7b6a792b6a675637580736052653240b140a187b0b2a06370b170a2505310b6a7a675b075a075607560526532637053703270517072507130 box12184_13_gram93_run0_eq (box12184_13_gram93_run32_eq)

def box12184_13_gram93 : Tree 12 := .close 61 0xa196a67591a4a1946532a941a980637091b690b69041a8b091b0b98090b6b9806170b6a790b640b6b986a675637561a49062a0526052653286b064b0637086b9a1b7b6a792b6a675637580736052653240b140a187b0b2a06370b170a2505310b6a7a675b075a075607560526532637053703270517072507130
private theorem box12184_13_gram93_checked : box12184_13_gram93.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram93_run (by decide +kernel)

def box12184_13_gram89 : Tree 12 := .split 16 0xb3a5b1a56375a175a6b05370517051205310b075a07560526570517021707250 0 7 (130669279384642) box12184_13_gram90 box12184_13_gram93
private theorem box12184_13_gram89_checked : box12184_13_gram89.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram89_run box12184_13_gram89_left_eq box12184_13_gram89_right_eq box12184_13_gram90_checked box12184_13_gram93_checked

def box12184_13_gram85 : Tree 12 := .split 4 0xb0a5a07551707130 0 5 (174970418260589) box12184_13_gram86 box12184_13_gram89
private theorem box12184_13_gram85_checked : box12184_13_gram85.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram85_run box12184_13_gram85_left_eq box12184_13_gram85_right_eq box12184_13_gram86_checked box12184_13_gram89_checked

private def box12184_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram84_right.bind (run row12184Orientation.signs 4 0x6370a07560757130))).map Grid.toRows)
private def box12184_13_gram94_run0 : Option (Grid 12) := box12184_13_gram94_run0Rows.map Grid.ofRows
private theorem box12184_13_gram94_run0_eq : (box12184_13_gram84_right.bind (run row12184Orientation.signs 4 0x6370a07560757130)) = box12184_13_gram94_run0 := by decide +kernel

private theorem box12184_13_gram94_run : box12184_13_gram84_right.bind (run row12184Orientation.signs 4 0x6370a07560757130) = box12184_13_gram94_run0 :=
  box12184_13_gram94_run0_eq

private def box12184_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram94_run0 0 0 0 5 (174970418260589) false).map Grid.toRows)
private def box12184_13_gram94_left : Option (Grid 12) := box12184_13_gram94_leftRows.map Grid.ofRows
private theorem box12184_13_gram94_left_eq : splitChild? row12184Orientation.signs box12184_13_gram94_run0 0 0 0 5 (174970418260589) false = box12184_13_gram94_left := by decide +kernel

private def box12184_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram94_run0 0 0 0 5 (174970418260589) true).map Grid.toRows)
private def box12184_13_gram94_right : Option (Grid 12) := box12184_13_gram94_rightRows.map Grid.ofRows
private theorem box12184_13_gram94_right_eq : splitChild? row12184Orientation.signs box12184_13_gram94_run0 0 0 0 5 (174970418260589) true = box12184_13_gram94_right := by decide +kernel

private def box12184_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram94_left.bind (run row12184Orientation.signs 32 0xb98686b9b98686b9b98686b9b98686b9b98686b092b6b6a7a675b1736052653240a1b2a032a06370a250a13086b953b7b3756375b075b3a2a05260526532a6b032a0637053705360a250b0a56375a075a0526052a2506520))).map Grid.toRows)
private def box12184_13_gram95_run0 : Option (Grid 12) := box12184_13_gram95_run0Rows.map Grid.ofRows
private theorem box12184_13_gram95_run0_eq : (box12184_13_gram94_left.bind (run row12184Orientation.signs 32 0xb98686b9b98686b9b98686b9b98686b9b98686b092b6b6a7a675b1736052653240a1b2a032a06370a250a13086b953b7b3756375b075b3a2a05260526532a6b032a0637053705360a250b0a56375a075a0526052a2506520)) = box12184_13_gram95_run0 := by decide +kernel

private def box12184_13_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram95_run0.bind (run row12184Orientation.signs 12 0xb98686b9b98686b9b98686b9b98686b9b98686b092b6b6a7))).map Grid.toRows)
private def box12184_13_gram95_run32 : Option (Grid 12) := box12184_13_gram95_run32Rows.map Grid.ofRows
private theorem box12184_13_gram95_run32_eq : (box12184_13_gram95_run0.bind (run row12184Orientation.signs 12 0xb98686b9b98686b9b98686b9b98686b9b98686b092b6b6a7)) = box12184_13_gram95_run32 := by decide +kernel

private theorem box12184_13_gram95_run : box12184_13_gram94_left.bind (run row12184Orientation.signs 44 0xb98686b9b98686b9b98686b9b98686b9b98686b092b6b6a7a675b1736052653240a1b2a032a06370a250a13086b953b7b3756375b075b3a2a05260526532a6b032a0637053705360a250b0a56375a075a0526052a2506520) = box12184_13_gram95_run32 :=
  run_from_eq row12184Orientation.signs 32 12 0xb98686b9b98686b9b98686b9b98686b9b98686b092b6b6a7a675b1736052653240a1b2a032a06370a250a13086b953b7b3756375b075b3a2a05260526532a6b032a0637053705360a250b0a56375a075a0526052a2506520 box12184_13_gram95_run0_eq (box12184_13_gram95_run32_eq)

private def box12184_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram95_run32 0 0 0 7 (151364090176286) false).map Grid.toRows)
private def box12184_13_gram95_left : Option (Grid 12) := box12184_13_gram95_leftRows.map Grid.ofRows
private theorem box12184_13_gram95_left_eq : splitChild? row12184Orientation.signs box12184_13_gram95_run32 0 0 0 7 (151364090176286) false = box12184_13_gram95_left := by decide +kernel

private def box12184_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram95_run32 0 0 0 7 (151364090176286) true).map Grid.toRows)
private def box12184_13_gram95_right : Option (Grid 12) := box12184_13_gram95_rightRows.map Grid.ofRows
private theorem box12184_13_gram95_right_eq : splitChild? row12184Orientation.signs box12184_13_gram95_run32 0 0 0 7 (151364090176286) true = box12184_13_gram95_right := by decide +kernel

private def box12184_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram95_left.bind (run row12184Orientation.signs 32 0xb19691a461a4b980a98090b691b0b98090b6b98090b690626052a8b0b980a1b7b6a792b690b6b986a67580739062653287b086b0b2a032a06370b1706170a250b075a0757130))).map Grid.toRows)
private def box12184_13_gram96_run0 : Option (Grid 12) := box12184_13_gram96_run0Rows.map Grid.ofRows
private theorem box12184_13_gram96_run0_eq : (box12184_13_gram95_left.bind (run row12184Orientation.signs 32 0xb19691a461a4b980a98090b691b0b98090b6b98090b690626052a8b0b980a1b7b6a792b690b6b986a67580739062653287b086b0b2a032a06370b1706170a250b075a0757130)) = box12184_13_gram96_run0 := by decide +kernel

private def box12184_13_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram96_run0.bind (run row12184Orientation.signs 3 0xb19691a461a4))).map Grid.toRows)
private def box12184_13_gram96_run32 : Option (Grid 12) := box12184_13_gram96_run32Rows.map Grid.ofRows
private theorem box12184_13_gram96_run32_eq : (box12184_13_gram96_run0.bind (run row12184Orientation.signs 3 0xb19691a461a4)) = box12184_13_gram96_run32 := by decide +kernel

private theorem box12184_13_gram96_run : box12184_13_gram95_left.bind (run row12184Orientation.signs 35 0xb19691a461a4b980a98090b691b0b98090b6b98090b690626052a8b0b980a1b7b6a792b690b6b986a67580739062653287b086b0b2a032a06370b1706170a250b075a0757130) = box12184_13_gram96_run32 :=
  run_from_eq row12184Orientation.signs 32 3 0xb19691a461a4b980a98090b691b0b98090b6b98090b690626052a8b0b980a1b7b6a792b690b6b986a67580739062653287b086b0b2a032a06370b1706170a250b075a0757130 box12184_13_gram96_run0_eq (box12184_13_gram96_run32_eq)

def box12184_13_gram96 : Tree 12 := .close 35 0xb19691a461a4b980a98090b691b0b98090b6b98090b690626052a8b0b980a1b7b6a792b690b6b986a67580739062653287b086b0b2a032a06370b1706170a250b075a0757130
private theorem box12184_13_gram96_checked : box12184_13_gram96.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram95_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram96_run (by decide +kernel)

private def box12184_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram95_right.bind (run row12184Orientation.signs 32 0xa062a64164b0b4a061706498849661a440b186b064b0b4a084a0a13086b9a1b7b6a7a67580a3a0526052653240b1a8b0b4a032a0b9806370b170a2505310a3b790b6b075a075607590626052653240b1637053703270b170517072507130))).map Grid.toRows)
private def box12184_13_gram97_run0 : Option (Grid 12) := box12184_13_gram97_run0Rows.map Grid.ofRows
private theorem box12184_13_gram97_run0_eq : (box12184_13_gram95_right.bind (run row12184Orientation.signs 32 0xa062a64164b0b4a061706498849661a440b186b064b0b4a084a0a13086b9a1b7b6a7a67580a3a0526052653240b1a8b0b4a032a0b9806370b170a2505310a3b790b6b075a075607590626052653240b1637053703270b170517072507130)) = box12184_13_gram97_run0 := by decide +kernel

private def box12184_13_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram97_run0.bind (run row12184Orientation.signs 15 0xa062a64164b0b4a061706498849661a440b186b064b0b4a084a0a13086b9))).map Grid.toRows)
private def box12184_13_gram97_run32 : Option (Grid 12) := box12184_13_gram97_run32Rows.map Grid.ofRows
private theorem box12184_13_gram97_run32_eq : (box12184_13_gram97_run0.bind (run row12184Orientation.signs 15 0xa062a64164b0b4a061706498849661a440b186b064b0b4a084a0a13086b9)) = box12184_13_gram97_run32 := by decide +kernel

private theorem box12184_13_gram97_run : box12184_13_gram95_right.bind (run row12184Orientation.signs 47 0xa062a64164b0b4a061706498849661a440b186b064b0b4a084a0a13086b9a1b7b6a7a67580a3a0526052653240b1a8b0b4a032a0b9806370b170a2505310a3b790b6b075a075607590626052653240b1637053703270b170517072507130) = box12184_13_gram97_run32 :=
  run_from_eq row12184Orientation.signs 32 15 0xa062a64164b0b4a061706498849661a440b186b064b0b4a084a0a13086b9a1b7b6a7a67580a3a0526052653240b1a8b0b4a032a0b9806370b170a2505310a3b790b6b075a075607590626052653240b1637053703270b170517072507130 box12184_13_gram97_run0_eq (box12184_13_gram97_run32_eq)

def box12184_13_gram97 : Tree 12 := .close 47 0xa062a64164b0b4a061706498849661a440b186b064b0b4a084a0a13086b9a1b7b6a7a67580a3a0526052653240b1a8b0b4a032a0b9806370b170a2505310a3b790b6b075a075607590626052653240b1637053703270b170517072507130
private theorem box12184_13_gram97_checked : box12184_13_gram97.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram97_run (by decide +kernel)

def box12184_13_gram95 : Tree 12 := .split 44 0xb98686b9b98686b9b98686b9b98686b9b98686b092b6b6a7a675b1736052653240a1b2a032a06370a250a13086b953b7b3756375b075b3a2a05260526532a6b032a0637053705360a250b0a56375a075a0526052a2506520 0 7 (151364090176286) box12184_13_gram96 box12184_13_gram97
private theorem box12184_13_gram95_checked : box12184_13_gram95.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram94_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram95_run box12184_13_gram95_left_eq box12184_13_gram95_right_eq box12184_13_gram96_checked box12184_13_gram97_checked

private def box12184_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram94_right.bind (run row12184Orientation.signs 32 0x51b771b6b196b17591a491b051a0b980a980a1306130a3b790b6b9806370b6a790b6b986b176b0a5a675b375b17561a49062a0526052a8b086b064b053606130652086b9b6a792b6a2b5b2a5b0a5b675a6756375b3a2a052605240a1b2a032a06370a250a130a62065205310b075a0756075a05260525170a2506520))).map Grid.toRows)
private def box12184_13_gram98_run0 : Option (Grid 12) := box12184_13_gram98_run0Rows.map Grid.ofRows
private theorem box12184_13_gram98_run0_eq : (box12184_13_gram94_right.bind (run row12184Orientation.signs 32 0x51b771b6b196b17591a491b051a0b980a980a1306130a3b790b6b9806370b6a790b6b986b176b0a5a675b375b17561a49062a0526052a8b086b064b053606130652086b9b6a792b6a2b5b2a5b0a5b675a6756375b3a2a052605240a1b2a032a06370a250a130a62065205310b075a0756075a05260525170a2506520)) = box12184_13_gram98_run0 := by decide +kernel

private def box12184_13_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram98_run0.bind (run row12184Orientation.signs 30 0x51b771b6b196b17591a491b051a0b980a980a1306130a3b790b6b9806370b6a790b6b986b176b0a5a675b375b17561a49062a0526052a8b086b064b0))).map Grid.toRows)
private def box12184_13_gram98_run32 : Option (Grid 12) := box12184_13_gram98_run32Rows.map Grid.ofRows
private theorem box12184_13_gram98_run32_eq : (box12184_13_gram98_run0.bind (run row12184Orientation.signs 30 0x51b771b6b196b17591a491b051a0b980a980a1306130a3b790b6b9806370b6a790b6b986b176b0a5a675b375b17561a49062a0526052a8b086b064b0)) = box12184_13_gram98_run32 := by decide +kernel

private theorem box12184_13_gram98_run : box12184_13_gram94_right.bind (run row12184Orientation.signs 62 0x51b771b6b196b17591a491b051a0b980a980a1306130a3b790b6b9806370b6a790b6b986b176b0a5a675b375b17561a49062a0526052a8b086b064b053606130652086b9b6a792b6a2b5b2a5b0a5b675a6756375b3a2a052605240a1b2a032a06370a250a130a62065205310b075a0756075a05260525170a2506520) = box12184_13_gram98_run32 :=
  run_from_eq row12184Orientation.signs 32 30 0x51b771b6b196b17591a491b051a0b980a980a1306130a3b790b6b9806370b6a790b6b986b176b0a5a675b375b17561a49062a0526052a8b086b064b053606130652086b9b6a792b6a2b5b2a5b0a5b675a6756375b3a2a052605240a1b2a032a06370a250a130a62065205310b075a0756075a05260525170a2506520 box12184_13_gram98_run0_eq (box12184_13_gram98_run32_eq)

def box12184_13_gram98 : Tree 12 := .close 62 0x51b771b6b196b17591a491b051a0b980a980a1306130a3b790b6b9806370b6a790b6b986b176b0a5a675b375b17561a49062a0526052a8b086b064b053606130652086b9b6a792b6a2b5b2a5b0a5b675a6756375b3a2a052605240a1b2a032a06370a250a130a62065205310b075a0756075a05260525170a2506520
private theorem box12184_13_gram98_checked : box12184_13_gram98.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram98_run (by decide +kernel)

def box12184_13_gram94 : Tree 12 := .split 4 0x6370a07560757130 0 5 (174970418260589) box12184_13_gram95 box12184_13_gram98
private theorem box12184_13_gram94_checked : box12184_13_gram94.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram84_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram94_run box12184_13_gram94_left_eq box12184_13_gram94_right_eq box12184_13_gram95_checked box12184_13_gram98_checked

def box12184_13_gram84 : Tree 12 := .split 1 0xa052 0 7 (141016684780464) box12184_13_gram85 box12184_13_gram94
theorem box12184_13_gram84_checked : box12184_13_gram84.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram84_run box12184_13_gram84_left_eq box12184_13_gram84_right_eq box12184_13_gram85_checked box12184_13_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
