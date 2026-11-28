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
private def box12184_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram91_left.bind (run row12184Orientation.signs 5 0x613063706375a0526052))).map Grid.toRows)
private def box12184_14_gram92_run0 : Option (Grid 12) := box12184_14_gram92_run0Rows.map Grid.ofRows
private theorem box12184_14_gram92_run0_eq : (box12184_14_gram91_left.bind (run row12184Orientation.signs 5 0x613063706375a0526052)) = box12184_14_gram92_run0 := by decide +kernel

private theorem box12184_14_gram92_run : box12184_14_gram91_left.bind (run row12184Orientation.signs 5 0x613063706375a0526052) = box12184_14_gram92_run0 :=
  box12184_14_gram92_run0_eq

private def box12184_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram92_run0 0 0 0 7 (141341727686333) false).map Grid.toRows)
private def box12184_14_gram92_left : Option (Grid 12) := box12184_14_gram92_leftRows.map Grid.ofRows
private theorem box12184_14_gram92_left_eq : splitChild? row12184Orientation.signs box12184_14_gram92_run0 0 0 0 7 (141341727686333) false = box12184_14_gram92_left := by decide +kernel

private def box12184_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram92_run0 0 0 0 7 (141341727686333) true).map Grid.toRows)
private def box12184_14_gram92_right : Option (Grid 12) := box12184_14_gram92_rightRows.map Grid.ofRows
private theorem box12184_14_gram92_right_eq : splitChild? row12184Orientation.signs box12184_14_gram92_run0 0 0 0 7 (141341727686333) true = box12184_14_gram92_right := by decide +kernel

private def box12184_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram92_left.bind (run row12184Orientation.signs 4 0xb0a5a07551707130))).map Grid.toRows)
private def box12184_14_gram93_run0 : Option (Grid 12) := box12184_14_gram93_run0Rows.map Grid.ofRows
private theorem box12184_14_gram93_run0_eq : (box12184_14_gram92_left.bind (run row12184Orientation.signs 4 0xb0a5a07551707130)) = box12184_14_gram93_run0 := by decide +kernel

private theorem box12184_14_gram93_run : box12184_14_gram92_left.bind (run row12184Orientation.signs 4 0xb0a5a07551707130) = box12184_14_gram93_run0 :=
  box12184_14_gram93_run0_eq

private def box12184_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram93_run0 0 0 0 5 (175476098089294) false).map Grid.toRows)
private def box12184_14_gram93_left : Option (Grid 12) := box12184_14_gram93_leftRows.map Grid.ofRows
private theorem box12184_14_gram93_left_eq : splitChild? row12184Orientation.signs box12184_14_gram93_run0 0 0 0 5 (175476098089294) false = box12184_14_gram93_left := by decide +kernel

private def box12184_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram93_run0 0 0 0 5 (175476098089294) true).map Grid.toRows)
private def box12184_14_gram93_right : Option (Grid 12) := box12184_14_gram93_rightRows.map Grid.ofRows
private theorem box12184_14_gram93_right_eq : splitChild? row12184Orientation.signs box12184_14_gram93_run0 0 0 0 5 (175476098089294) true = box12184_14_gram93_right := by decide +kernel

private def box12184_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram93_left.bind (run row12184Orientation.signs 8 0xb183817387b053b7b3a5b07553705310))).map Grid.toRows)
private def box12184_14_gram94_run0 : Option (Grid 12) := box12184_14_gram94_run0Rows.map Grid.ofRows
private theorem box12184_14_gram94_run0_eq : (box12184_14_gram93_left.bind (run row12184Orientation.signs 8 0xb183817387b053b7b3a5b07553705310)) = box12184_14_gram94_run0 := by decide +kernel

private theorem box12184_14_gram94_run : box12184_14_gram93_left.bind (run row12184Orientation.signs 8 0xb183817387b053b7b3a5b07553705310) = box12184_14_gram94_run0 :=
  box12184_14_gram94_run0_eq

private def box12184_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram94_run0 0 0 0 7 (131182598986461) false).map Grid.toRows)
private def box12184_14_gram94_left : Option (Grid 12) := box12184_14_gram94_leftRows.map Grid.ofRows
private theorem box12184_14_gram94_left_eq : splitChild? row12184Orientation.signs box12184_14_gram94_run0 0 0 0 7 (131182598986461) false = box12184_14_gram94_left := by decide +kernel

private def box12184_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram94_run0 0 0 0 7 (131182598986461) true).map Grid.toRows)
private def box12184_14_gram94_right : Option (Grid 12) := box12184_14_gram94_rightRows.map Grid.ofRows
private theorem box12184_14_gram94_right_eq : splitChild? row12184Orientation.signs box12184_14_gram94_run0 0 0 0 7 (131182598986461) true = box12184_14_gram94_right := by decide +kernel

private def box12184_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram94_left.bind (run row12184Orientation.signs 32 0x6375807365326071637561b4653240a1a67187b064b086b9a1b7b18340a16170a1b7b3756375b1756175b075a075b07360726532637053703270517072507130))).map Grid.toRows)
private def box12184_14_gram95_run0 : Option (Grid 12) := box12184_14_gram95_run0Rows.map Grid.ofRows
private theorem box12184_14_gram95_run0_eq : (box12184_14_gram94_left.bind (run row12184Orientation.signs 32 0x6375807365326071637561b4653240a1a67187b064b086b9a1b7b18340a16170a1b7b3756375b1756175b075a075b07360726532637053703270517072507130)) = box12184_14_gram95_run0 := by decide +kernel

private theorem box12184_14_gram95_run : box12184_14_gram94_left.bind (run row12184Orientation.signs 32 0x6375807365326071637561b4653240a1a67187b064b086b9a1b7b18340a16170a1b7b3756375b1756175b075a075b07360726532637053703270517072507130) = box12184_14_gram95_run0 :=
  box12184_14_gram95_run0_eq

private def box12184_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram95_run0 0 0 0 5 (169833877480425) false).map Grid.toRows)
private def box12184_14_gram95_left : Option (Grid 12) := box12184_14_gram95_leftRows.map Grid.ofRows
private theorem box12184_14_gram95_left_eq : splitChild? row12184Orientation.signs box12184_14_gram95_run0 0 0 0 5 (169833877480425) false = box12184_14_gram95_left := by decide +kernel

private def box12184_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram95_run0 0 0 0 5 (169833877480425) true).map Grid.toRows)
private def box12184_14_gram95_right : Option (Grid 12) := box12184_14_gram95_rightRows.map Grid.ofRows
private theorem box12184_14_gram95_right_eq : splitChild? row12184Orientation.signs box12184_14_gram95_run0 0 0 0 5 (169833877480425) true = box12184_14_gram95_right := by decide +kernel

private def box12184_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram95_left.bind (run row12184Orientation.signs 17 0xb6406498849640a186b084b064b0b4a0b6a740b6a675b075a0756072652121707250))).map Grid.toRows)
private def box12184_14_gram96_run0 : Option (Grid 12) := box12184_14_gram96_run0Rows.map Grid.ofRows
private theorem box12184_14_gram96_run0_eq : (box12184_14_gram95_left.bind (run row12184Orientation.signs 17 0xb6406498849640a186b084b064b0b4a0b6a740b6a675b075a0756072652121707250)) = box12184_14_gram96_run0 := by decide +kernel

private theorem box12184_14_gram96_run : box12184_14_gram95_left.bind (run row12184Orientation.signs 17 0xb6406498849640a186b084b064b0b4a0b6a740b6a675b075a0756072652121707250) = box12184_14_gram96_run0 :=
  box12184_14_gram96_run0_eq

def box12184_14_gram96 : Tree 12 := .close 17 0xb6406498849640a186b084b064b0b4a0b6a740b6a675b075a0756072652121707250
private theorem box12184_14_gram96_checked : box12184_14_gram96.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram96_run (by decide +kernel)

private def box12184_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram95_right.bind (run row12184Orientation.signs 32 0xa6416498a1b78496a67561a4b183653286b084b064b0b4a06370617086b9b6a740b6b986a675b3756375b175b075a07560756072653286705370327051707250))).map Grid.toRows)
private def box12184_14_gram97_run0 : Option (Grid 12) := box12184_14_gram97_run0Rows.map Grid.ofRows
private theorem box12184_14_gram97_run0_eq : (box12184_14_gram95_right.bind (run row12184Orientation.signs 32 0xa6416498a1b78496a67561a4b183653286b084b064b0b4a06370617086b9b6a740b6b986a675b3756375b175b075a07560756072653286705370327051707250)) = box12184_14_gram97_run0 := by decide +kernel

private theorem box12184_14_gram97_run : box12184_14_gram95_right.bind (run row12184Orientation.signs 32 0xa6416498a1b78496a67561a4b183653286b084b064b0b4a06370617086b9b6a740b6b986a675b3756375b175b075a07560756072653286705370327051707250) = box12184_14_gram97_run0 :=
  box12184_14_gram97_run0_eq

def box12184_14_gram97 : Tree 12 := .close 32 0xa6416498a1b78496a67561a4b183653286b084b064b0b4a06370617086b9b6a740b6b986a675b3756375b175b075a07560756072653286705370327051707250
private theorem box12184_14_gram97_checked : box12184_14_gram97.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram97_run (by decide +kernel)

def box12184_14_gram95 : Tree 12 := .split 32 0x6375807365326071637561b4653240a1a67187b064b086b9a1b7b18340a16170a1b7b3756375b1756175b075a075b07360726532637053703270517072507130 0 5 (169833877480425) box12184_14_gram96 box12184_14_gram97
private theorem box12184_14_gram95_checked : box12184_14_gram95.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram95_run box12184_14_gram95_left_eq box12184_14_gram95_right_eq box12184_14_gram96_checked box12184_14_gram97_checked

private def box12184_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram94_right.bind (run row12184Orientation.signs 32 0x86b9b6a7b986a6756375653286b086b9b6a7b986a67563756052653286b040a186b9a1b7b6a76375b18380736532a8b087b0a6b06370a675b3756375b1756175b075a0756075b0738073605265324371637053703270517072507130))).map Grid.toRows)
private def box12184_14_gram98_run0 : Option (Grid 12) := box12184_14_gram98_run0Rows.map Grid.ofRows
private theorem box12184_14_gram98_run0_eq : (box12184_14_gram94_right.bind (run row12184Orientation.signs 32 0x86b9b6a7b986a6756375653286b086b9b6a7b986a67563756052653286b040a186b9a1b7b6a76375b18380736532a8b087b0a6b06370a675b3756375b1756175b075a0756075b0738073605265324371637053703270517072507130)) = box12184_14_gram98_run0 := by decide +kernel

private def box12184_14_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram98_run0.bind (run row12184Orientation.signs 14 0x86b9b6a7b986a6756375653286b086b9b6a7b986a675637560526532))).map Grid.toRows)
private def box12184_14_gram98_run32 : Option (Grid 12) := box12184_14_gram98_run32Rows.map Grid.ofRows
private theorem box12184_14_gram98_run32_eq : (box12184_14_gram98_run0.bind (run row12184Orientation.signs 14 0x86b9b6a7b986a6756375653286b086b9b6a7b986a675637560526532)) = box12184_14_gram98_run32 := by decide +kernel

private theorem box12184_14_gram98_run : box12184_14_gram94_right.bind (run row12184Orientation.signs 46 0x86b9b6a7b986a6756375653286b086b9b6a7b986a67563756052653286b040a186b9a1b7b6a76375b18380736532a8b087b0a6b06370a675b3756375b1756175b075a0756075b0738073605265324371637053703270517072507130) = box12184_14_gram98_run32 :=
  run_from_eq row12184Orientation.signs 32 14 0x86b9b6a7b986a6756375653286b086b9b6a7b986a67563756052653286b040a186b9a1b7b6a76375b18380736532a8b087b0a6b06370a675b3756375b1756175b075a0756075b0738073605265324371637053703270517072507130 box12184_14_gram98_run0_eq (box12184_14_gram98_run32_eq)

private def box12184_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram98_run32 0 0 0 5 (169833877480425) false).map Grid.toRows)
private def box12184_14_gram98_left : Option (Grid 12) := box12184_14_gram98_leftRows.map Grid.ofRows
private theorem box12184_14_gram98_left_eq : splitChild? row12184Orientation.signs box12184_14_gram98_run32 0 0 0 5 (169833877480425) false = box12184_14_gram98_left := by decide +kernel

private def box12184_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram98_run32 0 0 0 5 (169833877480425) true).map Grid.toRows)
private def box12184_14_gram98_right : Option (Grid 12) := box12184_14_gram98_rightRows.map Grid.ofRows
private theorem box12184_14_gram98_right_eq : splitChild? row12184Orientation.signs box12184_14_gram98_run32 0 0 0 5 (169833877480425) true = box12184_14_gram98_right := by decide +kernel

private def box12184_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram98_left.bind (run row12184Orientation.signs 32 0x61a4a643432164b06498a1b742b68496a6756375b183653240a186b064b0b4a084a042a032a06170a25086b9a3b7b6a740b6b986a675b3756375b275b075a0756072653264b05370327021707250))).map Grid.toRows)
private def box12184_14_gram99_run0 : Option (Grid 12) := box12184_14_gram99_run0Rows.map Grid.ofRows
private theorem box12184_14_gram99_run0_eq : (box12184_14_gram98_left.bind (run row12184Orientation.signs 32 0x61a4a643432164b06498a1b742b68496a6756375b183653240a186b064b0b4a084a042a032a06170a25086b9a3b7b6a740b6b986a675b3756375b275b075a0756072653264b05370327021707250)) = box12184_14_gram99_run0 := by decide +kernel

private def box12184_14_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram99_run0.bind (run row12184Orientation.signs 7 0x61a4a643432164b06498a1b742b6))).map Grid.toRows)
private def box12184_14_gram99_run32 : Option (Grid 12) := box12184_14_gram99_run32Rows.map Grid.ofRows
private theorem box12184_14_gram99_run32_eq : (box12184_14_gram99_run0.bind (run row12184Orientation.signs 7 0x61a4a643432164b06498a1b742b6)) = box12184_14_gram99_run32 := by decide +kernel

private theorem box12184_14_gram99_run : box12184_14_gram98_left.bind (run row12184Orientation.signs 39 0x61a4a643432164b06498a1b742b68496a6756375b183653240a186b064b0b4a084a042a032a06170a25086b9a3b7b6a740b6b986a675b3756375b275b075a0756072653264b05370327021707250) = box12184_14_gram99_run32 :=
  run_from_eq row12184Orientation.signs 32 7 0x61a4a643432164b06498a1b742b68496a6756375b183653240a186b064b0b4a084a042a032a06170a25086b9a3b7b6a740b6b986a675b3756375b275b075a0756072653264b05370327021707250 box12184_14_gram99_run0_eq (box12184_14_gram99_run32_eq)

def box12184_14_gram99 : Tree 12 := .close 39 0x61a4a643432164b06498a1b742b68496a6756375b183653240a186b064b0b4a084a042a032a06170a25086b9a3b7b6a740b6b986a675b3756375b275b075a0756072653264b05370327021707250
private theorem box12184_14_gram99_checked : box12184_14_gram99.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram99_run (by decide +kernel)

private def box12184_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram98_right.bind (run row12184Orientation.signs 32 0xa24142a0a15021505120421040b6217661a460526532607164b0b4a06498a1b7b6a740b68496a675637561a4b1836052653240a186b084b064b0b4a06170a25086b9a1b7b6a740b6b986a675b3756375b175b075a07560756052653286b064b05370327051707250))).map Grid.toRows)
private def box12184_14_gram100_run0 : Option (Grid 12) := box12184_14_gram100_run0Rows.map Grid.ofRows
private theorem box12184_14_gram100_run0_eq : (box12184_14_gram98_right.bind (run row12184Orientation.signs 32 0xa24142a0a15021505120421040b6217661a460526532607164b0b4a06498a1b7b6a740b68496a675637561a4b1836052653240a186b084b064b0b4a06170a25086b9a1b7b6a740b6b986a675b3756375b175b075a07560756052653286b064b05370327051707250)) = box12184_14_gram100_run0 := by decide +kernel

private def box12184_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram100_run0.bind (run row12184Orientation.signs 20 0xa24142a0a15021505120421040b6217661a460526532607164b0b4a06498a1b7b6a740b68496a675))).map Grid.toRows)
private def box12184_14_gram100_run32 : Option (Grid 12) := box12184_14_gram100_run32Rows.map Grid.ofRows
private theorem box12184_14_gram100_run32_eq : (box12184_14_gram100_run0.bind (run row12184Orientation.signs 20 0xa24142a0a15021505120421040b6217661a460526532607164b0b4a06498a1b7b6a740b68496a675)) = box12184_14_gram100_run32 := by decide +kernel

private theorem box12184_14_gram100_run : box12184_14_gram98_right.bind (run row12184Orientation.signs 52 0xa24142a0a15021505120421040b6217661a460526532607164b0b4a06498a1b7b6a740b68496a675637561a4b1836052653240a186b084b064b0b4a06170a25086b9a1b7b6a740b6b986a675b3756375b175b075a07560756052653286b064b05370327051707250) = box12184_14_gram100_run32 :=
  run_from_eq row12184Orientation.signs 32 20 0xa24142a0a15021505120421040b6217661a460526532607164b0b4a06498a1b7b6a740b68496a675637561a4b1836052653240a186b084b064b0b4a06170a25086b9a1b7b6a740b6b986a675b3756375b175b075a07560756052653286b064b05370327051707250 box12184_14_gram100_run0_eq (box12184_14_gram100_run32_eq)

def box12184_14_gram100 : Tree 12 := .close 52 0xa24142a0a15021505120421040b6217661a460526532607164b0b4a06498a1b7b6a740b68496a675637561a4b1836052653240a186b084b064b0b4a06170a25086b9a1b7b6a740b6b986a675b3756375b175b075a07560756052653286b064b05370327051707250
private theorem box12184_14_gram100_checked : box12184_14_gram100.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram100_run (by decide +kernel)

def box12184_14_gram98 : Tree 12 := .split 46 0x86b9b6a7b986a6756375653286b086b9b6a7b986a67563756052653286b040a186b9a1b7b6a76375b18380736532a8b087b0a6b06370a675b3756375b1756175b075a0756075b0738073605265324371637053703270517072507130 0 5 (169833877480425) box12184_14_gram99 box12184_14_gram100
private theorem box12184_14_gram98_checked : box12184_14_gram98.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram94_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram98_run box12184_14_gram98_left_eq box12184_14_gram98_right_eq box12184_14_gram99_checked box12184_14_gram100_checked

def box12184_14_gram94 : Tree 12 := .split 8 0xb183817387b053b7b3a5b07553705310 0 7 (131182598986461) box12184_14_gram95 box12184_14_gram98
private theorem box12184_14_gram94_checked : box12184_14_gram94.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram94_run box12184_14_gram94_left_eq box12184_14_gram94_right_eq box12184_14_gram95_checked box12184_14_gram98_checked

private def box12184_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram93_right.bind (run row12184Orientation.signs 18 0xb1a2a6b0b2a5b1a55170a250a13051205310b0a5b075a075607560526570517021707250))).map Grid.toRows)
private def box12184_14_gram101_run0 : Option (Grid 12) := box12184_14_gram101_run0Rows.map Grid.ofRows
private theorem box12184_14_gram101_run0_eq : (box12184_14_gram93_right.bind (run row12184Orientation.signs 18 0xb1a2a6b0b2a5b1a55170a250a13051205310b0a5b075a075607560526570517021707250)) = box12184_14_gram101_run0 := by decide +kernel

private theorem box12184_14_gram101_run : box12184_14_gram93_right.bind (run row12184Orientation.signs 18 0xb1a2a6b0b2a5b1a55170a250a13051205310b0a5b075a075607560526570517021707250) = box12184_14_gram101_run0 :=
  box12184_14_gram101_run0_eq

private def box12184_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram101_run0 0 0 0 7 (131182598986461) false).map Grid.toRows)
private def box12184_14_gram101_left : Option (Grid 12) := box12184_14_gram101_leftRows.map Grid.ofRows
private theorem box12184_14_gram101_left_eq : splitChild? row12184Orientation.signs box12184_14_gram101_run0 0 0 0 7 (131182598986461) false = box12184_14_gram101_left := by decide +kernel

private def box12184_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram101_run0 0 0 0 7 (131182598986461) true).map Grid.toRows)
private def box12184_14_gram101_right : Option (Grid 12) := box12184_14_gram101_rightRows.map Grid.ofRows
private theorem box12184_14_gram101_right_eq : splitChild? row12184Orientation.signs box12184_14_gram101_run0 0 0 0 7 (131182598986461) true = box12184_14_gram101_right := by decide +kernel

private def box12184_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram101_left.bind (run row12184Orientation.signs 29 0x86b9b98686b9b98664b063706052653240a1637086b9a1b763758073653287b086b0b17063756175b075a0756052653263705370327072507130))).map Grid.toRows)
private def box12184_14_gram102_run0 : Option (Grid 12) := box12184_14_gram102_run0Rows.map Grid.ofRows
private theorem box12184_14_gram102_run0_eq : (box12184_14_gram101_left.bind (run row12184Orientation.signs 29 0x86b9b98686b9b98664b063706052653240a1637086b9a1b763758073653287b086b0b17063756175b075a0756052653263705370327072507130)) = box12184_14_gram102_run0 := by decide +kernel

private theorem box12184_14_gram102_run : box12184_14_gram101_left.bind (run row12184Orientation.signs 29 0x86b9b98686b9b98664b063706052653240a1637086b9a1b763758073653287b086b0b17063756175b075a0756052653263705370327072507130) = box12184_14_gram102_run0 :=
  box12184_14_gram102_run0_eq

private def box12184_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram102_run0 0 0 0 5 (181118318698162) false).map Grid.toRows)
private def box12184_14_gram102_left : Option (Grid 12) := box12184_14_gram102_leftRows.map Grid.ofRows
private theorem box12184_14_gram102_left_eq : splitChild? row12184Orientation.signs box12184_14_gram102_run0 0 0 0 5 (181118318698162) false = box12184_14_gram102_left := by decide +kernel

private def box12184_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram102_run0 0 0 0 5 (181118318698162) true).map Grid.toRows)
private def box12184_14_gram102_right : Option (Grid 12) := box12184_14_gram102_rightRows.map Grid.ofRows
private theorem box12184_14_gram102_right_eq : splitChild? row12184Orientation.signs box12184_14_gram102_run0 0 0 0 5 (181118318698162) true = box12184_14_gram102_right := by decide +kernel

private def box12184_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram102_left.bind (run row12184Orientation.signs 32 0xa641617064988496a67561a4869460726532726186b064b0b4a084a06498b6a740b68496a675637561a48073653240a1a8b087b086b084b064b0b4a05310a1b7b6a740b6a6756375b175b075a0756072653253703270517021707250))).map Grid.toRows)
private def box12184_14_gram103_run0 : Option (Grid 12) := box12184_14_gram103_run0Rows.map Grid.ofRows
private theorem box12184_14_gram103_run0_eq : (box12184_14_gram102_left.bind (run row12184Orientation.signs 32 0xa641617064988496a67561a4869460726532726186b064b0b4a084a06498b6a740b68496a675637561a48073653240a1a8b087b086b084b064b0b4a05310a1b7b6a740b6a6756375b175b075a0756072653253703270517021707250)) = box12184_14_gram103_run0 := by decide +kernel

private def box12184_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram103_run0.bind (run row12184Orientation.signs 14 0xa641617064988496a67561a4869460726532726186b064b0b4a084a0))).map Grid.toRows)
private def box12184_14_gram103_run32 : Option (Grid 12) := box12184_14_gram103_run32Rows.map Grid.ofRows
private theorem box12184_14_gram103_run32_eq : (box12184_14_gram103_run0.bind (run row12184Orientation.signs 14 0xa641617064988496a67561a4869460726532726186b064b0b4a084a0)) = box12184_14_gram103_run32 := by decide +kernel

private theorem box12184_14_gram103_run : box12184_14_gram102_left.bind (run row12184Orientation.signs 46 0xa641617064988496a67561a4869460726532726186b064b0b4a084a06498b6a740b68496a675637561a48073653240a1a8b087b086b084b064b0b4a05310a1b7b6a740b6a6756375b175b075a0756072653253703270517021707250) = box12184_14_gram103_run32 :=
  run_from_eq row12184Orientation.signs 32 14 0xa641617064988496a67561a4869460726532726186b064b0b4a084a06498b6a740b68496a675637561a48073653240a1a8b087b086b084b064b0b4a05310a1b7b6a740b6a6756375b175b075a0756072653253703270517021707250 box12184_14_gram103_run0_eq (box12184_14_gram103_run32_eq)

def box12184_14_gram103 : Tree 12 := .close 46 0xa641617064988496a67561a4869460726532726186b064b0b4a084a06498b6a740b68496a675637561a48073653240a1a8b087b086b084b064b0b4a05310a1b7b6a740b6a6756375b175b075a0756072653253703270517021707250
private theorem box12184_14_gram103_checked : box12184_14_gram103.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram103_run (by decide +kernel)

private def box12184_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram102_right.bind (run row12184Orientation.signs 32 0xb6406498b6a740b68496a67586946052653286b084b064b0b4a0b6a740b68496a67563756052653240a186b064b063705310a1b7b6a7a6756375b175b075a0756075605265325370327051707250))).map Grid.toRows)
private def box12184_14_gram104_run0 : Option (Grid 12) := box12184_14_gram104_run0Rows.map Grid.ofRows
private theorem box12184_14_gram104_run0_eq : (box12184_14_gram102_right.bind (run row12184Orientation.signs 32 0xb6406498b6a740b68496a67586946052653286b084b064b0b4a0b6a740b68496a67563756052653240a186b064b063705310a1b7b6a7a6756375b175b075a0756075605265325370327051707250)) = box12184_14_gram104_run0 := by decide +kernel

private def box12184_14_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram104_run0.bind (run row12184Orientation.signs 7 0xb6406498b6a740b68496a6758694))).map Grid.toRows)
private def box12184_14_gram104_run32 : Option (Grid 12) := box12184_14_gram104_run32Rows.map Grid.ofRows
private theorem box12184_14_gram104_run32_eq : (box12184_14_gram104_run0.bind (run row12184Orientation.signs 7 0xb6406498b6a740b68496a6758694)) = box12184_14_gram104_run32 := by decide +kernel

private theorem box12184_14_gram104_run : box12184_14_gram102_right.bind (run row12184Orientation.signs 39 0xb6406498b6a740b68496a67586946052653286b084b064b0b4a0b6a740b68496a67563756052653240a186b064b063705310a1b7b6a7a6756375b175b075a0756075605265325370327051707250) = box12184_14_gram104_run32 :=
  run_from_eq row12184Orientation.signs 32 7 0xb6406498b6a740b68496a67586946052653286b084b064b0b4a0b6a740b68496a67563756052653240a186b064b063705310a1b7b6a7a6756375b175b075a0756075605265325370327051707250 box12184_14_gram104_run0_eq (box12184_14_gram104_run32_eq)

def box12184_14_gram104 : Tree 12 := .close 39 0xb6406498b6a740b68496a67586946052653286b084b064b0b4a0b6a740b68496a67563756052653240a186b064b063705310a1b7b6a7a6756375b175b075a0756075605265325370327051707250
private theorem box12184_14_gram104_checked : box12184_14_gram104.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram104_run (by decide +kernel)

def box12184_14_gram102 : Tree 12 := .split 29 0x86b9b98686b9b98664b063706052653240a1637086b9a1b763758073653287b086b0b17063756175b075a0756052653263705370327072507130 0 5 (181118318698162) box12184_14_gram103 box12184_14_gram104
private theorem box12184_14_gram102_checked : box12184_14_gram102.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram102_run box12184_14_gram102_left_eq box12184_14_gram102_right_eq box12184_14_gram103_checked box12184_14_gram104_checked

private def box12184_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram101_right.bind (run row12184Orientation.signs 32 0xb19691a4b980a980617090b691b0b980b6a790b6a67560526532a8b0b9806370b6a790b6b986a67563759062605286b9a1b792b686b0b2a0b170a25065205310b6a7a6756175b075a075607560526532637053703270517072507130))).map Grid.toRows)
private def box12184_14_gram105_run0 : Option (Grid 12) := box12184_14_gram105_run0Rows.map Grid.ofRows
private theorem box12184_14_gram105_run0_eq : (box12184_14_gram101_right.bind (run row12184Orientation.signs 32 0xb19691a4b980a980617090b691b0b980b6a790b6a67560526532a8b0b9806370b6a790b6b986a67563759062605286b9a1b792b686b0b2a0b170a25065205310b6a7a6756175b075a075607560526532637053703270517072507130)) = box12184_14_gram105_run0 := by decide +kernel

private def box12184_14_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram105_run0.bind (run row12184Orientation.signs 14 0xb19691a4b980a980617090b691b0b980b6a790b6a67560526532a8b0))).map Grid.toRows)
private def box12184_14_gram105_run32 : Option (Grid 12) := box12184_14_gram105_run32Rows.map Grid.ofRows
private theorem box12184_14_gram105_run32_eq : (box12184_14_gram105_run0.bind (run row12184Orientation.signs 14 0xb19691a4b980a980617090b691b0b980b6a790b6a67560526532a8b0)) = box12184_14_gram105_run32 := by decide +kernel

private theorem box12184_14_gram105_run : box12184_14_gram101_right.bind (run row12184Orientation.signs 46 0xb19691a4b980a980617090b691b0b980b6a790b6a67560526532a8b0b9806370b6a790b6b986a67563759062605286b9a1b792b686b0b2a0b170a25065205310b6a7a6756175b075a075607560526532637053703270517072507130) = box12184_14_gram105_run32 :=
  run_from_eq row12184Orientation.signs 32 14 0xb19691a4b980a980617090b691b0b980b6a790b6a67560526532a8b0b9806370b6a790b6b986a67563759062605286b9a1b792b686b0b2a0b170a25065205310b6a7a6756175b075a075607560526532637053703270517072507130 box12184_14_gram105_run0_eq (box12184_14_gram105_run32_eq)

def box12184_14_gram105 : Tree 12 := .close 46 0xb19691a4b980a980617090b691b0b980b6a790b6a67560526532a8b0b9806370b6a790b6b986a67563759062605286b9a1b792b686b0b2a0b170a25065205310b6a7a6756175b075a075607560526532637053703270517072507130
private theorem box12184_14_gram105_checked : box12184_14_gram105.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram105_run (by decide +kernel)

def box12184_14_gram101 : Tree 12 := .split 18 0xb1a2a6b0b2a5b1a55170a250a13051205310b0a5b075a075607560526570517021707250 0 7 (131182598986461) box12184_14_gram102 box12184_14_gram105
private theorem box12184_14_gram101_checked : box12184_14_gram101.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram93_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram101_run box12184_14_gram101_left_eq box12184_14_gram101_right_eq box12184_14_gram102_checked box12184_14_gram105_checked

def box12184_14_gram93 : Tree 12 := .split 4 0xb0a5a07551707130 0 5 (175476098089294) box12184_14_gram94 box12184_14_gram101
private theorem box12184_14_gram93_checked : box12184_14_gram93.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram93_run box12184_14_gram93_left_eq box12184_14_gram93_right_eq box12184_14_gram94_checked box12184_14_gram101_checked

private def box12184_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram92_right.bind (run row12184Orientation.signs 9 0xa6b06130b0a5b075a0756075605265706370))).map Grid.toRows)
private def box12184_14_gram106_run0 : Option (Grid 12) := box12184_14_gram106_run0Rows.map Grid.ofRows
private theorem box12184_14_gram106_run0_eq : (box12184_14_gram92_right.bind (run row12184Orientation.signs 9 0xa6b06130b0a5b075a0756075605265706370)) = box12184_14_gram106_run0 := by decide +kernel

private theorem box12184_14_gram106_run : box12184_14_gram92_right.bind (run row12184Orientation.signs 9 0xa6b06130b0a5b075a0756075605265706370) = box12184_14_gram106_run0 :=
  box12184_14_gram106_run0_eq

private def box12184_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram106_run0 0 0 0 5 (175476098089294) false).map Grid.toRows)
private def box12184_14_gram106_left : Option (Grid 12) := box12184_14_gram106_leftRows.map Grid.ofRows
private theorem box12184_14_gram106_left_eq : splitChild? row12184Orientation.signs box12184_14_gram106_run0 0 0 0 5 (175476098089294) false = box12184_14_gram106_left := by decide +kernel

private def box12184_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram106_run0 0 0 0 5 (175476098089294) true).map Grid.toRows)
private def box12184_14_gram106_right : Option (Grid 12) := box12184_14_gram106_rightRows.map Grid.ofRows
private theorem box12184_14_gram106_right_eq : splitChild? row12184Orientation.signs box12184_14_gram106_run0 0 0 0 5 (175476098089294) true = box12184_14_gram106_right := by decide +kernel

private def box12184_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram106_left.bind (run row12184Orientation.signs 31 0x86b992b6b9866375b173605286b0b2a032a0a250a13053b7b6a7a675b375b3a2a0525360a250652086b9b2a5b0a56375b075a075a052605232a0a2506520))).map Grid.toRows)
private def box12184_14_gram107_run0 : Option (Grid 12) := box12184_14_gram107_run0Rows.map Grid.ofRows
private theorem box12184_14_gram107_run0_eq : (box12184_14_gram106_left.bind (run row12184Orientation.signs 31 0x86b992b6b9866375b173605286b0b2a032a0a250a13053b7b6a7a675b375b3a2a0525360a250652086b9b2a5b0a56375b075a075a052605232a0a2506520)) = box12184_14_gram107_run0 := by decide +kernel

private theorem box12184_14_gram107_run : box12184_14_gram106_left.bind (run row12184Orientation.signs 31 0x86b992b6b9866375b173605286b0b2a032a0a250a13053b7b6a7a675b375b3a2a0525360a250652086b9b2a5b0a56375b075a075a052605232a0a2506520) = box12184_14_gram107_run0 :=
  box12184_14_gram107_run0_eq

private def box12184_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram107_run0 0 0 0 7 (151500856386204) false).map Grid.toRows)
private def box12184_14_gram107_left : Option (Grid 12) := box12184_14_gram107_leftRows.map Grid.ofRows
private theorem box12184_14_gram107_left_eq : splitChild? row12184Orientation.signs box12184_14_gram107_run0 0 0 0 7 (151500856386204) false = box12184_14_gram107_left := by decide +kernel

private def box12184_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram107_run0 0 0 0 7 (151500856386204) true).map Grid.toRows)
private def box12184_14_gram107_right : Option (Grid 12) := box12184_14_gram107_rightRows.map Grid.ofRows
private theorem box12184_14_gram107_right_eq : splitChild? row12184Orientation.signs box12184_14_gram107_run0 0 0 0 7 (151500856386204) true = box12184_14_gram107_right := by decide +kernel

private def box12184_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram107_left.bind (run row12184Orientation.signs 32 0xa941a9b091b0b190b980a1b790b6b19690b491a461a490a491b0b980a980617090b6b980b6a790b6a6756532a8b0b9806370b6a790b6a6756375807390626052653287b0b9806370a1b7b6a792b690b6b986a6756375807390626052653240b140a187b086b0b2a032a06370b170a250b6a7a6756375b075a075b1a2605265326370537021707130))).map Grid.toRows)
private def box12184_14_gram108_run0 : Option (Grid 12) := box12184_14_gram108_run0Rows.map Grid.ofRows
private theorem box12184_14_gram108_run0_eq : (box12184_14_gram107_left.bind (run row12184Orientation.signs 32 0xa941a9b091b0b190b980a1b790b6b19690b491a461a490a491b0b980a980617090b6b980b6a790b6a6756532a8b0b9806370b6a790b6a6756375807390626052653287b0b9806370a1b7b6a792b690b6b986a6756375807390626052653240b140a187b086b0b2a032a06370b170a250b6a7a6756375b075a075b1a2605265326370537021707130)) = box12184_14_gram108_run0 := by decide +kernel

private def box12184_14_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram108_run0.bind (run row12184Orientation.signs 32 0xa941a9b091b0b190b980a1b790b6b19690b491a461a490a491b0b980a980617090b6b980b6a790b6a6756532a8b0b9806370b6a790b6a6756375807390626052653287b0b9806370))).map Grid.toRows)
private def box12184_14_gram108_run32 : Option (Grid 12) := box12184_14_gram108_run32Rows.map Grid.ofRows
private theorem box12184_14_gram108_run32_eq : (box12184_14_gram108_run0.bind (run row12184Orientation.signs 32 0xa941a9b091b0b190b980a1b790b6b19690b491a461a490a491b0b980a980617090b6b980b6a790b6a6756532a8b0b9806370b6a790b6a6756375807390626052653287b0b9806370)) = box12184_14_gram108_run32 := by decide +kernel

private def box12184_14_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram108_run32.bind (run row12184Orientation.signs 4 0xa941a9b091b0b190))).map Grid.toRows)
private def box12184_14_gram108_run64 : Option (Grid 12) := box12184_14_gram108_run64Rows.map Grid.ofRows
private theorem box12184_14_gram108_run64_eq : (box12184_14_gram108_run32.bind (run row12184Orientation.signs 4 0xa941a9b091b0b190)) = box12184_14_gram108_run64 := by decide +kernel

private theorem box12184_14_gram108_run : box12184_14_gram107_left.bind (run row12184Orientation.signs 68 0xa941a9b091b0b190b980a1b790b6b19690b491a461a490a491b0b980a980617090b6b980b6a790b6a6756532a8b0b9806370b6a790b6a6756375807390626052653287b0b9806370a1b7b6a792b690b6b986a6756375807390626052653240b140a187b086b0b2a032a06370b170a250b6a7a6756375b075a075b1a2605265326370537021707130) = box12184_14_gram108_run64 :=
  run_from_eq row12184Orientation.signs 32 36 0xa941a9b091b0b190b980a1b790b6b19690b491a461a490a491b0b980a980617090b6b980b6a790b6a6756532a8b0b9806370b6a790b6a6756375807390626052653287b0b9806370a1b7b6a792b690b6b986a6756375807390626052653240b140a187b086b0b2a032a06370b170a250b6a7a6756375b075a075b1a2605265326370537021707130 box12184_14_gram108_run0_eq (run_from_eq row12184Orientation.signs 32 4 0xa941a9b091b0b190b980a1b790b6b19690b491a461a490a491b0b980a980617090b6b980b6a790b6a6756532a8b0b9806370b6a790b6a6756375807390626052653287b0b9806370 box12184_14_gram108_run32_eq (box12184_14_gram108_run64_eq))

def box12184_14_gram108 : Tree 12 := .close 68 0xa941a9b091b0b190b980a1b790b6b19690b491a461a490a491b0b980a980617090b6b980b6a790b6a6756532a8b0b9806370b6a790b6a6756375807390626052653287b0b9806370a1b7b6a792b690b6b986a6756375807390626052653240b140a187b086b0b2a032a06370b170a250b6a7a6756375b075a075b1a2605265326370537021707130
private theorem box12184_14_gram108_checked : box12184_14_gram108.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram107_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram108_run (by decide +kernel)

private def box12184_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram107_right.bind (run row12184Orientation.signs 32 0xa0414098a1b790b6b19691a461a4b16480a36052653264b0b4a084a032a0b980a98063706170a130649890b640b68496a2b540b1a8b086b064b0b4a084a0b2a0b980b6a790b6b986a67580a39062a0526052653240b140a1a8b086b032a06370b170a2505310a3b7b6a7a675b375b075a0756075b17360526532637053703270517072507130))).map Grid.toRows)
private def box12184_14_gram109_run0 : Option (Grid 12) := box12184_14_gram109_run0Rows.map Grid.ofRows
private theorem box12184_14_gram109_run0_eq : (box12184_14_gram107_right.bind (run row12184Orientation.signs 32 0xa0414098a1b790b6b19691a461a4b16480a36052653264b0b4a084a032a0b980a98063706170a130649890b640b68496a2b540b1a8b086b064b0b4a084a0b2a0b980b6a790b6b986a67580a39062a0526052653240b140a1a8b086b032a06370b170a2505310a3b7b6a7a675b375b075a0756075b17360526532637053703270517072507130)) = box12184_14_gram109_run0 := by decide +kernel

private def box12184_14_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram109_run0.bind (run row12184Orientation.signs 32 0xa0414098a1b790b6b19691a461a4b16480a36052653264b0b4a084a032a0b980a98063706170a130649890b640b68496a2b540b1a8b086b064b0b4a084a0b2a0b980b6a790b6))).map Grid.toRows)
private def box12184_14_gram109_run32 : Option (Grid 12) := box12184_14_gram109_run32Rows.map Grid.ofRows
private theorem box12184_14_gram109_run32_eq : (box12184_14_gram109_run0.bind (run row12184Orientation.signs 32 0xa0414098a1b790b6b19691a461a4b16480a36052653264b0b4a084a032a0b980a98063706170a130649890b640b68496a2b540b1a8b086b064b0b4a084a0b2a0b980b6a790b6)) = box12184_14_gram109_run32 := by decide +kernel

private def box12184_14_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram109_run32.bind (run row12184Orientation.signs 3 0xa0414098a1b7))).map Grid.toRows)
private def box12184_14_gram109_run64 : Option (Grid 12) := box12184_14_gram109_run64Rows.map Grid.ofRows
private theorem box12184_14_gram109_run64_eq : (box12184_14_gram109_run32.bind (run row12184Orientation.signs 3 0xa0414098a1b7)) = box12184_14_gram109_run64 := by decide +kernel

private theorem box12184_14_gram109_run : box12184_14_gram107_right.bind (run row12184Orientation.signs 67 0xa0414098a1b790b6b19691a461a4b16480a36052653264b0b4a084a032a0b980a98063706170a130649890b640b68496a2b540b1a8b086b064b0b4a084a0b2a0b980b6a790b6b986a67580a39062a0526052653240b140a1a8b086b032a06370b170a2505310a3b7b6a7a675b375b075a0756075b17360526532637053703270517072507130) = box12184_14_gram109_run64 :=
  run_from_eq row12184Orientation.signs 32 35 0xa0414098a1b790b6b19691a461a4b16480a36052653264b0b4a084a032a0b980a98063706170a130649890b640b68496a2b540b1a8b086b064b0b4a084a0b2a0b980b6a790b6b986a67580a39062a0526052653240b140a1a8b086b032a06370b170a2505310a3b7b6a7a675b375b075a0756075b17360526532637053703270517072507130 box12184_14_gram109_run0_eq (run_from_eq row12184Orientation.signs 32 3 0xa0414098a1b790b6b19691a461a4b16480a36052653264b0b4a084a032a0b980a98063706170a130649890b640b68496a2b540b1a8b086b064b0b4a084a0b2a0b980b6a790b6 box12184_14_gram109_run32_eq (box12184_14_gram109_run64_eq))

def box12184_14_gram109 : Tree 12 := .close 67 0xa0414098a1b790b6b19691a461a4b16480a36052653264b0b4a084a032a0b980a98063706170a130649890b640b68496a2b540b1a8b086b064b0b4a084a0b2a0b980b6a790b6b986a67580a39062a0526052653240b140a1a8b086b032a06370b170a2505310a3b7b6a7a675b375b075a0756075b17360526532637053703270517072507130
private theorem box12184_14_gram109_checked : box12184_14_gram109.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram107_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram109_run (by decide +kernel)

def box12184_14_gram107 : Tree 12 := .split 31 0x86b992b6b9866375b173605286b0b2a032a0a250a13053b7b6a7a675b375b3a2a0525360a250652086b9b2a5b0a56375b075a075a052605232a0a2506520 0 7 (151500856386204) box12184_14_gram108 box12184_14_gram109
private theorem box12184_14_gram107_checked : box12184_14_gram107.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram106_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram107_run box12184_14_gram107_left_eq box12184_14_gram107_right_eq box12184_14_gram108_checked box12184_14_gram109_checked

private def box12184_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram106_right.bind (run row12184Orientation.signs 32 0xb19691a461a4b1a264b0b2a021a0b980a980a1306130a3b790b6a2b5b2a5b0a5b375a05240a1a8b0b2a0b98063705360b6a790b6b986a2b5b2a5b0a5a67563759062a0526052b2a0b1a0652086b9b6a792b6a2b5b2a5b0a5a675b3a2a0526052b2a032a0a250a13065205310b176b2a5b0a5b675a0756075a05260525170a2506520))).map Grid.toRows)
private def box12184_14_gram110_run0 : Option (Grid 12) := box12184_14_gram110_run0Rows.map Grid.ofRows
private theorem box12184_14_gram110_run0_eq : (box12184_14_gram106_right.bind (run row12184Orientation.signs 32 0xb19691a461a4b1a264b0b2a021a0b980a980a1306130a3b790b6a2b5b2a5b0a5b375a05240a1a8b0b2a0b98063705360b6a790b6b986a2b5b2a5b0a5a67563759062a0526052b2a0b1a0652086b9b6a792b6a2b5b2a5b0a5a675b3a2a0526052b2a032a0a250a13065205310b176b2a5b0a5b675a0756075a05260525170a2506520)) = box12184_14_gram110_run0 := by decide +kernel

private def box12184_14_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram110_run0.bind (run row12184Orientation.signs 32 0xb19691a461a4b1a264b0b2a021a0b980a980a1306130a3b790b6a2b5b2a5b0a5b375a05240a1a8b0b2a0b98063705360b6a790b6b986a2b5b2a5b0a5a67563759062))).map Grid.toRows)
private def box12184_14_gram110_run32 : Option (Grid 12) := box12184_14_gram110_run32Rows.map Grid.ofRows
private theorem box12184_14_gram110_run32_eq : (box12184_14_gram110_run0.bind (run row12184Orientation.signs 32 0xb19691a461a4b1a264b0b2a021a0b980a980a1306130a3b790b6a2b5b2a5b0a5b375a05240a1a8b0b2a0b98063705360b6a790b6b986a2b5b2a5b0a5a67563759062)) = box12184_14_gram110_run32 := by decide +kernel

private def box12184_14_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram110_run32.bind (run row12184Orientation.signs 1 0xb196))).map Grid.toRows)
private def box12184_14_gram110_run64 : Option (Grid 12) := box12184_14_gram110_run64Rows.map Grid.ofRows
private theorem box12184_14_gram110_run64_eq : (box12184_14_gram110_run32.bind (run row12184Orientation.signs 1 0xb196)) = box12184_14_gram110_run64 := by decide +kernel

private theorem box12184_14_gram110_run : box12184_14_gram106_right.bind (run row12184Orientation.signs 65 0xb19691a461a4b1a264b0b2a021a0b980a980a1306130a3b790b6a2b5b2a5b0a5b375a05240a1a8b0b2a0b98063705360b6a790b6b986a2b5b2a5b0a5a67563759062a0526052b2a0b1a0652086b9b6a792b6a2b5b2a5b0a5a675b3a2a0526052b2a032a0a250a13065205310b176b2a5b0a5b675a0756075a05260525170a2506520) = box12184_14_gram110_run64 :=
  run_from_eq row12184Orientation.signs 32 33 0xb19691a461a4b1a264b0b2a021a0b980a980a1306130a3b790b6a2b5b2a5b0a5b375a05240a1a8b0b2a0b98063705360b6a790b6b986a2b5b2a5b0a5a67563759062a0526052b2a0b1a0652086b9b6a792b6a2b5b2a5b0a5a675b3a2a0526052b2a032a0a250a13065205310b176b2a5b0a5b675a0756075a05260525170a2506520 box12184_14_gram110_run0_eq (run_from_eq row12184Orientation.signs 32 1 0xb19691a461a4b1a264b0b2a021a0b980a980a1306130a3b790b6a2b5b2a5b0a5b375a05240a1a8b0b2a0b98063705360b6a790b6b986a2b5b2a5b0a5a67563759062 box12184_14_gram110_run32_eq (box12184_14_gram110_run64_eq))

def box12184_14_gram110 : Tree 12 := .close 65 0xb19691a461a4b1a264b0b2a021a0b980a980a1306130a3b790b6a2b5b2a5b0a5b375a05240a1a8b0b2a0b98063705360b6a790b6b986a2b5b2a5b0a5a67563759062a0526052b2a0b1a0652086b9b6a792b6a2b5b2a5b0a5a675b3a2a0526052b2a032a0a250a13065205310b176b2a5b0a5b675a0756075a05260525170a2506520
private theorem box12184_14_gram110_checked : box12184_14_gram110.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram110_run (by decide +kernel)

def box12184_14_gram106 : Tree 12 := .split 9 0xa6b06130b0a5b075a0756075605265706370 0 5 (175476098089294) box12184_14_gram107 box12184_14_gram110
private theorem box12184_14_gram106_checked : box12184_14_gram106.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram106_run box12184_14_gram106_left_eq box12184_14_gram106_right_eq box12184_14_gram107_checked box12184_14_gram110_checked

def box12184_14_gram92 : Tree 12 := .split 5 0x613063706375a0526052 0 7 (141341727686333) box12184_14_gram93 box12184_14_gram106
theorem box12184_14_gram92_checked : box12184_14_gram92.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram91_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram92_run box12184_14_gram92_left_eq box12184_14_gram92_right_eq box12184_14_gram93_checked box12184_14_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
