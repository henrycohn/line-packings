module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.Bounds

/-! # Gram checks for row 12184 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_6_gram38_run : box12184_6_gram24_right.bind (run row12184Orientation.signs 0 0x0) = box12184_6_gram24_right :=
  run_from_zero row12184Orientation.signs 0 box12184_6_gram24_right

private def box12184_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram24_right 0 0 0 7 (160910657686000) false).map Grid.toRows)
private def box12184_6_gram38_left : Option (Grid 12) := box12184_6_gram38_leftRows.map Grid.ofRows
private theorem box12184_6_gram38_left_eq : splitChild? row12184Orientation.signs box12184_6_gram24_right 0 0 0 7 (160910657686000) false = box12184_6_gram38_left := by decide +kernel

private def box12184_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram24_right 0 0 0 7 (160910657686000) true).map Grid.toRows)
private def box12184_6_gram38_right : Option (Grid 12) := box12184_6_gram38_rightRows.map Grid.ofRows
private theorem box12184_6_gram38_right_eq : splitChild? row12184Orientation.signs box12184_6_gram24_right 0 0 0 7 (160910657686000) true = box12184_6_gram38_right := by decide +kernel

private theorem box12184_6_gram39_run : box12184_6_gram38_left.bind (run row12184Orientation.signs 0 0x0) = box12184_6_gram38_left :=
  run_from_zero row12184Orientation.signs 0 box12184_6_gram38_left

private def box12184_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram38_left 0 0 0 5 (183085206186909) false).map Grid.toRows)
private def box12184_6_gram39_left : Option (Grid 12) := box12184_6_gram39_leftRows.map Grid.ofRows
private theorem box12184_6_gram39_left_eq : splitChild? row12184Orientation.signs box12184_6_gram38_left 0 0 0 5 (183085206186909) false = box12184_6_gram39_left := by decide +kernel

private def box12184_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram38_left 0 0 0 5 (183085206186909) true).map Grid.toRows)
private def box12184_6_gram39_right : Option (Grid 12) := box12184_6_gram39_rightRows.map Grid.ofRows
private theorem box12184_6_gram39_right_eq : splitChild? row12184Orientation.signs box12184_6_gram38_left 0 0 0 5 (183085206186909) true = box12184_6_gram39_right := by decide +kernel

private def box12184_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram39_left.bind (run row12184Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12184_6_gram40_run0 : Option (Grid 12) := box12184_6_gram40_run0Rows.map Grid.ofRows
private theorem box12184_6_gram40_run0_eq : (box12184_6_gram39_left.bind (run row12184Orientation.signs 1 0xa052)) = box12184_6_gram40_run0 := by decide +kernel

private theorem box12184_6_gram40_run : box12184_6_gram39_left.bind (run row12184Orientation.signs 1 0xa052) = box12184_6_gram40_run0 :=
  box12184_6_gram40_run0_eq

private def box12184_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram40_run0 0 0 0 7 (138179019285479) false).map Grid.toRows)
private def box12184_6_gram40_left : Option (Grid 12) := box12184_6_gram40_leftRows.map Grid.ofRows
private theorem box12184_6_gram40_left_eq : splitChild? row12184Orientation.signs box12184_6_gram40_run0 0 0 0 7 (138179019285479) false = box12184_6_gram40_left := by decide +kernel

private def box12184_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram40_run0 0 0 0 7 (138179019285479) true).map Grid.toRows)
private def box12184_6_gram40_right : Option (Grid 12) := box12184_6_gram40_rightRows.map Grid.ofRows
private theorem box12184_6_gram40_right_eq : splitChild? row12184Orientation.signs box12184_6_gram40_run0 0 0 0 7 (138179019285479) true = box12184_6_gram40_right := by decide +kernel

private def box12184_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram40_left.bind (run row12184Orientation.signs 5 0x61205120b0a5a0757130))).map Grid.toRows)
private def box12184_6_gram41_run0 : Option (Grid 12) := box12184_6_gram41_run0Rows.map Grid.ofRows
private theorem box12184_6_gram41_run0_eq : (box12184_6_gram40_left.bind (run row12184Orientation.signs 5 0x61205120b0a5a0757130)) = box12184_6_gram41_run0 := by decide +kernel

private theorem box12184_6_gram41_run : box12184_6_gram40_left.bind (run row12184Orientation.signs 5 0x61205120b0a5a0757130) = box12184_6_gram41_run0 :=
  box12184_6_gram41_run0_eq

private def box12184_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram41_run0 0 0 0 5 (171440842036842) false).map Grid.toRows)
private def box12184_6_gram41_left : Option (Grid 12) := box12184_6_gram41_leftRows.map Grid.ofRows
private theorem box12184_6_gram41_left_eq : splitChild? row12184Orientation.signs box12184_6_gram41_run0 0 0 0 5 (171440842036842) false = box12184_6_gram41_left := by decide +kernel

private def box12184_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram41_run0 0 0 0 5 (171440842036842) true).map Grid.toRows)
private def box12184_6_gram41_right : Option (Grid 12) := box12184_6_gram41_rightRows.map Grid.ofRows
private theorem box12184_6_gram41_right_eq : splitChild? row12184Orientation.signs box12184_6_gram41_run0 0 0 0 5 (171440842036842) true = box12184_6_gram41_right := by decide +kernel

private def box12184_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram41_left.bind (run row12184Orientation.signs 32 0x7261725121505120217661b461a4b183a1837251a8b0a6b064b061b0215051b7a675b375a375b175b1838173b0738073605240a187b0a130b3a5a175b075a075537051705310))).map Grid.toRows)
private def box12184_6_gram42_run0 : Option (Grid 12) := box12184_6_gram42_run0Rows.map Grid.ofRows
private theorem box12184_6_gram42_run0_eq : (box12184_6_gram41_left.bind (run row12184Orientation.signs 32 0x7261725121505120217661b461a4b183a1837251a8b0a6b064b061b0215051b7a675b375a375b175b1838173b0738073605240a187b0a130b3a5a175b075a075537051705310)) = box12184_6_gram42_run0 := by decide +kernel

private def box12184_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram42_run0.bind (run row12184Orientation.signs 3 0x726172512150))).map Grid.toRows)
private def box12184_6_gram42_run32 : Option (Grid 12) := box12184_6_gram42_run32Rows.map Grid.ofRows
private theorem box12184_6_gram42_run32_eq : (box12184_6_gram42_run0.bind (run row12184Orientation.signs 3 0x726172512150)) = box12184_6_gram42_run32 := by decide +kernel

private theorem box12184_6_gram42_run : box12184_6_gram41_left.bind (run row12184Orientation.signs 35 0x7261725121505120217661b461a4b183a1837251a8b0a6b064b061b0215051b7a675b375a375b175b1838173b0738073605240a187b0a130b3a5a175b075a075537051705310) = box12184_6_gram42_run32 :=
  run_from_eq row12184Orientation.signs 32 3 0x7261725121505120217661b461a4b183a1837251a8b0a6b064b061b0215051b7a675b375a375b175b1838173b0738073605240a187b0a130b3a5a175b075a075537051705310 box12184_6_gram42_run0_eq (box12184_6_gram42_run32_eq)

def box12184_6_gram42 : Tree 12 := .close 35 0x7261725121505120217661b461a4b183a1837251a8b0a6b064b061b0215051b7a675b375a375b175b1838173b0738073605240a187b0a130b3a5a175b075a075537051705310
private theorem box12184_6_gram42_checked : box12184_6_gram42.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram42_run (by decide +kernel)

private def box12184_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram41_right.bind (run row12184Orientation.signs 32 0xb0646052657165206498849661b460b440b186b084b064b086b9b18380736052653240b14031b375b1838173b07387b032a0b370637040b6b3a56175b075a07560756052537032705170a25072505310))).map Grid.toRows)
private def box12184_6_gram43_run0 : Option (Grid 12) := box12184_6_gram43_run0Rows.map Grid.ofRows
private theorem box12184_6_gram43_run0_eq : (box12184_6_gram41_right.bind (run row12184Orientation.signs 32 0xb0646052657165206498849661b460b440b186b084b064b086b9b18380736052653240b14031b375b1838173b07387b032a0b370637040b6b3a56175b075a07560756052537032705170a25072505310)) = box12184_6_gram43_run0 := by decide +kernel

private def box12184_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram43_run0.bind (run row12184Orientation.signs 8 0xb0646052657165206498849661b460b4))).map Grid.toRows)
private def box12184_6_gram43_run32 : Option (Grid 12) := box12184_6_gram43_run32Rows.map Grid.ofRows
private theorem box12184_6_gram43_run32_eq : (box12184_6_gram43_run0.bind (run row12184Orientation.signs 8 0xb0646052657165206498849661b460b4)) = box12184_6_gram43_run32 := by decide +kernel

private theorem box12184_6_gram43_run : box12184_6_gram41_right.bind (run row12184Orientation.signs 40 0xb0646052657165206498849661b460b440b186b084b064b086b9b18380736052653240b14031b375b1838173b07387b032a0b370637040b6b3a56175b075a07560756052537032705170a25072505310) = box12184_6_gram43_run32 :=
  run_from_eq row12184Orientation.signs 32 8 0xb0646052657165206498849661b460b440b186b084b064b086b9b18380736052653240b14031b375b1838173b07387b032a0b370637040b6b3a56175b075a07560756052537032705170a25072505310 box12184_6_gram43_run0_eq (box12184_6_gram43_run32_eq)

def box12184_6_gram43 : Tree 12 := .close 40 0xb0646052657165206498849661b460b440b186b084b064b086b9b18380736052653240b14031b375b1838173b07387b032a0b370637040b6b3a56175b075a07560756052537032705170a25072505310
private theorem box12184_6_gram43_checked : box12184_6_gram43.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box12184_6_gram43_run (by decide +kernel)

def box12184_6_gram41 : Tree 12 := .split 5 0x61205120b0a5a0757130 0 5 (171440842036842) box12184_6_gram42 box12184_6_gram43
private theorem box12184_6_gram41_checked : box12184_6_gram41.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box12184_6_gram41_run box12184_6_gram41_left_eq box12184_6_gram41_right_eq box12184_6_gram42_checked box12184_6_gram43_checked

private def box12184_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram40_right.bind (run row12184Orientation.signs 15 0xb2a5a05264b06370a25086b9b0a54031b075a07560756052437151707130))).map Grid.toRows)
private def box12184_6_gram44_run0 : Option (Grid 12) := box12184_6_gram44_run0Rows.map Grid.ofRows
private theorem box12184_6_gram44_run0_eq : (box12184_6_gram40_right.bind (run row12184Orientation.signs 15 0xb2a5a05264b06370a25086b9b0a54031b075a07560756052437151707130)) = box12184_6_gram44_run0 := by decide +kernel

private theorem box12184_6_gram44_run : box12184_6_gram40_right.bind (run row12184Orientation.signs 15 0xb2a5a05264b06370a25086b9b0a54031b075a07560756052437151707130) = box12184_6_gram44_run0 :=
  box12184_6_gram44_run0_eq

private def box12184_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram44_run0 0 0 0 5 (171440842036842) false).map Grid.toRows)
private def box12184_6_gram44_left : Option (Grid 12) := box12184_6_gram44_leftRows.map Grid.ofRows
private theorem box12184_6_gram44_left_eq : splitChild? row12184Orientation.signs box12184_6_gram44_run0 0 0 0 5 (171440842036842) false = box12184_6_gram44_left := by decide +kernel

private def box12184_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram44_run0 0 0 0 5 (171440842036842) true).map Grid.toRows)
private def box12184_6_gram44_right : Option (Grid 12) := box12184_6_gram44_rightRows.map Grid.ofRows
private theorem box12184_6_gram44_right_eq : splitChild? row12184Orientation.signs box12184_6_gram44_run0 0 0 0 5 (171440842036842) true = box12184_6_gram44_right := by decide +kernel

private def box12184_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram44_left.bind (run row12184Orientation.signs 32 0x64988496869464b186b084b061b06498b6a740b68496a67561b461a4b183a18381736052653240b187b086b084b064b0b17086b9b6a740b6b986a675b3756375b075b173b07387a260526532403186b082a032a0431053b740b6b0a5b3756375a075b073a653a253b3a26052653232a05370a25072505310))).map Grid.toRows)
private def box12184_6_gram45_run0 : Option (Grid 12) := box12184_6_gram45_run0Rows.map Grid.ofRows
private theorem box12184_6_gram45_run0_eq : (box12184_6_gram44_left.bind (run row12184Orientation.signs 32 0x64988496869464b186b084b061b06498b6a740b68496a67561b461a4b183a18381736052653240b187b086b084b064b0b17086b9b6a740b6b986a675b3756375b075b173b07387a260526532403186b082a032a0431053b740b6b0a5b3756375a075b073a653a253b3a26052653232a05370a25072505310)) = box12184_6_gram45_run0 := by decide +kernel

private def box12184_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram45_run0.bind (run row12184Orientation.signs 28 0x64988496869464b186b084b061b06498b6a740b68496a67561b461a4b183a18381736052653240b187b086b084b064b0b17086b9b6a740b6))).map Grid.toRows)
private def box12184_6_gram45_run32 : Option (Grid 12) := box12184_6_gram45_run32Rows.map Grid.ofRows
private theorem box12184_6_gram45_run32_eq : (box12184_6_gram45_run0.bind (run row12184Orientation.signs 28 0x64988496869464b186b084b061b06498b6a740b68496a67561b461a4b183a18381736052653240b187b086b084b064b0b17086b9b6a740b6)) = box12184_6_gram45_run32 := by decide +kernel

private theorem box12184_6_gram45_run : box12184_6_gram44_left.bind (run row12184Orientation.signs 60 0x64988496869464b186b084b061b06498b6a740b68496a67561b461a4b183a18381736052653240b187b086b084b064b0b17086b9b6a740b6b986a675b3756375b075b173b07387a260526532403186b082a032a0431053b740b6b0a5b3756375a075b073a653a253b3a26052653232a05370a25072505310) = box12184_6_gram45_run32 :=
  run_from_eq row12184Orientation.signs 32 28 0x64988496869464b186b084b061b06498b6a740b68496a67561b461a4b183a18381736052653240b187b086b084b064b0b17086b9b6a740b6b986a675b3756375b075b173b07387a260526532403186b082a032a0431053b740b6b0a5b3756375a075b073a653a253b3a26052653232a05370a25072505310 box12184_6_gram45_run0_eq (box12184_6_gram45_run32_eq)

def box12184_6_gram45 : Tree 12 := .close 60 0x64988496869464b186b084b061b06498b6a740b68496a67561b461a4b183a18381736052653240b187b086b084b064b0b17086b9b6a740b6b986a675b3756375b075b173b07387a260526532403186b082a032a0431053b740b6b0a5b3756375a075b073a653a253b3a26052653232a05370a25072505310
private theorem box12184_6_gram45_checked : box12184_6_gram45.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram45_run (by decide +kernel)

private def box12184_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram44_right.bind (run row12184Orientation.signs 32 0x304143a040b640314310649840b68496403186b084b064b0431086b9b6a740b6b986b0a5a675a05260526532403186b032a063705360a250431086b953b7b6a740b6b986b0a5b675a6756375b3a2a052605265324031a6b086b064b032a063705360a250431040b6b0a56375b075a0756075a0526052653232a0a2505310))).map Grid.toRows)
private def box12184_6_gram46_run0 : Option (Grid 12) := box12184_6_gram46_run0Rows.map Grid.ofRows
private theorem box12184_6_gram46_run0_eq : (box12184_6_gram44_right.bind (run row12184Orientation.signs 32 0x304143a040b640314310649840b68496403186b084b064b0431086b9b6a740b6b986b0a5a675a05260526532403186b032a063705360a250431086b953b7b6a740b6b986b0a5b675a6756375b3a2a052605265324031a6b086b064b032a063705360a250431040b6b0a56375b075a0756075a0526052653232a0a2505310)) = box12184_6_gram46_run0 := by decide +kernel

private def box12184_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram46_run0.bind (run row12184Orientation.signs 31 0x304143a040b640314310649840b68496403186b084b064b0431086b9b6a740b6b986b0a5a675a05260526532403186b032a063705360a250431086b953b7))).map Grid.toRows)
private def box12184_6_gram46_run32 : Option (Grid 12) := box12184_6_gram46_run32Rows.map Grid.ofRows
private theorem box12184_6_gram46_run32_eq : (box12184_6_gram46_run0.bind (run row12184Orientation.signs 31 0x304143a040b640314310649840b68496403186b084b064b0431086b9b6a740b6b986b0a5a675a05260526532403186b032a063705360a250431086b953b7)) = box12184_6_gram46_run32 := by decide +kernel

private theorem box12184_6_gram46_run : box12184_6_gram44_right.bind (run row12184Orientation.signs 63 0x304143a040b640314310649840b68496403186b084b064b0431086b9b6a740b6b986b0a5a675a05260526532403186b032a063705360a250431086b953b7b6a740b6b986b0a5b675a6756375b3a2a052605265324031a6b086b064b032a063705360a250431040b6b0a56375b075a0756075a0526052653232a0a2505310) = box12184_6_gram46_run32 :=
  run_from_eq row12184Orientation.signs 32 31 0x304143a040b640314310649840b68496403186b084b064b0431086b9b6a740b6b986b0a5a675a05260526532403186b032a063705360a250431086b953b7b6a740b6b986b0a5b675a6756375b3a2a052605265324031a6b086b064b032a063705360a250431040b6b0a56375b075a0756075a0526052653232a0a2505310 box12184_6_gram46_run0_eq (box12184_6_gram46_run32_eq)

def box12184_6_gram46 : Tree 12 := .close 63 0x304143a040b640314310649840b68496403186b084b064b0431086b9b6a740b6b986b0a5a675a05260526532403186b032a063705360a250431086b953b7b6a740b6b986b0a5b675a6756375b3a2a052605265324031a6b086b064b032a063705360a250431040b6b0a56375b075a0756075a0526052653232a0a2505310
private theorem box12184_6_gram46_checked : box12184_6_gram46.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box12184_6_gram46_run (by decide +kernel)

def box12184_6_gram44 : Tree 12 := .split 15 0xb2a5a05264b06370a25086b9b0a54031b075a07560756052437151707130 0 5 (171440842036842) box12184_6_gram45 box12184_6_gram46
private theorem box12184_6_gram44_checked : box12184_6_gram44.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram44_run box12184_6_gram44_left_eq box12184_6_gram44_right_eq box12184_6_gram45_checked box12184_6_gram46_checked

def box12184_6_gram40 : Tree 12 := .split 1 0xa052 0 7 (138179019285479) box12184_6_gram41 box12184_6_gram44
private theorem box12184_6_gram40_checked : box12184_6_gram40.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box12184_6_gram40_run box12184_6_gram40_left_eq box12184_6_gram40_right_eq box12184_6_gram41_checked box12184_6_gram44_checked

private def box12184_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram39_right.bind (run row12184Orientation.signs 9 0x6130a0526370a250a0756075a05260525120))).map Grid.toRows)
private def box12184_6_gram47_run0 : Option (Grid 12) := box12184_6_gram47_run0Rows.map Grid.ofRows
private theorem box12184_6_gram47_run0_eq : (box12184_6_gram39_right.bind (run row12184Orientation.signs 9 0x6130a0526370a250a0756075a05260525120)) = box12184_6_gram47_run0 := by decide +kernel

private theorem box12184_6_gram47_run : box12184_6_gram39_right.bind (run row12184Orientation.signs 9 0x6130a0526370a250a0756075a05260525120) = box12184_6_gram47_run0 :=
  box12184_6_gram47_run0_eq

private def box12184_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram47_run0 0 0 0 7 (138179019285479) false).map Grid.toRows)
private def box12184_6_gram47_left : Option (Grid 12) := box12184_6_gram47_leftRows.map Grid.ofRows
private theorem box12184_6_gram47_left_eq : splitChild? row12184Orientation.signs box12184_6_gram47_run0 0 0 0 7 (138179019285479) false = box12184_6_gram47_left := by decide +kernel

private def box12184_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram47_run0 0 0 0 7 (138179019285479) true).map Grid.toRows)
private def box12184_6_gram47_right : Option (Grid 12) := box12184_6_gram47_rightRows.map Grid.ofRows
private theorem box12184_6_gram47_right_eq : splitChild? row12184Orientation.signs box12184_6_gram47_run0 0 0 0 7 (138179019285479) true = box12184_6_gram47_right := by decide +kernel

private def box12184_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram47_left.bind (run row12184Orientation.signs 5 0x64b04031b0a543717130))).map Grid.toRows)
private def box12184_6_gram48_run0 : Option (Grid 12) := box12184_6_gram48_run0Rows.map Grid.ofRows
private theorem box12184_6_gram48_run0_eq : (box12184_6_gram47_left.bind (run row12184Orientation.signs 5 0x64b04031b0a543717130)) = box12184_6_gram48_run0 := by decide +kernel

private theorem box12184_6_gram48_run : box12184_6_gram47_left.bind (run row12184Orientation.signs 5 0x64b04031b0a543717130) = box12184_6_gram48_run0 :=
  box12184_6_gram48_run0_eq

private def box12184_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram48_run0 0 0 0 5 (194729570336976) false).map Grid.toRows)
private def box12184_6_gram48_left : Option (Grid 12) := box12184_6_gram48_leftRows.map Grid.ofRows
private theorem box12184_6_gram48_left_eq : splitChild? row12184Orientation.signs box12184_6_gram48_run0 0 0 0 5 (194729570336976) false = box12184_6_gram48_left := by decide +kernel

private def box12184_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram48_run0 0 0 0 5 (194729570336976) true).map Grid.toRows)
private def box12184_6_gram48_right : Option (Grid 12) := box12184_6_gram48_rightRows.map Grid.ofRows
private theorem box12184_6_gram48_right_eq : splitChild? row12184Orientation.signs box12184_6_gram48_run0 0 0 0 5 (194729570336976) true = box12184_6_gram48_right := by decide +kernel

private def box12184_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram48_left.bind (run row12184Orientation.signs 32 0xa1646498a1b78496b17586b084b064b061705170512086b9b6a7a6756052217065206071726161b461a440b1a6b064b0b183a1838173403187b04310a3b740b6a675b375b0756052653232a063706170b3a5b0a5a075605253702170a250725065205310))).map Grid.toRows)
private def box12184_6_gram49_run0 : Option (Grid 12) := box12184_6_gram49_run0Rows.map Grid.ofRows
private theorem box12184_6_gram49_run0_eq : (box12184_6_gram48_left.bind (run row12184Orientation.signs 32 0xa1646498a1b78496b17586b084b064b061705170512086b9b6a7a6756052217065206071726161b461a440b1a6b064b0b183a1838173403187b04310a3b740b6a675b375b0756052653232a063706170b3a5b0a5a075605253702170a250725065205310)) = box12184_6_gram49_run0 := by decide +kernel

private def box12184_6_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram49_run0.bind (run row12184Orientation.signs 18 0xa1646498a1b78496b17586b084b064b061705170512086b9b6a7a6756052217065206071))).map Grid.toRows)
private def box12184_6_gram49_run32 : Option (Grid 12) := box12184_6_gram49_run32Rows.map Grid.ofRows
private theorem box12184_6_gram49_run32_eq : (box12184_6_gram49_run0.bind (run row12184Orientation.signs 18 0xa1646498a1b78496b17586b084b064b061705170512086b9b6a7a6756052217065206071)) = box12184_6_gram49_run32 := by decide +kernel

private theorem box12184_6_gram49_run : box12184_6_gram48_left.bind (run row12184Orientation.signs 50 0xa1646498a1b78496b17586b084b064b061705170512086b9b6a7a6756052217065206071726161b461a440b1a6b064b0b183a1838173403187b04310a3b740b6a675b375b0756052653232a063706170b3a5b0a5a075605253702170a250725065205310) = box12184_6_gram49_run32 :=
  run_from_eq row12184Orientation.signs 32 18 0xa1646498a1b78496b17586b084b064b061705170512086b9b6a7a6756052217065206071726161b461a440b1a6b064b0b183a1838173403187b04310a3b740b6a675b375b0756052653232a063706170b3a5b0a5a075605253702170a250725065205310 box12184_6_gram49_run0_eq (box12184_6_gram49_run32_eq)

def box12184_6_gram49 : Tree 12 := .close 50 0xa1646498a1b78496b17586b084b064b061705170512086b9b6a7a6756052217065206071726161b461a440b1a6b064b0b183a1838173403187b04310a3b740b6a675b375b0756052653232a063706170b3a5b0a5a075605253702170a250725065205310
private theorem box12184_6_gram49_checked : box12184_6_gram49.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram48_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram49_run (by decide +kernel)

private def box12184_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram48_right.bind (run row12184Orientation.signs 32 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142403186b084b064b042a051a0b9806170a14065204310b6a742b640b68496b986b0a5a67590a49062a05260526071403186b064b065204310421086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4a05260526071403186b064b0b2a061706520431086b9b6a740b6a2b5b2a5b0a5a67561b461a4b1a2a0526052403164b0b2a02170a1306520431072bab6a740b6b176a2b5b2a5b0a5a675a05260524031a6b0b2a06170a2506520431040b6b0a5b175b075a0756075a052605265705170a250))).map Grid.toRows)
private def box12184_6_gram50_run0 : Option (Grid 12) := box12184_6_gram50_run0Rows.map Grid.ofRows
private theorem box12184_6_gram50_run0_eq : (box12184_6_gram48_right.bind (run row12184Orientation.signs 32 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142403186b084b064b042a051a0b9806170a14065204310b6a742b640b68496b986b0a5a67590a49062a05260526071403186b064b065204310421086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4a05260526071403186b064b0b2a061706520431086b9b6a740b6a2b5b2a5b0a5a67561b461a4b1a2a0526052403164b0b2a02170a1306520431072bab6a740b6b176a2b5b2a5b0a5a675a05260524031a6b0b2a06170a2506520431040b6b0a5b175b075a0756075a052605265705170a250)) = box12184_6_gram50_run0 := by decide +kernel

private def box12184_6_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram50_run0.bind (run row12184Orientation.signs 32 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142403186b084b064b042a051a0b9806170a14065204310b6a742b640b68496b986b0a5a67590a49062a05260526071403186b064b065204310421086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4a05260526071403186b064b0b2a061706520431086b9b6a740b6a2b5b2a5b0a5a67561b461a4b1a2a0526052403164b0b2a0))).map Grid.toRows)
private def box12184_6_gram50_run32 : Option (Grid 12) := box12184_6_gram50_run32Rows.map Grid.ofRows
private theorem box12184_6_gram50_run32_eq : (box12184_6_gram50_run0.bind (run row12184Orientation.signs 32 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142403186b084b064b042a051a0b9806170a14065204310b6a742b640b68496b986b0a5a67590a49062a05260526071403186b064b065204310421086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4a05260526071403186b064b0b2a061706520431086b9b6a740b6a2b5b2a5b0a5a67561b461a4b1a2a0526052403164b0b2a0)) = box12184_6_gram50_run32 := by decide +kernel

private def box12184_6_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram50_run32.bind (run row12184Orientation.signs 32 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142403186b084b064b042a051a0b9806170a14065204310b6a742b640b68496b986b0a5a67590a49062a05260526071403186b064b065204310421086b9b6a792b6))).map Grid.toRows)
private def box12184_6_gram50_run64 : Option (Grid 12) := box12184_6_gram50_run64Rows.map Grid.ofRows
private theorem box12184_6_gram50_run64_eq : (box12184_6_gram50_run32.bind (run row12184Orientation.signs 32 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142403186b084b064b042a051a0b9806170a14065204310b6a742b640b68496b986b0a5a67590a49062a05260526071403186b064b065204310421086b9b6a792b6)) = box12184_6_gram50_run64 := by decide +kernel

private def box12184_6_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram50_run64.bind (run row12184Orientation.signs 17 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142))).map Grid.toRows)
private def box12184_6_gram50_run96 : Option (Grid 12) := box12184_6_gram50_run96Rows.map Grid.ofRows
private theorem box12184_6_gram50_run96_eq : (box12184_6_gram50_run64.bind (run row12184Orientation.signs 17 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142)) = box12184_6_gram50_run96 := by decide +kernel

private theorem box12184_6_gram50_run : box12184_6_gram48_right.bind (run row12184Orientation.signs 113 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142403186b084b064b042a051a0b9806170a14065204310b6a742b640b68496b986b0a5a67590a49062a05260526071403186b064b065204310421086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4a05260526071403186b064b0b2a061706520431086b9b6a740b6a2b5b2a5b0a5a67561b461a4b1a2a0526052403164b0b2a02170a1306520431072bab6a740b6b176a2b5b2a5b0a5a675a05260524031a6b0b2a06170a2506520431040b6b0a5b175b075a0756075a052605265705170a250) = box12184_6_gram50_run96 :=
  run_from_eq row12184Orientation.signs 32 81 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142403186b084b064b042a051a0b9806170a14065204310b6a742b640b68496b986b0a5a67590a49062a05260526071403186b064b065204310421086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4a05260526071403186b064b0b2a061706520431086b9b6a740b6a2b5b2a5b0a5a67561b461a4b1a2a0526052403164b0b2a02170a1306520431072bab6a740b6b176a2b5b2a5b0a5a675a05260524031a6b0b2a06170a2506520431040b6b0a5b175b075a0756075a052605265705170a250 box12184_6_gram50_run0_eq (run_from_eq row12184Orientation.signs 32 49 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142403186b084b064b042a051a0b9806170a14065204310b6a742b640b68496b986b0a5a67590a49062a05260526071403186b064b065204310421086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4a05260526071403186b064b0b2a061706520431086b9b6a740b6a2b5b2a5b0a5a67561b461a4b1a2a0526052403164b0b2a0 box12184_6_gram50_run32_eq (run_from_eq row12184Orientation.signs 32 17 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142403186b084b064b042a051a0b9806170a14065204310b6a742b640b68496b986b0a5a67590a49062a05260526071403186b064b065204310421086b9b6a792b6 box12184_6_gram50_run64_eq (box12184_6_gram50_run96_eq)))

def box12184_6_gram50 : Tree 12 := .close 113 0xb19691a461a4b16464b0b980a98061706498a1b790b68496b1758694b1646052b142403186b084b064b042a051a0b9806170a14065204310b6a742b640b68496b986b0a5a67590a49062a05260526071403186b064b065204310421086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4a05260526071403186b064b0b2a061706520431086b9b6a740b6a2b5b2a5b0a5a67561b461a4b1a2a0526052403164b0b2a02170a1306520431072bab6a740b6b176a2b5b2a5b0a5a675a05260524031a6b0b2a06170a2506520431040b6b0a5b175b075a0756075a052605265705170a250
private theorem box12184_6_gram50_checked : box12184_6_gram50.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram48_right = true :=
  Tree.checkToFrom_close_eq box12184_6_gram50_run (by decide +kernel)

def box12184_6_gram48 : Tree 12 := .split 5 0x64b04031b0a543717130 0 5 (194729570336976) box12184_6_gram49 box12184_6_gram50
private theorem box12184_6_gram48_checked : box12184_6_gram48.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram47_left = true :=
  Tree.checkToFrom_split_eq box12184_6_gram48_run box12184_6_gram48_left_eq box12184_6_gram48_right_eq box12184_6_gram49_checked box12184_6_gram50_checked

private def box12184_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram47_right.bind (run row12184Orientation.signs 32 0x10a7a041a140a13040b6b0a5a07550a2a052605240a164b0a1306520b6a7a2b5b2a5b0a5a675a07550a2a05260524031b2a06520431040b6a2b5b2a5b0a5b075a07550a2a05260524031a6b0b2a0a2506520b075a0756075a052605243716570a2507130))).map Grid.toRows)
private def box12184_6_gram51_run0 : Option (Grid 12) := box12184_6_gram51_run0Rows.map Grid.ofRows
private theorem box12184_6_gram51_run0_eq : (box12184_6_gram47_right.bind (run row12184Orientation.signs 32 0x10a7a041a140a13040b6b0a5a07550a2a052605240a164b0a1306520b6a7a2b5b2a5b0a5a675a07550a2a05260524031b2a06520431040b6a2b5b2a5b0a5b075a07550a2a05260524031a6b0b2a0a2506520b075a0756075a052605243716570a2507130)) = box12184_6_gram51_run0 := by decide +kernel

private def box12184_6_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram51_run0.bind (run row12184Orientation.signs 18 0x10a7a041a140a13040b6b0a5a07550a2a052605240a164b0a1306520b6a7a2b5b2a5b0a5))).map Grid.toRows)
private def box12184_6_gram51_run32 : Option (Grid 12) := box12184_6_gram51_run32Rows.map Grid.ofRows
private theorem box12184_6_gram51_run32_eq : (box12184_6_gram51_run0.bind (run row12184Orientation.signs 18 0x10a7a041a140a13040b6b0a5a07550a2a052605240a164b0a1306520b6a7a2b5b2a5b0a5)) = box12184_6_gram51_run32 := by decide +kernel

private theorem box12184_6_gram51_run : box12184_6_gram47_right.bind (run row12184Orientation.signs 50 0x10a7a041a140a13040b6b0a5a07550a2a052605240a164b0a1306520b6a7a2b5b2a5b0a5a675a07550a2a05260524031b2a06520431040b6a2b5b2a5b0a5b075a07550a2a05260524031a6b0b2a0a2506520b075a0756075a052605243716570a2507130) = box12184_6_gram51_run32 :=
  run_from_eq row12184Orientation.signs 32 18 0x10a7a041a140a13040b6b0a5a07550a2a052605240a164b0a1306520b6a7a2b5b2a5b0a5a675a07550a2a05260524031b2a06520431040b6a2b5b2a5b0a5b075a07550a2a05260524031a6b0b2a0a2506520b075a0756075a052605243716570a2507130 box12184_6_gram51_run0_eq (box12184_6_gram51_run32_eq)

def box12184_6_gram51 : Tree 12 := .close 50 0x10a7a041a140a13040b6b0a5a07550a2a052605240a164b0a1306520b6a7a2b5b2a5b0a5a675a07550a2a05260524031b2a06520431040b6a2b5b2a5b0a5b075a07550a2a05260524031a6b0b2a0a2506520b075a0756075a052605243716570a2507130
private theorem box12184_6_gram51_checked : box12184_6_gram51.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box12184_6_gram51_run (by decide +kernel)

def box12184_6_gram47 : Tree 12 := .split 9 0x6130a0526370a250a0756075a05260525120 0 7 (138179019285479) box12184_6_gram48 box12184_6_gram51
private theorem box12184_6_gram47_checked : box12184_6_gram47.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram47_run box12184_6_gram47_left_eq box12184_6_gram47_right_eq box12184_6_gram48_checked box12184_6_gram51_checked

def box12184_6_gram39 : Tree 12 := .split 0 0x0 0 5 (183085206186909) box12184_6_gram40 box12184_6_gram47
private theorem box12184_6_gram39_checked : box12184_6_gram39.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box12184_6_gram39_run box12184_6_gram39_left_eq box12184_6_gram39_right_eq box12184_6_gram40_checked box12184_6_gram47_checked

private def box12184_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram38_right.bind (run row12184Orientation.signs 32 0x53b76375a075a253b3a250a2a052605232a053606520b2a56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a053606520a6b56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2a05232a0536065206375a253a052605232a0536065205310a2b56375a075b2655062a052605263706520607560525170))).map Grid.toRows)
private def box12184_6_gram52_run0 : Option (Grid 12) := box12184_6_gram52_run0Rows.map Grid.ofRows
private theorem box12184_6_gram52_run0_eq : (box12184_6_gram38_right.bind (run row12184Orientation.signs 32 0x53b76375a075a253b3a250a2a052605232a053606520b2a56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a053606520a6b56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2a05232a0536065206375a253a052605232a0536065205310a2b56375a075b2655062a052605263706520607560525170)) = box12184_6_gram52_run0 := by decide +kernel

private def box12184_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram52_run0.bind (run row12184Orientation.signs 32 0x53b76375a075a253b3a250a2a052605232a053606520b2a56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a053606520a6b56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2))).map Grid.toRows)
private def box12184_6_gram52_run32 : Option (Grid 12) := box12184_6_gram52_run32Rows.map Grid.ofRows
private theorem box12184_6_gram52_run32_eq : (box12184_6_gram52_run0.bind (run row12184Orientation.signs 32 0x53b76375a075a253b3a250a2a052605232a053606520b2a56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a053606520a6b56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2)) = box12184_6_gram52_run32 := by decide +kernel

private def box12184_6_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram52_run32.bind (run row12184Orientation.signs 32 0x53b76375a075a253b3a250a2a052605232a053606520b2a56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a05360))).map Grid.toRows)
private def box12184_6_gram52_run64 : Option (Grid 12) := box12184_6_gram52_run64Rows.map Grid.ofRows
private theorem box12184_6_gram52_run64_eq : (box12184_6_gram52_run32.bind (run row12184Orientation.signs 32 0x53b76375a075a253b3a250a2a052605232a053606520b2a56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a05360)) = box12184_6_gram52_run64 := by decide +kernel

private def box12184_6_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram52_run64.bind (run row12184Orientation.signs 6 0x53b76375a075a253b3a250a2))).map Grid.toRows)
private def box12184_6_gram52_run96 : Option (Grid 12) := box12184_6_gram52_run96Rows.map Grid.ofRows
private theorem box12184_6_gram52_run96_eq : (box12184_6_gram52_run64.bind (run row12184Orientation.signs 6 0x53b76375a075a253b3a250a2)) = box12184_6_gram52_run96 := by decide +kernel

private theorem box12184_6_gram52_run : box12184_6_gram38_right.bind (run row12184Orientation.signs 102 0x53b76375a075a253b3a250a2a052605232a053606520b2a56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a053606520a6b56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2a05232a0536065206375a253a052605232a0536065205310a2b56375a075b2655062a052605263706520607560525170) = box12184_6_gram52_run96 :=
  run_from_eq row12184Orientation.signs 32 70 0x53b76375a075a253b3a250a2a052605232a053606520b2a56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a053606520a6b56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2a05232a0536065206375a253a052605232a0536065205310a2b56375a075b2655062a052605263706520607560525170 box12184_6_gram52_run0_eq (run_from_eq row12184Orientation.signs 32 38 0x53b76375a075a253b3a250a2a052605232a053606520b2a56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a053606520a6b56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2 box12184_6_gram52_run32_eq (run_from_eq row12184Orientation.signs 32 6 0x53b76375a075a253b3a250a2a052605232a053606520b2a56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a05360 box12184_6_gram52_run64_eq (box12184_6_gram52_run96_eq)))

private def box12184_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram52_run96 0 0 0 7 (182899119620254) false).map Grid.toRows)
private def box12184_6_gram52_left : Option (Grid 12) := box12184_6_gram52_leftRows.map Grid.ofRows
private theorem box12184_6_gram52_left_eq : splitChild? row12184Orientation.signs box12184_6_gram52_run96 0 0 0 7 (182899119620254) false = box12184_6_gram52_left := by decide +kernel

private def box12184_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram52_run96 0 0 0 7 (182899119620254) true).map Grid.toRows)
private def box12184_6_gram52_right : Option (Grid 12) := box12184_6_gram52_rightRows.map Grid.ofRows
private theorem box12184_6_gram52_right_eq : splitChild? row12184Orientation.signs box12184_6_gram52_run96 0 0 0 7 (182899119620254) true = box12184_6_gram52_right := by decide +kernel

private def box12184_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram52_left.bind (run row12184Orientation.signs 32 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a052605265329041403164b043a0b2a032a063705360a1304310a3b7b6a792b640b6b986b076a675b3756375b075a07591a4a25350a2a0526052653240a186b064b0b2a032a063705360a13086b9a3b7b6a7b986b076a675b3756375b075a07580a3a25350a2a0526052653240a186b032a063705360a13086b9a3b7b6a7b076a675b3756375b075a075a25350a2a0526052653232a0637053606375a075a25350a2a0526052653232a0637053606375a075a253b3a250a2a0526052653232a063705360))).map Grid.toRows)
private def box12184_6_gram53_run0 : Option (Grid 12) := box12184_6_gram53_run0Rows.map Grid.ofRows
private theorem box12184_6_gram53_run0_eq : (box12184_6_gram52_left.bind (run row12184Orientation.signs 32 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a052605265329041403164b043a0b2a032a063705360a1304310a3b7b6a792b640b6b986b076a675b3756375b075a07591a4a25350a2a0526052653240a186b064b0b2a032a063705360a13086b9a3b7b6a7b986b076a675b3756375b075a07580a3a25350a2a0526052653240a186b032a063705360a13086b9a3b7b6a7b076a675b3756375b075a075a25350a2a0526052653232a0637053606375a075a25350a2a0526052653232a0637053606375a075a253b3a250a2a0526052653232a063705360)) = box12184_6_gram53_run0 := by decide +kernel

private def box12184_6_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram53_run0.bind (run row12184Orientation.signs 32 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a052605265329041403164b043a0b2a032a063705360a1304310a3b7b6a792b640b6b986b076a675b3756375b075a07591a4a25350a2a0526052653240a186b064b0b2a032a063705360a13086b9a3b7b6a7b986b076a675b3756375b075a07580a3a25350a2a0526052653240a186b032a063705360a13086b9a3b7b6a7b076a675b375))).map Grid.toRows)
private def box12184_6_gram53_run32 : Option (Grid 12) := box12184_6_gram53_run32Rows.map Grid.ofRows
private theorem box12184_6_gram53_run32_eq : (box12184_6_gram53_run0.bind (run row12184Orientation.signs 32 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a052605265329041403164b043a0b2a032a063705360a1304310a3b7b6a792b640b6b986b076a675b3756375b075a07591a4a25350a2a0526052653240a186b064b0b2a032a063705360a13086b9a3b7b6a7b986b076a675b3756375b075a07580a3a25350a2a0526052653240a186b032a063705360a13086b9a3b7b6a7b076a675b375)) = box12184_6_gram53_run32 := by decide +kernel

private def box12184_6_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram53_run32.bind (run row12184Orientation.signs 32 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a052605265329041403164b043a0b2a032a063705360a1304310a3b7b6a792b640b6b986b076a675b3756375b075a07591a4a25350a2a0526052653240a186b064b0b2a0))).map Grid.toRows)
private def box12184_6_gram53_run64 : Option (Grid 12) := box12184_6_gram53_run64Rows.map Grid.ofRows
private theorem box12184_6_gram53_run64_eq : (box12184_6_gram53_run32.bind (run row12184Orientation.signs 32 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a052605265329041403164b043a0b2a032a063705360a1304310a3b7b6a792b640b6b986b076a675b3756375b075a07591a4a25350a2a0526052653240a186b064b0b2a0)) = box12184_6_gram53_run64 := by decide +kernel

private def box12184_6_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram53_run64.bind (run row12184Orientation.signs 32 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a0526052))).map Grid.toRows)
private def box12184_6_gram53_run96 : Option (Grid 12) := box12184_6_gram53_run96Rows.map Grid.ofRows
private theorem box12184_6_gram53_run96_eq : (box12184_6_gram53_run64.bind (run row12184Orientation.signs 32 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a0526052)) = box12184_6_gram53_run96 := by decide +kernel

private def box12184_6_gram53_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram53_run96.bind (run row12184Orientation.signs 32 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a075))).map Grid.toRows)
private def box12184_6_gram53_run128 : Option (Grid 12) := box12184_6_gram53_run128Rows.map Grid.ofRows
private theorem box12184_6_gram53_run128_eq : (box12184_6_gram53_run96.bind (run row12184Orientation.signs 32 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a075)) = box12184_6_gram53_run128 := by decide +kernel

private def box12184_6_gram53_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram53_run128.bind (run row12184Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12184_6_gram53_run160 : Option (Grid 12) := box12184_6_gram53_run160Rows.map Grid.ofRows
private theorem box12184_6_gram53_run160_eq : (box12184_6_gram53_run128.bind (run row12184Orientation.signs 1 0x3041)) = box12184_6_gram53_run160 := by decide +kernel

private theorem box12184_6_gram53_run : box12184_6_gram52_left.bind (run row12184Orientation.signs 161 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a052605265329041403164b043a0b2a032a063705360a1304310a3b7b6a792b640b6b986b076a675b3756375b075a07591a4a25350a2a0526052653240a186b064b0b2a032a063705360a13086b9a3b7b6a7b986b076a675b3756375b075a07580a3a25350a2a0526052653240a186b032a063705360a13086b9a3b7b6a7b076a675b3756375b075a075a25350a2a0526052653232a0637053606375a075a25350a2a0526052653232a0637053606375a075a253b3a250a2a0526052653232a063705360) = box12184_6_gram53_run160 :=
  run_from_eq row12184Orientation.signs 32 129 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a052605265329041403164b043a0b2a032a063705360a1304310a3b7b6a792b640b6b986b076a675b3756375b075a07591a4a25350a2a0526052653240a186b064b0b2a032a063705360a13086b9a3b7b6a7b986b076a675b3756375b075a07580a3a25350a2a0526052653240a186b032a063705360a13086b9a3b7b6a7b076a675b3756375b075a075a25350a2a0526052653232a0637053606375a075a25350a2a0526052653232a0637053606375a075a253b3a250a2a0526052653232a063705360 box12184_6_gram53_run0_eq (run_from_eq row12184Orientation.signs 32 97 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a052605265329041403164b043a0b2a032a063705360a1304310a3b7b6a792b640b6b986b076a675b3756375b075a07591a4a25350a2a0526052653240a186b064b0b2a032a063705360a13086b9a3b7b6a7b986b076a675b3756375b075a07580a3a25350a2a0526052653240a186b032a063705360a13086b9a3b7b6a7b076a675b375 box12184_6_gram53_run32_eq (run_from_eq row12184Orientation.signs 32 65 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a052605265329041403164b043a0b2a032a063705360a1304310a3b7b6a792b640b6b986b076a675b3756375b075a07591a4a25350a2a0526052653240a186b064b0b2a0 box12184_6_gram53_run64_eq (run_from_eq row12184Orientation.signs 32 33 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a0526052 box12184_6_gram53_run96_eq (run_from_eq row12184Orientation.signs 32 1 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a075 box12184_6_gram53_run128_eq (box12184_6_gram53_run160_eq)))))

def box12184_6_gram53 : Tree 12 := .close 161 0x304143a0409890b6b076a07590a480a350a2a05260526532403184a043a032a0b980a980637053604310a3b7b6a790b640b6b076a2b5b2a5a675b3756375b075a07580a3a25350a29062a052605265329041403164b043a0b2a032a0b98053604310a3b7b6a792b640b6b076a675b375b075a07591a480a3a25350a29062a052605265329041403164b043a0b2a032a063705360a1304310a3b7b6a792b640b6b986b076a675b3756375b075a07591a4a25350a2a0526052653240a186b064b0b2a032a063705360a13086b9a3b7b6a7b986b076a675b3756375b075a07580a3a25350a2a0526052653240a186b032a063705360a13086b9a3b7b6a7b076a675b3756375b075a075a25350a2a0526052653232a0637053606375a075a25350a2a0526052653232a0637053606375a075a253b3a250a2a0526052653232a063705360
private theorem box12184_6_gram53_checked : box12184_6_gram53.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram52_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram53_run (by decide +kernel)

private def box12184_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram52_right.bind (run row12184Orientation.signs 1 0xa170))).map Grid.toRows)
private def box12184_6_gram54_run0 : Option (Grid 12) := box12184_6_gram54_run0Rows.map Grid.ofRows
private theorem box12184_6_gram54_run0_eq : (box12184_6_gram52_right.bind (run row12184Orientation.signs 1 0xa170)) = box12184_6_gram54_run0 := by decide +kernel

private theorem box12184_6_gram54_run : box12184_6_gram52_right.bind (run row12184Orientation.signs 1 0xa170) = box12184_6_gram54_run0 :=
  box12184_6_gram54_run0_eq

def box12184_6_gram54 : Tree 12 := .close 1 0xa170
private theorem box12184_6_gram54_checked : box12184_6_gram54.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram52_right = true :=
  Tree.checkToFrom_close_eq box12184_6_gram54_run (by decide +kernel)

def box12184_6_gram52 : Tree 12 := .split 102 0x53b76375a075a253b3a250a2a052605232a053606520b2a56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a053606520a6b56375a075a25350a2a052605232a0536065206375a075a25350a2a052605232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2a05232a0536065206375a075a25350a2a05232a0536065206375a253a052605232a0536065205310a2b56375a075b2655062a052605263706520607560525170 0 7 (182899119620254) box12184_6_gram53 box12184_6_gram54
private theorem box12184_6_gram52_checked : box12184_6_gram52.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram52_run box12184_6_gram52_left_eq box12184_6_gram52_right_eq box12184_6_gram53_checked box12184_6_gram54_checked

def box12184_6_gram38 : Tree 12 := .split 0 0x0 0 7 (160910657686000) box12184_6_gram39 box12184_6_gram52
theorem box12184_6_gram38_checked : box12184_6_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram38_run box12184_6_gram38_left_eq box12184_6_gram38_right_eq box12184_6_gram39_checked box12184_6_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
