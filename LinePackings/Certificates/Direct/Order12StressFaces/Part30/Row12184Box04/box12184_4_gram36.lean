module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box04.Bounds

/-! # Gram checks for row 12184 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram22_right.bind (run row12184Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12184_4_gram36_run0 : Option (Grid 12) := box12184_4_gram36_run0Rows.map Grid.ofRows
private theorem box12184_4_gram36_run0_eq : (box12184_4_gram22_right.bind (run row12184Orientation.signs 1 0x5120)) = box12184_4_gram36_run0 := by decide +kernel

private theorem box12184_4_gram36_run : box12184_4_gram22_right.bind (run row12184Orientation.signs 1 0x5120) = box12184_4_gram36_run0 :=
  box12184_4_gram36_run0_eq

private def box12184_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram36_run0 0 0 0 7 (159850790940001) false).map Grid.toRows)
private def box12184_4_gram36_left : Option (Grid 12) := box12184_4_gram36_leftRows.map Grid.ofRows
private theorem box12184_4_gram36_left_eq : splitChild? row12184Orientation.signs box12184_4_gram36_run0 0 0 0 7 (159850790940001) false = box12184_4_gram36_left := by decide +kernel

private def box12184_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram36_run0 0 0 0 7 (159850790940001) true).map Grid.toRows)
private def box12184_4_gram36_right : Option (Grid 12) := box12184_4_gram36_rightRows.map Grid.ofRows
private theorem box12184_4_gram36_right_eq : splitChild? row12184Orientation.signs box12184_4_gram36_run0 0 0 0 7 (159850790940001) true = box12184_4_gram36_right := by decide +kernel

private def box12184_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram36_left.bind (run row12184Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12184_4_gram37_run0 : Option (Grid 12) := box12184_4_gram37_run0Rows.map Grid.ofRows
private theorem box12184_4_gram37_run0_eq : (box12184_4_gram36_left.bind (run row12184Orientation.signs 1 0x4031)) = box12184_4_gram37_run0 := by decide +kernel

private theorem box12184_4_gram37_run : box12184_4_gram36_left.bind (run row12184Orientation.signs 1 0x4031) = box12184_4_gram37_run0 :=
  box12184_4_gram37_run0_eq

private def box12184_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram37_run0 0 0 0 5 (182168797330018) false).map Grid.toRows)
private def box12184_4_gram37_left : Option (Grid 12) := box12184_4_gram37_leftRows.map Grid.ofRows
private theorem box12184_4_gram37_left_eq : splitChild? row12184Orientation.signs box12184_4_gram37_run0 0 0 0 5 (182168797330018) false = box12184_4_gram37_left := by decide +kernel

private def box12184_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram37_run0 0 0 0 5 (182168797330018) true).map Grid.toRows)
private def box12184_4_gram37_right : Option (Grid 12) := box12184_4_gram37_rightRows.map Grid.ofRows
private theorem box12184_4_gram37_right_eq : splitChild? row12184Orientation.signs box12184_4_gram37_run0 0 0 0 5 (182168797330018) true = box12184_4_gram37_right := by decide +kernel

private def box12184_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram37_left.bind (run row12184Orientation.signs 6 0xb0a5a052a250a075a0525310))).map Grid.toRows)
private def box12184_4_gram38_run0 : Option (Grid 12) := box12184_4_gram38_run0Rows.map Grid.ofRows
private theorem box12184_4_gram38_run0_eq : (box12184_4_gram37_left.bind (run row12184Orientation.signs 6 0xb0a5a052a250a075a0525310)) = box12184_4_gram38_run0 := by decide +kernel

private theorem box12184_4_gram38_run : box12184_4_gram37_left.bind (run row12184Orientation.signs 6 0xb0a5a052a250a075a0525310) = box12184_4_gram38_run0 :=
  box12184_4_gram38_run0_eq

private def box12184_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram38_run0 0 0 0 7 (136958655073413) false).map Grid.toRows)
private def box12184_4_gram38_left : Option (Grid 12) := box12184_4_gram38_leftRows.map Grid.ofRows
private theorem box12184_4_gram38_left_eq : splitChild? row12184Orientation.signs box12184_4_gram38_run0 0 0 0 7 (136958655073413) false = box12184_4_gram38_left := by decide +kernel

private def box12184_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram38_run0 0 0 0 7 (136958655073413) true).map Grid.toRows)
private def box12184_4_gram38_right : Option (Grid 12) := box12184_4_gram38_rightRows.map Grid.ofRows
private theorem box12184_4_gram38_right_eq : splitChild? row12184Orientation.signs box12184_4_gram38_run0 0 0 0 7 (136958655073413) true = box12184_4_gram38_right := by decide +kernel

private def box12184_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram38_left.bind (run row12184Orientation.signs 22 0x64988496869486b084b064b040b640b1b175b1838173b0738073605287b0b3a7b3a5a375b075537051707130))).map Grid.toRows)
private def box12184_4_gram39_run0 : Option (Grid 12) := box12184_4_gram39_run0Rows.map Grid.ofRows
private theorem box12184_4_gram39_run0_eq : (box12184_4_gram38_left.bind (run row12184Orientation.signs 22 0x64988496869486b084b064b040b640b1b175b1838173b0738073605287b0b3a7b3a5a375b075537051707130)) = box12184_4_gram39_run0 := by decide +kernel

private theorem box12184_4_gram39_run : box12184_4_gram38_left.bind (run row12184Orientation.signs 22 0x64988496869486b084b064b040b640b1b175b1838173b0738073605287b0b3a7b3a5a375b075537051707130) = box12184_4_gram39_run0 :=
  box12184_4_gram39_run0_eq

def box12184_4_gram39 : Tree 12 := .close 22 0x64988496869486b084b064b040b640b1b175b1838173b0738073605287b0b3a7b3a5a375b075537051707130
private theorem box12184_4_gram39_checked : box12184_4_gram39.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram39_run (by decide +kernel)

private def box12184_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram38_right.bind (run row12184Orientation.signs 30 0x86b940b6b986b2a5b073a253a0526052653286b064b06370613086b9b3a5b0a560526532403132a06370a2505310b075a07560756052437151707130))).map Grid.toRows)
private def box12184_4_gram40_run0 : Option (Grid 12) := box12184_4_gram40_run0Rows.map Grid.ofRows
private theorem box12184_4_gram40_run0_eq : (box12184_4_gram38_right.bind (run row12184Orientation.signs 30 0x86b940b6b986b2a5b073a253a0526052653286b064b06370613086b9b3a5b0a560526532403132a06370a2505310b075a07560756052437151707130)) = box12184_4_gram40_run0 := by decide +kernel

private theorem box12184_4_gram40_run : box12184_4_gram38_right.bind (run row12184Orientation.signs 30 0x86b940b6b986b2a5b073a253a0526052653286b064b06370613086b9b3a5b0a560526532403132a06370a2505310b075a07560756052437151707130) = box12184_4_gram40_run0 :=
  box12184_4_gram40_run0_eq

private def box12184_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram40_run0 0 0 0 5 (170435664658439) false).map Grid.toRows)
private def box12184_4_gram40_left : Option (Grid 12) := box12184_4_gram40_leftRows.map Grid.ofRows
private theorem box12184_4_gram40_left_eq : splitChild? row12184Orientation.signs box12184_4_gram40_run0 0 0 0 5 (170435664658439) false = box12184_4_gram40_left := by decide +kernel

private def box12184_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram40_run0 0 0 0 5 (170435664658439) true).map Grid.toRows)
private def box12184_4_gram40_right : Option (Grid 12) := box12184_4_gram40_rightRows.map Grid.ofRows
private theorem box12184_4_gram40_right_eq : splitChild? row12184Orientation.signs box12184_4_gram40_run0 0 0 0 5 (170435664658439) true = box12184_4_gram40_right := by decide +kernel

private def box12184_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram40_left.bind (run row12184Orientation.signs 32 0x421040a840b68496217661b461a442a3b183a1838173a8b087b086b084b064b0431086b96498b6a740b68496b986a675b075b073a2536052653240b1403186b084b064b042a032a0b170b1304310b6a740b6b0a5a675b375a3756375a075b073a653a253b3a26532403132a05370a25072504310))).map Grid.toRows)
private def box12184_4_gram41_run0 : Option (Grid 12) := box12184_4_gram41_run0Rows.map Grid.ofRows
private theorem box12184_4_gram41_run0_eq : (box12184_4_gram40_left.bind (run row12184Orientation.signs 32 0x421040a840b68496217661b461a442a3b183a1838173a8b087b086b084b064b0431086b96498b6a740b68496b986a675b075b073a2536052653240b1403186b084b064b042a032a0b170b1304310b6a740b6b0a5a675b375a3756375a075b073a653a253b3a26532403132a05370a25072504310)) = box12184_4_gram41_run0 := by decide +kernel

private def box12184_4_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram41_run0.bind (run row12184Orientation.signs 26 0x421040a840b68496217661b461a442a3b183a1838173a8b087b086b084b064b0431086b96498b6a740b68496b986a675b075b073))).map Grid.toRows)
private def box12184_4_gram41_run32 : Option (Grid 12) := box12184_4_gram41_run32Rows.map Grid.ofRows
private theorem box12184_4_gram41_run32_eq : (box12184_4_gram41_run0.bind (run row12184Orientation.signs 26 0x421040a840b68496217661b461a442a3b183a1838173a8b087b086b084b064b0431086b96498b6a740b68496b986a675b075b073)) = box12184_4_gram41_run32 := by decide +kernel

private theorem box12184_4_gram41_run : box12184_4_gram40_left.bind (run row12184Orientation.signs 58 0x421040a840b68496217661b461a442a3b183a1838173a8b087b086b084b064b0431086b96498b6a740b68496b986a675b075b073a2536052653240b1403186b084b064b042a032a0b170b1304310b6a740b6b0a5a675b375a3756375a075b073a653a253b3a26532403132a05370a25072504310) = box12184_4_gram41_run32 :=
  run_from_eq row12184Orientation.signs 32 26 0x421040a840b68496217661b461a442a3b183a1838173a8b087b086b084b064b0431086b96498b6a740b68496b986a675b075b073a2536052653240b1403186b084b064b042a032a0b170b1304310b6a740b6b0a5a675b375a3756375a075b073a653a253b3a26532403132a05370a25072504310 box12184_4_gram41_run0_eq (box12184_4_gram41_run32_eq)

def box12184_4_gram41 : Tree 12 := .close 58 0x421040a840b68496217661b461a442a3b183a1838173a8b087b086b084b064b0431086b96498b6a740b68496b986a675b075b073a2536052653240b1403186b084b064b042a032a0b170b1304310b6a740b6b0a5a675b375a3756375a075b073a653a253b3a26532403132a05370a25072504310
private theorem box12184_4_gram41_checked : box12184_4_gram41.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram41_run (by decide +kernel)

private def box12184_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram40_right.bind (run row12184Orientation.signs 32 0x21a4a16442a3a18381734263a8b087b064b061702170a2504310421072ba649887b640b68496b2a5a675637561a4b073a05260526532403186b084b064b042a032a0a250a130431086b9a3b753b7b6a740b6b986b675a675b3756375b075b073a6537253b3a2a05260526532403186b064b032a063705370a2505310431040b6b2a5b0a5b075a0756075a05260526532403164b032a05170a25053104310))).map Grid.toRows)
private def box12184_4_gram42_run0 : Option (Grid 12) := box12184_4_gram42_run0Rows.map Grid.ofRows
private theorem box12184_4_gram42_run0_eq : (box12184_4_gram40_right.bind (run row12184Orientation.signs 32 0x21a4a16442a3a18381734263a8b087b064b061702170a2504310421072ba649887b640b68496b2a5a675637561a4b073a05260526532403186b084b064b042a032a0a250a130431086b9a3b753b7b6a740b6b986b675a675b3756375b075b073a6537253b3a2a05260526532403186b064b032a063705370a2505310431040b6b2a5b0a5b075a0756075a05260526532403164b032a05170a25053104310)) = box12184_4_gram42_run0 := by decide +kernel

private def box12184_4_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram42_run0.bind (run row12184Orientation.signs 32 0x21a4a16442a3a18381734263a8b087b064b061702170a2504310421072ba649887b640b68496b2a5a675637561a4b073a05260526532403186b084b064b042a032a0a250a130431086b9a3b753b7b6a740b6b986b675a675b3756375b075))).map Grid.toRows)
private def box12184_4_gram42_run32 : Option (Grid 12) := box12184_4_gram42_run32Rows.map Grid.ofRows
private theorem box12184_4_gram42_run32_eq : (box12184_4_gram42_run0.bind (run row12184Orientation.signs 32 0x21a4a16442a3a18381734263a8b087b064b061702170a2504310421072ba649887b640b68496b2a5a675637561a4b073a05260526532403186b084b064b042a032a0a250a130431086b9a3b753b7b6a740b6b986b675a675b3756375b075)) = box12184_4_gram42_run32 := by decide +kernel

private def box12184_4_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram42_run32.bind (run row12184Orientation.signs 15 0x21a4a16442a3a18381734263a8b087b064b061702170a2504310421072ba))).map Grid.toRows)
private def box12184_4_gram42_run64 : Option (Grid 12) := box12184_4_gram42_run64Rows.map Grid.ofRows
private theorem box12184_4_gram42_run64_eq : (box12184_4_gram42_run32.bind (run row12184Orientation.signs 15 0x21a4a16442a3a18381734263a8b087b064b061702170a2504310421072ba)) = box12184_4_gram42_run64 := by decide +kernel

private theorem box12184_4_gram42_run : box12184_4_gram40_right.bind (run row12184Orientation.signs 79 0x21a4a16442a3a18381734263a8b087b064b061702170a2504310421072ba649887b640b68496b2a5a675637561a4b073a05260526532403186b084b064b042a032a0a250a130431086b9a3b753b7b6a740b6b986b675a675b3756375b075b073a6537253b3a2a05260526532403186b064b032a063705370a2505310431040b6b2a5b0a5b075a0756075a05260526532403164b032a05170a25053104310) = box12184_4_gram42_run64 :=
  run_from_eq row12184Orientation.signs 32 47 0x21a4a16442a3a18381734263a8b087b064b061702170a2504310421072ba649887b640b68496b2a5a675637561a4b073a05260526532403186b084b064b042a032a0a250a130431086b9a3b753b7b6a740b6b986b675a675b3756375b075b073a6537253b3a2a05260526532403186b064b032a063705370a2505310431040b6b2a5b0a5b075a0756075a05260526532403164b032a05170a25053104310 box12184_4_gram42_run0_eq (run_from_eq row12184Orientation.signs 32 15 0x21a4a16442a3a18381734263a8b087b064b061702170a2504310421072ba649887b640b68496b2a5a675637561a4b073a05260526532403186b084b064b042a032a0a250a130431086b9a3b753b7b6a740b6b986b675a675b3756375b075 box12184_4_gram42_run32_eq (box12184_4_gram42_run64_eq))

def box12184_4_gram42 : Tree 12 := .close 79 0x21a4a16442a3a18381734263a8b087b064b061702170a2504310421072ba649887b640b68496b2a5a675637561a4b073a05260526532403186b084b064b042a032a0a250a130431086b9a3b753b7b6a740b6b986b675a675b3756375b075b073a6537253b3a2a05260526532403186b064b032a063705370a2505310431040b6b2a5b0a5b075a0756075a05260526532403164b032a05170a25053104310
private theorem box12184_4_gram42_checked : box12184_4_gram42.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box12184_4_gram42_run (by decide +kernel)

def box12184_4_gram40 : Tree 12 := .split 30 0x86b940b6b986b2a5b073a253a0526052653286b064b06370613086b9b3a5b0a560526532403132a06370a2505310b075a07560756052437151707130 0 5 (170435664658439) box12184_4_gram41 box12184_4_gram42
private theorem box12184_4_gram40_checked : box12184_4_gram40.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box12184_4_gram40_run box12184_4_gram40_left_eq box12184_4_gram40_right_eq box12184_4_gram41_checked box12184_4_gram42_checked

def box12184_4_gram38 : Tree 12 := .split 6 0xb0a5a052a250a075a0525310 0 7 (136958655073413) box12184_4_gram39 box12184_4_gram40
private theorem box12184_4_gram38_checked : box12184_4_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box12184_4_gram38_run box12184_4_gram38_left_eq box12184_4_gram38_right_eq box12184_4_gram39_checked box12184_4_gram40_checked

private def box12184_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram37_right.bind (run row12184Orientation.signs 14 0xb0a5a0526052a2506520a052a250a052a250a0756075a05260525120))).map Grid.toRows)
private def box12184_4_gram43_run0 : Option (Grid 12) := box12184_4_gram43_run0Rows.map Grid.ofRows
private theorem box12184_4_gram43_run0_eq : (box12184_4_gram37_right.bind (run row12184Orientation.signs 14 0xb0a5a0526052a2506520a052a250a052a250a0756075a05260525120)) = box12184_4_gram43_run0 := by decide +kernel

private theorem box12184_4_gram43_run : box12184_4_gram37_right.bind (run row12184Orientation.signs 14 0xb0a5a0526052a2506520a052a250a052a250a0756075a05260525120) = box12184_4_gram43_run0 :=
  box12184_4_gram43_run0_eq

private def box12184_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram43_run0 0 0 0 7 (136958655073413) false).map Grid.toRows)
private def box12184_4_gram43_left : Option (Grid 12) := box12184_4_gram43_leftRows.map Grid.ofRows
private theorem box12184_4_gram43_left_eq : splitChild? row12184Orientation.signs box12184_4_gram43_run0 0 0 0 7 (136958655073413) false = box12184_4_gram43_left := by decide +kernel

private def box12184_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram43_run0 0 0 0 7 (136958655073413) true).map Grid.toRows)
private def box12184_4_gram43_right : Option (Grid 12) := box12184_4_gram43_rightRows.map Grid.ofRows
private theorem box12184_4_gram43_right_eq : splitChild? row12184Orientation.signs box12184_4_gram43_run0 0 0 0 7 (136958655073413) true = box12184_4_gram43_right := by decide +kernel

private def box12184_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram43_left.bind (run row12184Orientation.signs 3 0x613063707130))).map Grid.toRows)
private def box12184_4_gram44_run0 : Option (Grid 12) := box12184_4_gram44_run0Rows.map Grid.ofRows
private theorem box12184_4_gram44_run0_eq : (box12184_4_gram43_left.bind (run row12184Orientation.signs 3 0x613063707130)) = box12184_4_gram44_run0 := by decide +kernel

private theorem box12184_4_gram44_run : box12184_4_gram43_left.bind (run row12184Orientation.signs 3 0x613063707130) = box12184_4_gram44_run0 :=
  box12184_4_gram44_run0_eq

private def box12184_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram44_run0 0 0 0 5 (193901930001597) false).map Grid.toRows)
private def box12184_4_gram44_left : Option (Grid 12) := box12184_4_gram44_leftRows.map Grid.ofRows
private theorem box12184_4_gram44_left_eq : splitChild? row12184Orientation.signs box12184_4_gram44_run0 0 0 0 5 (193901930001597) false = box12184_4_gram44_left := by decide +kernel

private def box12184_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram44_run0 0 0 0 5 (193901930001597) true).map Grid.toRows)
private def box12184_4_gram44_right : Option (Grid 12) := box12184_4_gram44_rightRows.map Grid.ofRows
private theorem box12184_4_gram44_right_eq : splitChild? row12184Orientation.signs box12184_4_gram44_run0 0 0 0 5 (193901930001597) true = box12184_4_gram44_right := by decide +kernel

private def box12184_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram44_left.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561a4a6536572b271726164b063702170652072ba6498a1b78496b2a5a675a27561b46052653264b140b1b6716071726186b084b06370617086b940b6b98661b461a4b183817380736052653287b0a6b086b064b086b9a3b7a675b3756375b175b0756052653240b1b170a250321053b7b3a5b1a5b0a5b175a175b075a07553705170217072505310))).map Grid.toRows)
private def box12184_4_gram45_run0 : Option (Grid 12) := box12184_4_gram45_run0Rows.map Grid.ofRows
private theorem box12184_4_gram45_run0_eq : (box12184_4_gram44_left.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561a4a6536572b271726164b063702170652072ba6498a1b78496b2a5a675a27561b46052653264b140b1b6716071726186b084b06370617086b940b6b98661b461a4b183817380736052653287b0a6b086b064b086b9a3b7a675b3756375b175b0756052653240b1b170a250321053b7b3a5b1a5b0a5b175a175b075a07553705170217072505310)) = box12184_4_gram45_run0 := by decide +kernel

private def box12184_4_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram45_run0.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561a4a6536572b271726164b063702170652072ba6498a1b78496b2a5a675a27561b46052653264b140b1b6716071726186b084b06370617086b940b6b98661b461a4b18381738073))).map Grid.toRows)
private def box12184_4_gram45_run32 : Option (Grid 12) := box12184_4_gram45_run32Rows.map Grid.ofRows
private theorem box12184_4_gram45_run32_eq : (box12184_4_gram45_run0.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561a4a6536572b271726164b063702170652072ba6498a1b78496b2a5a675a27561b46052653264b140b1b6716071726186b084b06370617086b940b6b98661b461a4b18381738073)) = box12184_4_gram45_run32 := by decide +kernel

private def box12184_4_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram45_run32.bind (run row12184Orientation.signs 9 0x217672b5b2a5b275a27561a4a6536572b271))).map Grid.toRows)
private def box12184_4_gram45_run64 : Option (Grid 12) := box12184_4_gram45_run64Rows.map Grid.ofRows
private theorem box12184_4_gram45_run64_eq : (box12184_4_gram45_run32.bind (run row12184Orientation.signs 9 0x217672b5b2a5b275a27561a4a6536572b271)) = box12184_4_gram45_run64 := by decide +kernel

private theorem box12184_4_gram45_run : box12184_4_gram44_left.bind (run row12184Orientation.signs 73 0x217672b5b2a5b275a27561a4a6536572b271726164b063702170652072ba6498a1b78496b2a5a675a27561b46052653264b140b1b6716071726186b084b06370617086b940b6b98661b461a4b183817380736052653287b0a6b086b064b086b9a3b7a675b3756375b175b0756052653240b1b170a250321053b7b3a5b1a5b0a5b175a175b075a07553705170217072505310) = box12184_4_gram45_run64 :=
  run_from_eq row12184Orientation.signs 32 41 0x217672b5b2a5b275a27561a4a6536572b271726164b063702170652072ba6498a1b78496b2a5a675a27561b46052653264b140b1b6716071726186b084b06370617086b940b6b98661b461a4b183817380736052653287b0a6b086b064b086b9a3b7a675b3756375b175b0756052653240b1b170a250321053b7b3a5b1a5b0a5b175a175b075a07553705170217072505310 box12184_4_gram45_run0_eq (run_from_eq row12184Orientation.signs 32 9 0x217672b5b2a5b275a27561a4a6536572b271726164b063702170652072ba6498a1b78496b2a5a675a27561b46052653264b140b1b6716071726186b084b06370617086b940b6b98661b461a4b18381738073 box12184_4_gram45_run32_eq (box12184_4_gram45_run64_eq))

def box12184_4_gram45 : Tree 12 := .close 73 0x217672b5b2a5b275a27561a4a6536572b271726164b063702170652072ba6498a1b78496b2a5a675a27561b46052653264b140b1b6716071726186b084b06370617086b940b6b98661b461a4b183817380736052653287b0a6b086b064b086b9a3b7a675b3756375b175b0756052653240b1b170a250321053b7b3a5b1a5b0a5b175a175b075a07553705170217072505310
private theorem box12184_4_gram45_checked : box12184_4_gram45.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram45_run (by decide +kernel)

private def box12184_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram44_right.bind (run row12184Orientation.signs 32 0xa64164b06170a1406498a1b740b68496a675b17561a48694b164b1a26052403186b084b064b051a061702170a140a1306520431072bab6a740b68496b2a5b0a5a675a05260527261403186b064b021706520431086b940b6605260717261403164b065204310b6a740b6b986a2b5b2a5b0a5a67561b461a4b1a2a0526052403186b064b0b2a061702170a250a1306520431072ba86b9b6a740b6b2a5b0a5a675a05260524031a6b0a2506520431040b6b176b0a5a05260526170a2506520b1756175b075a0756075a052605265705170))).map Grid.toRows)
private def box12184_4_gram46_run0 : Option (Grid 12) := box12184_4_gram46_run0Rows.map Grid.ofRows
private theorem box12184_4_gram46_run0_eq : (box12184_4_gram44_right.bind (run row12184Orientation.signs 32 0xa64164b06170a1406498a1b740b68496a675b17561a48694b164b1a26052403186b084b064b051a061702170a140a1306520431072bab6a740b68496b2a5b0a5a675a05260527261403186b064b021706520431086b940b6605260717261403164b065204310b6a740b6b986a2b5b2a5b0a5a67561b461a4b1a2a0526052403186b064b0b2a061702170a250a1306520431072ba86b9b6a740b6b2a5b0a5a675a05260524031a6b0a2506520431040b6b176b0a5a05260526170a2506520b1756175b075a0756075a052605265705170)) = box12184_4_gram46_run0 := by decide +kernel

private def box12184_4_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram46_run0.bind (run row12184Orientation.signs 32 0xa64164b06170a1406498a1b740b68496a675b17561a48694b164b1a26052403186b084b064b051a061702170a140a1306520431072bab6a740b68496b2a5b0a5a675a05260527261403186b064b021706520431086b940b6605260717261403164b065204310b6a740b6b986a2b5b2a5b0a5a67561b461a4b1a2a0526052403186b064b0b2a061702170a250a1306520))).map Grid.toRows)
private def box12184_4_gram46_run32 : Option (Grid 12) := box12184_4_gram46_run32Rows.map Grid.ofRows
private theorem box12184_4_gram46_run32_eq : (box12184_4_gram46_run0.bind (run row12184Orientation.signs 32 0xa64164b06170a1406498a1b740b68496a675b17561a48694b164b1a26052403186b084b064b051a061702170a140a1306520431072bab6a740b68496b2a5b0a5a675a05260527261403186b064b021706520431086b940b6605260717261403164b065204310b6a740b6b986a2b5b2a5b0a5a67561b461a4b1a2a0526052403186b064b0b2a061702170a250a1306520)) = box12184_4_gram46_run32 := by decide +kernel

private def box12184_4_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram46_run32.bind (run row12184Orientation.signs 32 0xa64164b06170a1406498a1b740b68496a675b17561a48694b164b1a26052403186b084b064b051a061702170a140a1306520431072bab6a740b68496b2a5b0a5a675a05260527261403186b064b02170))).map Grid.toRows)
private def box12184_4_gram46_run64 : Option (Grid 12) := box12184_4_gram46_run64Rows.map Grid.ofRows
private theorem box12184_4_gram46_run64_eq : (box12184_4_gram46_run32.bind (run row12184Orientation.signs 32 0xa64164b06170a1406498a1b740b68496a675b17561a48694b164b1a26052403186b084b064b051a061702170a140a1306520431072bab6a740b68496b2a5b0a5a675a05260527261403186b064b02170)) = box12184_4_gram46_run64 := by decide +kernel

private def box12184_4_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram46_run64.bind (run row12184Orientation.signs 8 0xa64164b06170a1406498a1b740b68496))).map Grid.toRows)
private def box12184_4_gram46_run96 : Option (Grid 12) := box12184_4_gram46_run96Rows.map Grid.ofRows
private theorem box12184_4_gram46_run96_eq : (box12184_4_gram46_run64.bind (run row12184Orientation.signs 8 0xa64164b06170a1406498a1b740b68496)) = box12184_4_gram46_run96 := by decide +kernel

private theorem box12184_4_gram46_run : box12184_4_gram44_right.bind (run row12184Orientation.signs 104 0xa64164b06170a1406498a1b740b68496a675b17561a48694b164b1a26052403186b084b064b051a061702170a140a1306520431072bab6a740b68496b2a5b0a5a675a05260527261403186b064b021706520431086b940b6605260717261403164b065204310b6a740b6b986a2b5b2a5b0a5a67561b461a4b1a2a0526052403186b064b0b2a061702170a250a1306520431072ba86b9b6a740b6b2a5b0a5a675a05260524031a6b0a2506520431040b6b176b0a5a05260526170a2506520b1756175b075a0756075a052605265705170) = box12184_4_gram46_run96 :=
  run_from_eq row12184Orientation.signs 32 72 0xa64164b06170a1406498a1b740b68496a675b17561a48694b164b1a26052403186b084b064b051a061702170a140a1306520431072bab6a740b68496b2a5b0a5a675a05260527261403186b064b021706520431086b940b6605260717261403164b065204310b6a740b6b986a2b5b2a5b0a5a67561b461a4b1a2a0526052403186b064b0b2a061702170a250a1306520431072ba86b9b6a740b6b2a5b0a5a675a05260524031a6b0a2506520431040b6b176b0a5a05260526170a2506520b1756175b075a0756075a052605265705170 box12184_4_gram46_run0_eq (run_from_eq row12184Orientation.signs 32 40 0xa64164b06170a1406498a1b740b68496a675b17561a48694b164b1a26052403186b084b064b051a061702170a140a1306520431072bab6a740b68496b2a5b0a5a675a05260527261403186b064b021706520431086b940b6605260717261403164b065204310b6a740b6b986a2b5b2a5b0a5a67561b461a4b1a2a0526052403186b064b0b2a061702170a250a1306520 box12184_4_gram46_run32_eq (run_from_eq row12184Orientation.signs 32 8 0xa64164b06170a1406498a1b740b68496a675b17561a48694b164b1a26052403186b084b064b051a061702170a140a1306520431072bab6a740b68496b2a5b0a5a675a05260527261403186b064b02170 box12184_4_gram46_run64_eq (box12184_4_gram46_run96_eq)))

def box12184_4_gram46 : Tree 12 := .close 104 0xa64164b06170a1406498a1b740b68496a675b17561a48694b164b1a26052403186b084b064b051a061702170a140a1306520431072bab6a740b68496b2a5b0a5a675a05260527261403186b064b021706520431086b940b6605260717261403164b065204310b6a740b6b986a2b5b2a5b0a5a67561b461a4b1a2a0526052403186b064b0b2a061702170a250a1306520431072ba86b9b6a740b6b2a5b0a5a675a05260524031a6b0a2506520431040b6b176b0a5a05260526170a2506520b1756175b075a0756075a052605265705170
private theorem box12184_4_gram46_checked : box12184_4_gram46.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box12184_4_gram46_run (by decide +kernel)

def box12184_4_gram44 : Tree 12 := .split 3 0x613063707130 0 5 (193901930001597) box12184_4_gram45 box12184_4_gram46
private theorem box12184_4_gram44_checked : box12184_4_gram44.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram43_left = true :=
  Tree.checkToFrom_split_eq box12184_4_gram44_run box12184_4_gram44_left_eq box12184_4_gram44_right_eq box12184_4_gram45_checked box12184_4_gram46_checked

private def box12184_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram43_right.bind (run row12184Orientation.signs 32 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4b0a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b986b176a2b5b2a5b0a5a6756375b075a07561b4b3a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b176a2b5b2a5b0a5a6756375b075a075b3a250a2a05260526532403164b0b2a032a06370617061304310b6a740b6a2b5b2a5b0a5a6756375a05260524031a6b064b0b2a0a25065205310431040b6b0a5b1756175b075a0756075a052605264b065705170a2507130))).map Grid.toRows)
private def box12184_4_gram47_run0 : Option (Grid 12) := box12184_4_gram47_run0Rows.map Grid.ofRows
private theorem box12184_4_gram47_run0_eq : (box12184_4_gram43_right.bind (run row12184Orientation.signs 32 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4b0a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b986b176a2b5b2a5b0a5a6756375b075a07561b4b3a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b176a2b5b2a5b0a5a6756375b075a075b3a250a2a05260526532403164b0b2a032a06370617061304310b6a740b6a2b5b2a5b0a5a6756375a05260524031a6b064b0b2a0a25065205310431040b6b0a5b1756175b075a0756075a052605264b065705170a2507130)) = box12184_4_gram47_run0 := by decide +kernel

private def box12184_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram47_run0.bind (run row12184Orientation.signs 32 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4b0a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b986b176a2b5b2a5b0a5a6756375b075a07561b4b3a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b176a2b5b2a5b0a5a6756375b075a075b3a250a2a05260526532403164b0b2a032a0637061706130))).map Grid.toRows)
private def box12184_4_gram47_run32 : Option (Grid 12) := box12184_4_gram47_run32Rows.map Grid.ofRows
private theorem box12184_4_gram47_run32_eq : (box12184_4_gram47_run0.bind (run row12184Orientation.signs 32 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4b0a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b986b176a2b5b2a5b0a5a6756375b075a07561b4b3a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b176a2b5b2a5b0a5a6756375b075a075b3a250a2a05260526532403164b0b2a032a0637061706130)) = box12184_4_gram47_run32 := by decide +kernel

private def box12184_4_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram47_run32.bind (run row12184Orientation.signs 32 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4b0a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b986b176a2b5b2a5b0a5a6756375b075a07561b4b3a250a2a05260526532))).map Grid.toRows)
private def box12184_4_gram47_run64 : Option (Grid 12) := box12184_4_gram47_run64Rows.map Grid.ofRows
private theorem box12184_4_gram47_run64_eq : (box12184_4_gram47_run32.bind (run row12184Orientation.signs 32 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4b0a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b986b176a2b5b2a5b0a5a6756375b075a07561b4b3a250a2a05260526532)) = box12184_4_gram47_run64 := by decide +kernel

private def box12184_4_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram47_run64.bind (run row12184Orientation.signs 32 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4))).map Grid.toRows)
private def box12184_4_gram47_run96 : Option (Grid 12) := box12184_4_gram47_run96Rows.map Grid.ofRows
private theorem box12184_4_gram47_run96_eq : (box12184_4_gram47_run64.bind (run row12184Orientation.signs 32 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4)) = box12184_4_gram47_run96 := by decide +kernel

private def box12184_4_gram47_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram47_run96.bind (run row12184Orientation.signs 15 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b6))).map Grid.toRows)
private def box12184_4_gram47_run128 : Option (Grid 12) := box12184_4_gram47_run128Rows.map Grid.ofRows
private theorem box12184_4_gram47_run128_eq : (box12184_4_gram47_run96.bind (run row12184Orientation.signs 15 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b6)) = box12184_4_gram47_run128 := by decide +kernel

private theorem box12184_4_gram47_run : box12184_4_gram43_right.bind (run row12184Orientation.signs 143 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4b0a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b986b176a2b5b2a5b0a5a6756375b075a07561b4b3a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b176a2b5b2a5b0a5a6756375b075a075b3a250a2a05260526532403164b0b2a032a06370617061304310b6a740b6a2b5b2a5b0a5a6756375a05260524031a6b064b0b2a0a25065205310431040b6b0a5b1756175b075a0756075a052605264b065705170a2507130) = box12184_4_gram47_run128 :=
  run_from_eq row12184Orientation.signs 32 111 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4b0a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b986b176a2b5b2a5b0a5a6756375b075a07561b4b3a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b176a2b5b2a5b0a5a6756375b075a075b3a250a2a05260526532403164b0b2a032a06370617061304310b6a740b6a2b5b2a5b0a5a6756375a05260524031a6b064b0b2a0a25065205310431040b6b0a5b1756175b075a0756075a052605264b065705170a2507130 box12184_4_gram47_run0_eq (run_from_eq row12184Orientation.signs 32 79 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4b0a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b986b176a2b5b2a5b0a5a6756375b075a07561b4b3a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b176a2b5b2a5b0a5a6756375b075a075b3a250a2a05260526532403164b0b2a032a0637061706130 box12184_4_gram47_run32_eq (run_from_eq row12184Orientation.signs 32 47 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4b0a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b986b176a2b5b2a5b0a5a6756375b075a07561b4b3a250a2a05260526532 box12184_4_gram47_run64_eq (run_from_eq row12184Orientation.signs 32 15 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4 box12184_4_gram47_run96_eq (box12184_4_gram47_run128_eq))))

def box12184_4_gram47 : Tree 12 := .close 143 0xa06464a3a64360526532403164b043a032a063705360a3404310649840b68496a675b075a075b0a250a2605265326071a041403186b064b084a043a032a063705360a140a130431086b9b6a740b6b986a2b5b2a5a6756375b075a07561b4b0a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b986b176a2b5b2a5b0a5a6756375b075a07561b4b3a250a2a05260526532403186b064b0b2a032a063705360431086b953b7b6a740b6b176a2b5b2a5b0a5a6756375b075a075b3a250a2a05260526532403164b0b2a032a06370617061304310b6a740b6a2b5b2a5b0a5a6756375a05260524031a6b064b0b2a0a25065205310431040b6b0a5b1756175b075a0756075a052605264b065705170a2507130
private theorem box12184_4_gram47_checked : box12184_4_gram47.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box12184_4_gram47_run (by decide +kernel)

def box12184_4_gram43 : Tree 12 := .split 14 0xb0a5a0526052a2506520a052a250a052a250a0756075a05260525120 0 7 (136958655073413) box12184_4_gram44 box12184_4_gram47
private theorem box12184_4_gram43_checked : box12184_4_gram43.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box12184_4_gram43_run box12184_4_gram43_left_eq box12184_4_gram43_right_eq box12184_4_gram44_checked box12184_4_gram47_checked

def box12184_4_gram37 : Tree 12 := .split 1 0x4031 0 5 (182168797330018) box12184_4_gram38 box12184_4_gram43
private theorem box12184_4_gram37_checked : box12184_4_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box12184_4_gram37_run box12184_4_gram37_left_eq box12184_4_gram37_right_eq box12184_4_gram38_checked box12184_4_gram43_checked

private def box12184_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram36_right.bind (run row12184Orientation.signs 4 0xa05260526075a073))).map Grid.toRows)
private def box12184_4_gram48_run0 : Option (Grid 12) := box12184_4_gram48_run0Rows.map Grid.ofRows
private theorem box12184_4_gram48_run0_eq : (box12184_4_gram36_right.bind (run row12184Orientation.signs 4 0xa05260526075a073)) = box12184_4_gram48_run0 := by decide +kernel

private theorem box12184_4_gram48_run : box12184_4_gram36_right.bind (run row12184Orientation.signs 4 0xa05260526075a073) = box12184_4_gram48_run0 :=
  box12184_4_gram48_run0_eq

private def box12184_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram48_run0 0 0 0 5 (182168797330018) false).map Grid.toRows)
private def box12184_4_gram48_left : Option (Grid 12) := box12184_4_gram48_leftRows.map Grid.ofRows
private theorem box12184_4_gram48_left_eq : splitChild? row12184Orientation.signs box12184_4_gram48_run0 0 0 0 5 (182168797330018) false = box12184_4_gram48_left := by decide +kernel

private def box12184_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram48_run0 0 0 0 5 (182168797330018) true).map Grid.toRows)
private def box12184_4_gram48_right : Option (Grid 12) := box12184_4_gram48_rightRows.map Grid.ofRows
private theorem box12184_4_gram48_right_eq : splitChild? row12184Orientation.signs box12184_4_gram48_run0 0 0 0 5 (182168797330018) true = box12184_4_gram48_right := by decide +kernel

private def box12184_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram48_left.bind (run row12184Orientation.signs 32 0x403143a04310409890b6b0a590a480a3a05284a0b980a980a3b7b6a790b640b6a675b37590a4a2536052653240a132a0b980a9805360a130b986b0a5637580a39062a05260526532904186b064b086b992b8a3b7b6a7b986b2a5b0a5a675b375637591a4a253653240a186b082a032a05360a13086b9a3b753b7b375637580a3a253b3a2a052605232a05360a2506520a6b5b2a5b0a56375a075a0526052a25065205310))).map Grid.toRows)
private def box12184_4_gram49_run0 : Option (Grid 12) := box12184_4_gram49_run0Rows.map Grid.ofRows
private theorem box12184_4_gram49_run0_eq : (box12184_4_gram48_left.bind (run row12184Orientation.signs 32 0x403143a04310409890b6b0a590a480a3a05284a0b980a980a3b7b6a790b640b6a675b37590a4a2536052653240a132a0b980a9805360a130b986b0a5637580a39062a05260526532904186b064b086b992b8a3b7b6a7b986b2a5b0a5a675b375637591a4a253653240a186b082a032a05360a13086b9a3b753b7b375637580a3a253b3a2a052605232a05360a2506520a6b5b2a5b0a56375a075a0526052a25065205310)) = box12184_4_gram49_run0 := by decide +kernel

private def box12184_4_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram49_run0.bind (run row12184Orientation.signs 32 0x403143a04310409890b6b0a590a480a3a05284a0b980a980a3b7b6a790b640b6a675b37590a4a2536052653240a132a0b980a9805360a130b986b0a5637580a39062a05260526532904186b064b086b992b8a3b7b6a7b986b2a5b0a5a675b375637591a4))).map Grid.toRows)
private def box12184_4_gram49_run32 : Option (Grid 12) := box12184_4_gram49_run32Rows.map Grid.ofRows
private theorem box12184_4_gram49_run32_eq : (box12184_4_gram49_run0.bind (run row12184Orientation.signs 32 0x403143a04310409890b6b0a590a480a3a05284a0b980a980a3b7b6a790b640b6a675b37590a4a2536052653240a132a0b980a9805360a130b986b0a5637580a39062a05260526532904186b064b086b992b8a3b7b6a7b986b2a5b0a5a675b375637591a4)) = box12184_4_gram49_run32 := by decide +kernel

private def box12184_4_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram49_run32.bind (run row12184Orientation.signs 18 0x403143a04310409890b6b0a590a480a3a05284a0b980a980a3b7b6a790b640b6a675b375))).map Grid.toRows)
private def box12184_4_gram49_run64 : Option (Grid 12) := box12184_4_gram49_run64Rows.map Grid.ofRows
private theorem box12184_4_gram49_run64_eq : (box12184_4_gram49_run32.bind (run row12184Orientation.signs 18 0x403143a04310409890b6b0a590a480a3a05284a0b980a980a3b7b6a790b640b6a675b375)) = box12184_4_gram49_run64 := by decide +kernel

private theorem box12184_4_gram49_run : box12184_4_gram48_left.bind (run row12184Orientation.signs 82 0x403143a04310409890b6b0a590a480a3a05284a0b980a980a3b7b6a790b640b6a675b37590a4a2536052653240a132a0b980a9805360a130b986b0a5637580a39062a05260526532904186b064b086b992b8a3b7b6a7b986b2a5b0a5a675b375637591a4a253653240a186b082a032a05360a13086b9a3b753b7b375637580a3a253b3a2a052605232a05360a2506520a6b5b2a5b0a56375a075a0526052a25065205310) = box12184_4_gram49_run64 :=
  run_from_eq row12184Orientation.signs 32 50 0x403143a04310409890b6b0a590a480a3a05284a0b980a980a3b7b6a790b640b6a675b37590a4a2536052653240a132a0b980a9805360a130b986b0a5637580a39062a05260526532904186b064b086b992b8a3b7b6a7b986b2a5b0a5a675b375637591a4a253653240a186b082a032a05360a13086b9a3b753b7b375637580a3a253b3a2a052605232a05360a2506520a6b5b2a5b0a56375a075a0526052a25065205310 box12184_4_gram49_run0_eq (run_from_eq row12184Orientation.signs 32 18 0x403143a04310409890b6b0a590a480a3a05284a0b980a980a3b7b6a790b640b6a675b37590a4a2536052653240a132a0b980a9805360a130b986b0a5637580a39062a05260526532904186b064b086b992b8a3b7b6a7b986b2a5b0a5a675b375637591a4 box12184_4_gram49_run32_eq (box12184_4_gram49_run64_eq))

def box12184_4_gram49 : Tree 12 := .close 82 0x403143a04310409890b6b0a590a480a3a05284a0b980a980a3b7b6a790b640b6a675b37590a4a2536052653240a132a0b980a9805360a130b986b0a5637580a39062a05260526532904186b064b086b992b8a3b7b6a7b986b2a5b0a5a675b375637591a4a253653240a186b082a032a05360a13086b9a3b753b7b375637580a3a253b3a2a052605232a05360a2506520a6b5b2a5b0a56375a075a0526052a25065205310
private theorem box12184_4_gram49_checked : box12184_4_gram49.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram48_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram49_run (by decide +kernel)

private def box12184_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram48_right.bind (run row12184Orientation.signs 3 0x607560526570))).map Grid.toRows)
private def box12184_4_gram50_run0 : Option (Grid 12) := box12184_4_gram50_run0Rows.map Grid.ofRows
private theorem box12184_4_gram50_run0_eq : (box12184_4_gram48_right.bind (run row12184Orientation.signs 3 0x607560526570)) = box12184_4_gram50_run0 := by decide +kernel

private theorem box12184_4_gram50_run : box12184_4_gram48_right.bind (run row12184Orientation.signs 3 0x607560526570) = box12184_4_gram50_run0 :=
  box12184_4_gram50_run0_eq

def box12184_4_gram50 : Tree 12 := .close 3 0x607560526570
private theorem box12184_4_gram50_checked : box12184_4_gram50.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram48_right = true :=
  Tree.checkToFrom_close_eq box12184_4_gram50_run (by decide +kernel)

def box12184_4_gram48 : Tree 12 := .split 4 0xa05260526075a073 0 5 (182168797330018) box12184_4_gram49 box12184_4_gram50
private theorem box12184_4_gram48_checked : box12184_4_gram48.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box12184_4_gram48_run box12184_4_gram48_left_eq box12184_4_gram48_right_eq box12184_4_gram49_checked box12184_4_gram50_checked

def box12184_4_gram36 : Tree 12 := .split 1 0x5120 0 7 (159850790940001) box12184_4_gram37 box12184_4_gram48
theorem box12184_4_gram36_checked : box12184_4_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box12184_4_gram36_run box12184_4_gram36_left_eq box12184_4_gram36_right_eq box12184_4_gram37_checked box12184_4_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
