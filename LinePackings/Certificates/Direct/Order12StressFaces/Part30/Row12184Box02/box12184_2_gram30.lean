module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box02.Bounds

/-! # Gram checks for row 12184 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram18_right.bind (run row12184Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12184_2_gram30_run0 : Option (Grid 12) := box12184_2_gram30_run0Rows.map Grid.ofRows
private theorem box12184_2_gram30_run0_eq : (box12184_2_gram18_right.bind (run row12184Orientation.signs 1 0x5120)) = box12184_2_gram30_run0 := by decide +kernel

private theorem box12184_2_gram30_run : box12184_2_gram18_right.bind (run row12184Orientation.signs 1 0x5120) = box12184_2_gram30_run0 :=
  box12184_2_gram30_run0_eq

private def box12184_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram30_run0 0 0 0 7 (158793572483719) false).map Grid.toRows)
private def box12184_2_gram30_left : Option (Grid 12) := box12184_2_gram30_leftRows.map Grid.ofRows
private theorem box12184_2_gram30_left_eq : splitChild? row12184Orientation.signs box12184_2_gram30_run0 0 0 0 7 (158793572483719) false = box12184_2_gram30_left := by decide +kernel

private def box12184_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram30_run0 0 0 0 7 (158793572483719) true).map Grid.toRows)
private def box12184_2_gram30_right : Option (Grid 12) := box12184_2_gram30_rightRows.map Grid.ofRows
private theorem box12184_2_gram30_right_eq : splitChild? row12184Orientation.signs box12184_2_gram30_run0 0 0 0 7 (158793572483719) true = box12184_2_gram30_right := by decide +kernel

private theorem box12184_2_gram31_run : box12184_2_gram30_left.bind (run row12184Orientation.signs 0 0x0) = box12184_2_gram30_left :=
  run_from_zero row12184Orientation.signs 0 box12184_2_gram30_left

private def box12184_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram30_left 0 0 0 5 (181253358242383) false).map Grid.toRows)
private def box12184_2_gram31_left : Option (Grid 12) := box12184_2_gram31_leftRows.map Grid.ofRows
private theorem box12184_2_gram31_left_eq : splitChild? row12184Orientation.signs box12184_2_gram30_left 0 0 0 5 (181253358242383) false = box12184_2_gram31_left := by decide +kernel

private def box12184_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram30_left 0 0 0 5 (181253358242383) true).map Grid.toRows)
private def box12184_2_gram31_right : Option (Grid 12) := box12184_2_gram31_rightRows.map Grid.ofRows
private theorem box12184_2_gram31_right_eq : splitChild? row12184Orientation.signs box12184_2_gram30_left 0 0 0 5 (181253358242383) true = box12184_2_gram31_right := by decide +kernel

private def box12184_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram31_left.bind (run row12184Orientation.signs 4 0xb0a5a075a0525310))).map Grid.toRows)
private def box12184_2_gram32_run0 : Option (Grid 12) := box12184_2_gram32_run0Rows.map Grid.ofRows
private theorem box12184_2_gram32_run0_eq : (box12184_2_gram31_left.bind (run row12184Orientation.signs 4 0xb0a5a075a0525310)) = box12184_2_gram32_run0 := by decide +kernel

private theorem box12184_2_gram32_run : box12184_2_gram31_left.bind (run row12184Orientation.signs 4 0xb0a5a075a0525310) = box12184_2_gram32_run0 :=
  box12184_2_gram32_run0_eq

private def box12184_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram32_run0 0 0 0 7 (135742263295922) false).map Grid.toRows)
private def box12184_2_gram32_left : Option (Grid 12) := box12184_2_gram32_leftRows.map Grid.ofRows
private theorem box12184_2_gram32_left_eq : splitChild? row12184Orientation.signs box12184_2_gram32_run0 0 0 0 7 (135742263295922) false = box12184_2_gram32_left := by decide +kernel

private def box12184_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram32_run0 0 0 0 7 (135742263295922) true).map Grid.toRows)
private def box12184_2_gram32_right : Option (Grid 12) := box12184_2_gram32_rightRows.map Grid.ofRows
private theorem box12184_2_gram32_right_eq : splitChild? row12184Orientation.signs box12184_2_gram32_run0 0 0 0 7 (135742263295922) true = box12184_2_gram32_right := by decide +kernel

private def box12184_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram32_left.bind (run row12184Orientation.signs 31 0x7210217661b461a4b18364b17251a6b064b061b0a1b7a675b375b175b1838173b0736052403187b0b3a5a3756175b0756152437153705170217072507130))).map Grid.toRows)
private def box12184_2_gram33_run0 : Option (Grid 12) := box12184_2_gram33_run0Rows.map Grid.ofRows
private theorem box12184_2_gram33_run0_eq : (box12184_2_gram32_left.bind (run row12184Orientation.signs 31 0x7210217661b461a4b18364b17251a6b064b061b0a1b7a675b375b175b1838173b0736052403187b0b3a5a3756175b0756152437153705170217072507130)) = box12184_2_gram33_run0 := by decide +kernel

private theorem box12184_2_gram33_run : box12184_2_gram32_left.bind (run row12184Orientation.signs 31 0x7210217661b461a4b18364b17251a6b064b061b0a1b7a675b375b175b1838173b0736052403187b0b3a5a3756175b0756152437153705170217072507130) = box12184_2_gram33_run0 :=
  box12184_2_gram33_run0_eq

def box12184_2_gram33 : Tree 12 := .close 31 0x7210217661b461a4b18364b17251a6b064b061b0a1b7a675b375b175b1838173b0736052403187b0b3a5a3756175b0756152437153705170217072507130
private theorem box12184_2_gram33_checked : box12184_2_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box12184_2_gram33_run (by decide +kernel)

private def box12184_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram32_right.bind (run row12184Orientation.signs 32 0x40316370431086b940b6b986b2a56375b073a253b3a2a05260526532403186b064b032a063705360431040b6b2a5b0a56375b073a253b3a2a0526052653264b032a06370b265a253a05260526532403132a06370a2505310a07560756052437151707130))).map Grid.toRows)
private def box12184_2_gram34_run0 : Option (Grid 12) := box12184_2_gram34_run0Rows.map Grid.ofRows
private theorem box12184_2_gram34_run0_eq : (box12184_2_gram32_right.bind (run row12184Orientation.signs 32 0x40316370431086b940b6b986b2a56375b073a253b3a2a05260526532403186b064b032a063705360431040b6b2a5b0a56375b073a253b3a2a0526052653264b032a06370b265a253a05260526532403132a06370a2505310a07560756052437151707130)) = box12184_2_gram34_run0 := by decide +kernel

private def box12184_2_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram34_run0.bind (run row12184Orientation.signs 18 0x40316370431086b940b6b986b2a56375b073a253b3a2a05260526532403186b064b032a0))).map Grid.toRows)
private def box12184_2_gram34_run32 : Option (Grid 12) := box12184_2_gram34_run32Rows.map Grid.ofRows
private theorem box12184_2_gram34_run32_eq : (box12184_2_gram34_run0.bind (run row12184Orientation.signs 18 0x40316370431086b940b6b986b2a56375b073a253b3a2a05260526532403186b064b032a0)) = box12184_2_gram34_run32 := by decide +kernel

private theorem box12184_2_gram34_run : box12184_2_gram32_right.bind (run row12184Orientation.signs 50 0x40316370431086b940b6b986b2a56375b073a253b3a2a05260526532403186b064b032a063705360431040b6b2a5b0a56375b073a253b3a2a0526052653264b032a06370b265a253a05260526532403132a06370a2505310a07560756052437151707130) = box12184_2_gram34_run32 :=
  run_from_eq row12184Orientation.signs 32 18 0x40316370431086b940b6b986b2a56375b073a253b3a2a05260526532403186b064b032a063705360431040b6b2a5b0a56375b073a253b3a2a0526052653264b032a06370b265a253a05260526532403132a06370a2505310a07560756052437151707130 box12184_2_gram34_run0_eq (box12184_2_gram34_run32_eq)

private def box12184_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram34_run32 0 0 0 5 (169431941933919) false).map Grid.toRows)
private def box12184_2_gram34_left : Option (Grid 12) := box12184_2_gram34_leftRows.map Grid.ofRows
private theorem box12184_2_gram34_left_eq : splitChild? row12184Orientation.signs box12184_2_gram34_run32 0 0 0 5 (169431941933919) false = box12184_2_gram34_left := by decide +kernel

private def box12184_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram34_run32 0 0 0 5 (169431941933919) true).map Grid.toRows)
private def box12184_2_gram34_right : Option (Grid 12) := box12184_2_gram34_rightRows.map Grid.ofRows
private theorem box12184_2_gram34_right_eq : splitChild? row12184Orientation.signs box12184_2_gram34_run32 0 0 0 5 (169431941933919) true = box12184_2_gram34_right := by decide +kernel

private def box12184_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram34_left.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a67560756532405186b084b064b054a03250513053b7b6a7b0a5a675b3756375a075b073a653b3a26532513232a0537051702170a2507250))).map Grid.toRows)
private def box12184_2_gram35_run0 : Option (Grid 12) := box12184_2_gram35_run0Rows.map Grid.ofRows
private theorem box12184_2_gram35_run0_eq : (box12184_2_gram34_left.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a67560756532405186b084b064b054a03250513053b7b6a7b0a5a675b3756375a075b073a653b3a26532513232a0537051702170a2507250)) = box12184_2_gram35_run0 := by decide +kernel

private theorem box12184_2_gram35_run : box12184_2_gram34_left.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a67560756532405186b084b064b054a03250513053b7b6a7b0a5a675b3756375a075b073a653b3a26532513232a0537051702170a2507250) = box12184_2_gram35_run0 :=
  box12184_2_gram35_run0_eq

def box12184_2_gram35 : Tree 12 := .close 32 0xb6406498b6a78496a67560756532405186b084b064b054a03250513053b7b6a7b0a5a675b3756375a075b073a653b3a26532513232a0537051702170a2507250
private theorem box12184_2_gram35_checked : box12184_2_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram34_left = true :=
  Tree.checkToFrom_close_eq box12184_2_gram35_run (by decide +kernel)

private def box12184_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram34_right.bind (run row12184Orientation.signs 32 0x64a3a64364b043a043106498a3b7b6a740b68496a6756375b075b073a05260526532403186b084b064b032a0431053b7b6a740b6b0a5a675b3756375a0756075b073a653a253b3a2a05260526532403164b032a05370a25053104310))).map Grid.toRows)
private def box12184_2_gram36_run0 : Option (Grid 12) := box12184_2_gram36_run0Rows.map Grid.ofRows
private theorem box12184_2_gram36_run0_eq : (box12184_2_gram34_right.bind (run row12184Orientation.signs 32 0x64a3a64364b043a043106498a3b7b6a740b68496a6756375b075b073a05260526532403186b084b064b032a0431053b7b6a740b6b0a5a675b3756375a0756075b073a653a253b3a2a05260526532403164b032a05370a25053104310)) = box12184_2_gram36_run0 := by decide +kernel

private def box12184_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram36_run0.bind (run row12184Orientation.signs 14 0x64a3a64364b043a043106498a3b7b6a740b68496a6756375b075b073))).map Grid.toRows)
private def box12184_2_gram36_run32 : Option (Grid 12) := box12184_2_gram36_run32Rows.map Grid.ofRows
private theorem box12184_2_gram36_run32_eq : (box12184_2_gram36_run0.bind (run row12184Orientation.signs 14 0x64a3a64364b043a043106498a3b7b6a740b68496a6756375b075b073)) = box12184_2_gram36_run32 := by decide +kernel

private theorem box12184_2_gram36_run : box12184_2_gram34_right.bind (run row12184Orientation.signs 46 0x64a3a64364b043a043106498a3b7b6a740b68496a6756375b075b073a05260526532403186b084b064b032a0431053b7b6a740b6b0a5a675b3756375a0756075b073a653a253b3a2a05260526532403164b032a05370a25053104310) = box12184_2_gram36_run32 :=
  run_from_eq row12184Orientation.signs 32 14 0x64a3a64364b043a043106498a3b7b6a740b68496a6756375b075b073a05260526532403186b084b064b032a0431053b7b6a740b6b0a5a675b3756375a0756075b073a653a253b3a2a05260526532403164b032a05370a25053104310 box12184_2_gram36_run0_eq (box12184_2_gram36_run32_eq)

def box12184_2_gram36 : Tree 12 := .close 46 0x64a3a64364b043a043106498a3b7b6a740b68496a6756375b075b073a05260526532403186b084b064b032a0431053b7b6a740b6b0a5a675b3756375a0756075b073a653a253b3a2a05260526532403164b032a05370a25053104310
private theorem box12184_2_gram36_checked : box12184_2_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box12184_2_gram36_run (by decide +kernel)

def box12184_2_gram34 : Tree 12 := .split 50 0x40316370431086b940b6b986b2a56375b073a253b3a2a05260526532403186b064b032a063705360431040b6b2a5b0a56375b073a253b3a2a0526052653264b032a06370b265a253a05260526532403132a06370a2505310a07560756052437151707130 0 5 (169431941933919) box12184_2_gram35 box12184_2_gram36
private theorem box12184_2_gram34_checked : box12184_2_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram32_right = true :=
  Tree.checkToFrom_split_eq box12184_2_gram34_run box12184_2_gram34_left_eq box12184_2_gram34_right_eq box12184_2_gram35_checked box12184_2_gram36_checked

def box12184_2_gram32 : Tree 12 := .split 4 0xb0a5a075a0525310 0 7 (135742263295922) box12184_2_gram33 box12184_2_gram34
private theorem box12184_2_gram32_checked : box12184_2_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box12184_2_gram32_run box12184_2_gram32_left_eq box12184_2_gram32_right_eq box12184_2_gram33_checked box12184_2_gram34_checked

private def box12184_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram31_right.bind (run row12184Orientation.signs 7 0xa052a250a0756075a05260525120))).map Grid.toRows)
private def box12184_2_gram37_run0 : Option (Grid 12) := box12184_2_gram37_run0Rows.map Grid.ofRows
private theorem box12184_2_gram37_run0_eq : (box12184_2_gram31_right.bind (run row12184Orientation.signs 7 0xa052a250a0756075a05260525120)) = box12184_2_gram37_run0 := by decide +kernel

private theorem box12184_2_gram37_run : box12184_2_gram31_right.bind (run row12184Orientation.signs 7 0xa052a250a0756075a05260525120) = box12184_2_gram37_run0 :=
  box12184_2_gram37_run0_eq

private def box12184_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram37_run0 0 0 0 7 (135742263295922) false).map Grid.toRows)
private def box12184_2_gram37_left : Option (Grid 12) := box12184_2_gram37_leftRows.map Grid.ofRows
private theorem box12184_2_gram37_left_eq : splitChild? row12184Orientation.signs box12184_2_gram37_run0 0 0 0 7 (135742263295922) false = box12184_2_gram37_left := by decide +kernel

private def box12184_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram37_run0 0 0 0 7 (135742263295922) true).map Grid.toRows)
private def box12184_2_gram37_right : Option (Grid 12) := box12184_2_gram37_rightRows.map Grid.ofRows
private theorem box12184_2_gram37_right_eq : splitChild? row12184Orientation.signs box12184_2_gram37_run0 0 0 0 7 (135742263295922) true = box12184_2_gram37_right := by decide +kernel

private def box12184_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram37_left.bind (run row12184Orientation.signs 7 0x6052657140316170613063707130))).map Grid.toRows)
private def box12184_2_gram38_run0 : Option (Grid 12) := box12184_2_gram38_run0Rows.map Grid.ofRows
private theorem box12184_2_gram38_run0_eq : (box12184_2_gram37_left.bind (run row12184Orientation.signs 7 0x6052657140316170613063707130)) = box12184_2_gram38_run0 := by decide +kernel

private theorem box12184_2_gram38_run : box12184_2_gram37_left.bind (run row12184Orientation.signs 7 0x6052657140316170613063707130) = box12184_2_gram38_run0 :=
  box12184_2_gram38_run0_eq

private def box12184_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram38_run0 0 0 0 5 (193074774550847) false).map Grid.toRows)
private def box12184_2_gram38_left : Option (Grid 12) := box12184_2_gram38_leftRows.map Grid.ofRows
private theorem box12184_2_gram38_left_eq : splitChild? row12184Orientation.signs box12184_2_gram38_run0 0 0 0 5 (193074774550847) false = box12184_2_gram38_left := by decide +kernel

private def box12184_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram38_run0 0 0 0 5 (193074774550847) true).map Grid.toRows)
private def box12184_2_gram38_right : Option (Grid 12) := box12184_2_gram38_rightRows.map Grid.ofRows
private theorem box12184_2_gram38_right_eq : splitChild? row12184Orientation.signs box12184_2_gram38_run0 0 0 0 5 (193074774550847) true = box12184_2_gram38_right := by decide +kernel

private def box12184_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram38_left.bind (run row12184Orientation.signs 32 0xb460b6406498849660b46052653240b186b084b064b086b940b6b9866375b075b1838173b07380736052653240b187b086b032a0b3a5b1a5b0a5a375b175a175b075a075537032705170a25072505310))).map Grid.toRows)
private def box12184_2_gram39_run0 : Option (Grid 12) := box12184_2_gram39_run0Rows.map Grid.ofRows
private theorem box12184_2_gram39_run0_eq : (box12184_2_gram38_left.bind (run row12184Orientation.signs 32 0xb460b6406498849660b46052653240b186b084b064b086b940b6b9866375b075b1838173b07380736052653240b187b086b032a0b3a5b1a5b0a5a375b175a175b075a075537032705170a25072505310)) = box12184_2_gram39_run0 := by decide +kernel

private def box12184_2_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram39_run0.bind (run row12184Orientation.signs 8 0xb460b6406498849660b46052653240b1))).map Grid.toRows)
private def box12184_2_gram39_run32 : Option (Grid 12) := box12184_2_gram39_run32Rows.map Grid.ofRows
private theorem box12184_2_gram39_run32_eq : (box12184_2_gram39_run0.bind (run row12184Orientation.signs 8 0xb460b6406498849660b46052653240b1)) = box12184_2_gram39_run32 := by decide +kernel

private theorem box12184_2_gram39_run : box12184_2_gram38_left.bind (run row12184Orientation.signs 40 0xb460b6406498849660b46052653240b186b084b064b086b940b6b9866375b075b1838173b07380736052653240b187b086b032a0b3a5b1a5b0a5a375b175a175b075a075537032705170a25072505310) = box12184_2_gram39_run32 :=
  run_from_eq row12184Orientation.signs 32 8 0xb460b6406498849660b46052653240b186b084b064b086b940b6b9866375b075b1838173b07380736052653240b187b086b032a0b3a5b1a5b0a5a375b175a175b075a075537032705170a25072505310 box12184_2_gram39_run0_eq (box12184_2_gram39_run32_eq)

def box12184_2_gram39 : Tree 12 := .close 40 0xb460b6406498849660b46052653240b186b084b064b086b940b6b9866375b075b1838173b07380736052653240b187b086b032a0b3a5b1a5b0a5a375b175a175b075a075537032705170a25072505310
private theorem box12184_2_gram39_checked : box12184_2_gram39.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box12184_2_gram39_run (by decide +kernel)

private def box12184_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram38_right.bind (run row12184Orientation.signs 32 0x51b7517661b4b16464b0617065206498849686946071403186b084b064b04310b6a740b68496a67561b461a4b1a2605265324031a6b086b064b032a0637061702170a130431072ba86b940b6b986b176b2a5b075a05260526532403186b064b0b2a032a063706170a250431040b6b0a5a05260526532403164b032a06370a2505310431040b6b0a5b1756175b075a0756075a05260526570a2505120))).map Grid.toRows)
private def box12184_2_gram40_run0 : Option (Grid 12) := box12184_2_gram40_run0Rows.map Grid.ofRows
private theorem box12184_2_gram40_run0_eq : (box12184_2_gram38_right.bind (run row12184Orientation.signs 32 0x51b7517661b4b16464b0617065206498849686946071403186b084b064b04310b6a740b68496a67561b461a4b1a2605265324031a6b086b064b032a0637061702170a130431072ba86b940b6b986b176b2a5b075a05260526532403186b064b0b2a032a063706170a250431040b6b0a5a05260526532403164b032a06370a2505310431040b6b0a5b1756175b075a0756075a05260526570a2505120)) = box12184_2_gram40_run0 := by decide +kernel

private def box12184_2_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram40_run0.bind (run row12184Orientation.signs 32 0x51b7517661b4b16464b0617065206498849686946071403186b084b064b04310b6a740b68496a67561b461a4b1a2605265324031a6b086b064b032a0637061702170a130431072ba86b940b6b986b176b2a5b075a052605265324031))).map Grid.toRows)
private def box12184_2_gram40_run32 : Option (Grid 12) := box12184_2_gram40_run32Rows.map Grid.ofRows
private theorem box12184_2_gram40_run32_eq : (box12184_2_gram40_run0.bind (run row12184Orientation.signs 32 0x51b7517661b4b16464b0617065206498849686946071403186b084b064b04310b6a740b68496a67561b461a4b1a2605265324031a6b086b064b032a0637061702170a130431072ba86b940b6b986b176b2a5b075a052605265324031)) = box12184_2_gram40_run32 := by decide +kernel

private def box12184_2_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram40_run32.bind (run row12184Orientation.signs 14 0x51b7517661b4b16464b0617065206498849686946071403186b084b0))).map Grid.toRows)
private def box12184_2_gram40_run64 : Option (Grid 12) := box12184_2_gram40_run64Rows.map Grid.ofRows
private theorem box12184_2_gram40_run64_eq : (box12184_2_gram40_run32.bind (run row12184Orientation.signs 14 0x51b7517661b4b16464b0617065206498849686946071403186b084b0)) = box12184_2_gram40_run64 := by decide +kernel

private theorem box12184_2_gram40_run : box12184_2_gram38_right.bind (run row12184Orientation.signs 78 0x51b7517661b4b16464b0617065206498849686946071403186b084b064b04310b6a740b68496a67561b461a4b1a2605265324031a6b086b064b032a0637061702170a130431072ba86b940b6b986b176b2a5b075a05260526532403186b064b0b2a032a063706170a250431040b6b0a5a05260526532403164b032a06370a2505310431040b6b0a5b1756175b075a0756075a05260526570a2505120) = box12184_2_gram40_run64 :=
  run_from_eq row12184Orientation.signs 32 46 0x51b7517661b4b16464b0617065206498849686946071403186b084b064b04310b6a740b68496a67561b461a4b1a2605265324031a6b086b064b032a0637061702170a130431072ba86b940b6b986b176b2a5b075a05260526532403186b064b0b2a032a063706170a250431040b6b0a5a05260526532403164b032a06370a2505310431040b6b0a5b1756175b075a0756075a05260526570a2505120 box12184_2_gram40_run0_eq (run_from_eq row12184Orientation.signs 32 14 0x51b7517661b4b16464b0617065206498849686946071403186b084b064b04310b6a740b68496a67561b461a4b1a2605265324031a6b086b064b032a0637061702170a130431072ba86b940b6b986b176b2a5b075a052605265324031 box12184_2_gram40_run32_eq (box12184_2_gram40_run64_eq))

def box12184_2_gram40 : Tree 12 := .close 78 0x51b7517661b4b16464b0617065206498849686946071403186b084b064b04310b6a740b68496a67561b461a4b1a2605265324031a6b086b064b032a0637061702170a130431072ba86b940b6b986b176b2a5b075a05260526532403186b064b0b2a032a063706170a250431040b6b0a5a05260526532403164b032a06370a2505310431040b6b0a5b1756175b075a0756075a05260526570a2505120
private theorem box12184_2_gram40_checked : box12184_2_gram40.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box12184_2_gram40_run (by decide +kernel)

def box12184_2_gram38 : Tree 12 := .split 7 0x6052657140316170613063707130 0 5 (193074774550847) box12184_2_gram39 box12184_2_gram40
private theorem box12184_2_gram38_checked : box12184_2_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box12184_2_gram38_run box12184_2_gram38_left_eq box12184_2_gram38_right_eq box12184_2_gram39_checked box12184_2_gram40_checked

private def box12184_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram37_right.bind (run row12184Orientation.signs 32 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986a2b5b2a5a675b0a2a052605265326071403186b064b0b2a032a063704310b6a740b6a2b5b2a5a67561b4b0a2a052605265326071403164b0431053b7b6a740b6b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403164b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a052605265324031a6b064b0b2a032a0637061706130431040b6a2b5b2a5b0a5a052605265324031b2a032a06370a2505310b0a5b1756175b075a0756075a0526052437165705170a2507130))).map Grid.toRows)
private def box12184_2_gram41_run0 : Option (Grid 12) := box12184_2_gram41_run0Rows.map Grid.ofRows
private theorem box12184_2_gram41_run0_eq : (box12184_2_gram37_right.bind (run row12184Orientation.signs 32 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986a2b5b2a5a675b0a2a052605265326071403186b064b0b2a032a063704310b6a740b6a2b5b2a5a67561b4b0a2a052605265326071403164b0431053b7b6a740b6b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403164b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a052605265324031a6b064b0b2a032a0637061706130431040b6a2b5b2a5b0a5a052605265324031b2a032a06370a2505310b0a5b1756175b075a0756075a0526052437165705170a2507130)) = box12184_2_gram41_run0 := by decide +kernel

private def box12184_2_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram41_run0.bind (run row12184Orientation.signs 32 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986a2b5b2a5a675b0a2a052605265326071403186b064b0b2a032a063704310b6a740b6a2b5b2a5a67561b4b0a2a052605265326071403164b0431053b7b6a740b6b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403164b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a052605265324031a6b064b0))).map Grid.toRows)
private def box12184_2_gram41_run32 : Option (Grid 12) := box12184_2_gram41_run32Rows.map Grid.ofRows
private theorem box12184_2_gram41_run32_eq : (box12184_2_gram41_run0.bind (run row12184Orientation.signs 32 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986a2b5b2a5a675b0a2a052605265326071403186b064b0b2a032a063704310b6a740b6a2b5b2a5a67561b4b0a2a052605265326071403164b0431053b7b6a740b6b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403164b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a052605265324031a6b064b0)) = box12184_2_gram41_run32 := by decide +kernel

private def box12184_2_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram41_run32.bind (run row12184Orientation.signs 32 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986a2b5b2a5a675b0a2a052605265326071403186b064b0b2a032a063704310b6a740b6a2b5b2a5a67561b4b0a2a052605265326071403164b0431053b7b6a740b6))).map Grid.toRows)
private def box12184_2_gram41_run64 : Option (Grid 12) := box12184_2_gram41_run64Rows.map Grid.ofRows
private theorem box12184_2_gram41_run64_eq : (box12184_2_gram41_run32.bind (run row12184Orientation.signs 32 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986a2b5b2a5a675b0a2a052605265326071403186b064b0b2a032a063704310b6a740b6a2b5b2a5a67561b4b0a2a052605265326071403164b0431053b7b6a740b6)) = box12184_2_gram41_run64 := by decide +kernel

private def box12184_2_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram41_run64.bind (run row12184Orientation.signs 32 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986))).map Grid.toRows)
private def box12184_2_gram41_run96 : Option (Grid 12) := box12184_2_gram41_run96Rows.map Grid.ofRows
private theorem box12184_2_gram41_run96_eq : (box12184_2_gram41_run64.bind (run row12184Orientation.signs 32 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986)) = box12184_2_gram41_run96 := by decide +kernel

private def box12184_2_gram41_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram41_run96.bind (run row12184Orientation.signs 5 0x643063106498849660b4))).map Grid.toRows)
private def box12184_2_gram41_run128 : Option (Grid 12) := box12184_2_gram41_run128Rows.map Grid.ofRows
private theorem box12184_2_gram41_run128_eq : (box12184_2_gram41_run96.bind (run row12184Orientation.signs 5 0x643063106498849660b4)) = box12184_2_gram41_run128 := by decide +kernel

private theorem box12184_2_gram41_run : box12184_2_gram37_right.bind (run row12184Orientation.signs 133 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986a2b5b2a5a675b0a2a052605265326071403186b064b0b2a032a063704310b6a740b6a2b5b2a5a67561b4b0a2a052605265326071403164b0431053b7b6a740b6b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403164b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a052605265324031a6b064b0b2a032a0637061706130431040b6a2b5b2a5b0a5a052605265324031b2a032a06370a2505310b0a5b1756175b075a0756075a0526052437165705170a2507130) = box12184_2_gram41_run128 :=
  run_from_eq row12184Orientation.signs 32 101 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986a2b5b2a5a675b0a2a052605265326071403186b064b0b2a032a063704310b6a740b6a2b5b2a5a67561b4b0a2a052605265326071403164b0431053b7b6a740b6b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403164b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a052605265324031a6b064b0b2a032a0637061706130431040b6a2b5b2a5b0a5a052605265324031b2a032a06370a2505310b0a5b1756175b075a0756075a0526052437165705170a2507130 box12184_2_gram41_run0_eq (run_from_eq row12184Orientation.signs 32 69 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986a2b5b2a5a675b0a2a052605265326071403186b064b0b2a032a063704310b6a740b6a2b5b2a5a67561b4b0a2a052605265326071403164b0431053b7b6a740b6b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403164b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a052605265324031a6b064b0 box12184_2_gram41_run32_eq (run_from_eq row12184Orientation.signs 32 37 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986a2b5b2a5a675b0a2a052605265326071403186b064b0b2a032a063704310b6a740b6a2b5b2a5a67561b4b0a2a052605265326071403164b0431053b7b6a740b6 box12184_2_gram41_run64_eq (run_from_eq row12184Orientation.signs 32 5 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986 box12184_2_gram41_run96_eq (box12184_2_gram41_run128_eq))))

def box12184_2_gram41 : Tree 12 := .close 133 0x643063106498849660b461a486946052403186b064b084a043a0a140a130652043106498b6a740b68496a67540a3b0a2a0526052403186b064b084a043a06520431086b9b6a740b6b986a2b5b2a5a675b0a2a052605265326071403186b064b0b2a032a063704310b6a740b6a2b5b2a5a67561b4b0a2a052605265326071403164b0431053b7b6a740b6b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403164b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a052605265324031a6b064b0b2a032a0637061706130431040b6a2b5b2a5b0a5a052605265324031b2a032a06370a2505310b0a5b1756175b075a0756075a0526052437165705170a2507130
private theorem box12184_2_gram41_checked : box12184_2_gram41.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram37_right = true :=
  Tree.checkToFrom_close_eq box12184_2_gram41_run (by decide +kernel)

def box12184_2_gram37 : Tree 12 := .split 7 0xa052a250a0756075a05260525120 0 7 (135742263295922) box12184_2_gram38 box12184_2_gram41
private theorem box12184_2_gram37_checked : box12184_2_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram31_right = true :=
  Tree.checkToFrom_split_eq box12184_2_gram37_run box12184_2_gram37_left_eq box12184_2_gram37_right_eq box12184_2_gram38_checked box12184_2_gram41_checked

def box12184_2_gram31 : Tree 12 := .split 0 0x0 0 5 (181253358242383) box12184_2_gram32 box12184_2_gram37
private theorem box12184_2_gram31_checked : box12184_2_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box12184_2_gram31_run box12184_2_gram31_left_eq box12184_2_gram31_right_eq box12184_2_gram32_checked box12184_2_gram37_checked

private def box12184_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram30_right.bind (run row12184Orientation.signs 7 0xa0526052652060526075a0735170))).map Grid.toRows)
private def box12184_2_gram42_run0 : Option (Grid 12) := box12184_2_gram42_run0Rows.map Grid.ofRows
private theorem box12184_2_gram42_run0_eq : (box12184_2_gram30_right.bind (run row12184Orientation.signs 7 0xa0526052652060526075a0735170)) = box12184_2_gram42_run0 := by decide +kernel

private theorem box12184_2_gram42_run : box12184_2_gram30_right.bind (run row12184Orientation.signs 7 0xa0526052652060526075a0735170) = box12184_2_gram42_run0 :=
  box12184_2_gram42_run0_eq

private def box12184_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram42_run0 0 0 0 5 (181253358242383) false).map Grid.toRows)
private def box12184_2_gram42_left : Option (Grid 12) := box12184_2_gram42_leftRows.map Grid.ofRows
private theorem box12184_2_gram42_left_eq : splitChild? row12184Orientation.signs box12184_2_gram42_run0 0 0 0 5 (181253358242383) false = box12184_2_gram42_left := by decide +kernel

private def box12184_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram42_run0 0 0 0 5 (181253358242383) true).map Grid.toRows)
private def box12184_2_gram42_right : Option (Grid 12) := box12184_2_gram42_rightRows.map Grid.ofRows
private theorem box12184_2_gram42_right_eq : splitChild? row12184Orientation.signs box12184_2_gram42_run0 0 0 0 5 (181253358242383) true = box12184_2_gram42_right := by decide +kernel

private def box12184_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram42_left.bind (run row12184Orientation.signs 32 0x51909130931093b895b690b6b37591a490a4a052605265325132403143a0b980a980536021304310b6a790b640b6b0a5a675637590a4a2539062a0526052653240a164b032a0b980a9805360a13092b8b6a7b986b0a5a675637580a3a2539062a0526052653240a1904186b082a032a05360a13086b992b8a3b753b7b6a7b986b2a5b0a5a675b375637591a480a3a253b3a2a0526052653240a186b082a032a05360a250a130a6b5b0a56375a075a0526052a25065205310))).map Grid.toRows)
private def box12184_2_gram43_run0 : Option (Grid 12) := box12184_2_gram43_run0Rows.map Grid.ofRows
private theorem box12184_2_gram43_run0_eq : (box12184_2_gram42_left.bind (run row12184Orientation.signs 32 0x51909130931093b895b690b6b37591a490a4a052605265325132403143a0b980a980536021304310b6a790b640b6b0a5a675637590a4a2539062a0526052653240a164b032a0b980a9805360a13092b8b6a7b986b0a5a675637580a3a2539062a0526052653240a1904186b082a032a05360a13086b992b8a3b753b7b6a7b986b2a5b0a5a675b375637591a480a3a253b3a2a0526052653240a186b082a032a05360a250a130a6b5b0a56375a075a0526052a25065205310)) = box12184_2_gram43_run0 := by decide +kernel

private def box12184_2_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram43_run0.bind (run row12184Orientation.signs 32 0x51909130931093b895b690b6b37591a490a4a052605265325132403143a0b980a980536021304310b6a790b640b6b0a5a675637590a4a2539062a0526052653240a164b032a0b980a9805360a13092b8b6a7b986b0a5a675637580a3a2539062a0526052653240a1904186b082a032a05360a13086b992b8))).map Grid.toRows)
private def box12184_2_gram43_run32 : Option (Grid 12) := box12184_2_gram43_run32Rows.map Grid.ofRows
private theorem box12184_2_gram43_run32_eq : (box12184_2_gram43_run0.bind (run row12184Orientation.signs 32 0x51909130931093b895b690b6b37591a490a4a052605265325132403143a0b980a980536021304310b6a790b640b6b0a5a675637590a4a2539062a0526052653240a164b032a0b980a9805360a13092b8b6a7b986b0a5a675637580a3a2539062a0526052653240a1904186b082a032a05360a13086b992b8)) = box12184_2_gram43_run32 := by decide +kernel

private def box12184_2_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram43_run32.bind (run row12184Orientation.signs 28 0x51909130931093b895b690b6b37591a490a4a052605265325132403143a0b980a980536021304310b6a790b640b6b0a5a675637590a4a253))).map Grid.toRows)
private def box12184_2_gram43_run64 : Option (Grid 12) := box12184_2_gram43_run64Rows.map Grid.ofRows
private theorem box12184_2_gram43_run64_eq : (box12184_2_gram43_run32.bind (run row12184Orientation.signs 28 0x51909130931093b895b690b6b37591a490a4a052605265325132403143a0b980a980536021304310b6a790b640b6b0a5a675637590a4a253)) = box12184_2_gram43_run64 := by decide +kernel

private theorem box12184_2_gram43_run : box12184_2_gram42_left.bind (run row12184Orientation.signs 92 0x51909130931093b895b690b6b37591a490a4a052605265325132403143a0b980a980536021304310b6a790b640b6b0a5a675637590a4a2539062a0526052653240a164b032a0b980a9805360a13092b8b6a7b986b0a5a675637580a3a2539062a0526052653240a1904186b082a032a05360a13086b992b8a3b753b7b6a7b986b2a5b0a5a675b375637591a480a3a253b3a2a0526052653240a186b082a032a05360a250a130a6b5b0a56375a075a0526052a25065205310) = box12184_2_gram43_run64 :=
  run_from_eq row12184Orientation.signs 32 60 0x51909130931093b895b690b6b37591a490a4a052605265325132403143a0b980a980536021304310b6a790b640b6b0a5a675637590a4a2539062a0526052653240a164b032a0b980a9805360a13092b8b6a7b986b0a5a675637580a3a2539062a0526052653240a1904186b082a032a05360a13086b992b8a3b753b7b6a7b986b2a5b0a5a675b375637591a480a3a253b3a2a0526052653240a186b082a032a05360a250a130a6b5b0a56375a075a0526052a25065205310 box12184_2_gram43_run0_eq (run_from_eq row12184Orientation.signs 32 28 0x51909130931093b895b690b6b37591a490a4a052605265325132403143a0b980a980536021304310b6a790b640b6b0a5a675637590a4a2539062a0526052653240a164b032a0b980a9805360a13092b8b6a7b986b0a5a675637580a3a2539062a0526052653240a1904186b082a032a05360a13086b992b8 box12184_2_gram43_run32_eq (box12184_2_gram43_run64_eq))

def box12184_2_gram43 : Tree 12 := .close 92 0x51909130931093b895b690b6b37591a490a4a052605265325132403143a0b980a980536021304310b6a790b640b6b0a5a675637590a4a2539062a0526052653240a164b032a0b980a9805360a13092b8b6a7b986b0a5a675637580a3a2539062a0526052653240a1904186b082a032a05360a13086b992b8a3b753b7b6a7b986b2a5b0a5a675b375637591a480a3a253b3a2a0526052653240a186b082a032a05360a250a130a6b5b0a56375a075a0526052a25065205310
private theorem box12184_2_gram43_checked : box12184_2_gram43.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box12184_2_gram43_run (by decide +kernel)

private def box12184_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram42_right.bind (run row12184Orientation.signs 8 0xa041a13040b6b075a075a05260526570))).map Grid.toRows)
private def box12184_2_gram44_run0 : Option (Grid 12) := box12184_2_gram44_run0Rows.map Grid.ofRows
private theorem box12184_2_gram44_run0_eq : (box12184_2_gram42_right.bind (run row12184Orientation.signs 8 0xa041a13040b6b075a075a05260526570)) = box12184_2_gram44_run0 := by decide +kernel

private theorem box12184_2_gram44_run : box12184_2_gram42_right.bind (run row12184Orientation.signs 8 0xa041a13040b6b075a075a05260526570) = box12184_2_gram44_run0 :=
  box12184_2_gram44_run0_eq

def box12184_2_gram44 : Tree 12 := .close 8 0xa041a13040b6b075a075a05260526570
private theorem box12184_2_gram44_checked : box12184_2_gram44.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box12184_2_gram44_run (by decide +kernel)

def box12184_2_gram42 : Tree 12 := .split 7 0xa0526052652060526075a0735170 0 5 (181253358242383) box12184_2_gram43 box12184_2_gram44
private theorem box12184_2_gram42_checked : box12184_2_gram42.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box12184_2_gram42_run box12184_2_gram42_left_eq box12184_2_gram42_right_eq box12184_2_gram43_checked box12184_2_gram44_checked

def box12184_2_gram30 : Tree 12 := .split 1 0x5120 0 7 (158793572483719) box12184_2_gram31 box12184_2_gram42
theorem box12184_2_gram30_checked : box12184_2_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box12184_2_gram30_run box12184_2_gram30_left_eq box12184_2_gram30_right_eq box12184_2_gram31_checked box12184_2_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
