module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box03.Bounds

/-! # Gram checks for row 12184 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram22_right.bind (run row12184Orientation.signs 2 0x61755120))).map Grid.toRows)
private def box12184_3_gram36_run0 : Option (Grid 12) := box12184_3_gram36_run0Rows.map Grid.ofRows
private theorem box12184_3_gram36_run0_eq : (box12184_3_gram22_right.bind (run row12184Orientation.signs 2 0x61755120)) = box12184_3_gram36_run0 := by decide +kernel

private theorem box12184_3_gram36_run : box12184_3_gram22_right.bind (run row12184Orientation.signs 2 0x61755120) = box12184_3_gram36_run0 :=
  box12184_3_gram36_run0_eq

private def box12184_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram36_run0 0 0 0 7 (159321850168625) false).map Grid.toRows)
private def box12184_3_gram36_left : Option (Grid 12) := box12184_3_gram36_leftRows.map Grid.ofRows
private theorem box12184_3_gram36_left_eq : splitChild? row12184Orientation.signs box12184_3_gram36_run0 0 0 0 7 (159321850168625) false = box12184_3_gram36_left := by decide +kernel

private def box12184_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram36_run0 0 0 0 7 (159321850168625) true).map Grid.toRows)
private def box12184_3_gram36_right : Option (Grid 12) := box12184_3_gram36_rightRows.map Grid.ofRows
private theorem box12184_3_gram36_right_eq : splitChild? row12184Orientation.signs box12184_3_gram36_run0 0 0 0 7 (159321850168625) true = box12184_3_gram36_right := by decide +kernel

private def box12184_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram36_left.bind (run row12184Orientation.signs 3 0x403143717130))).map Grid.toRows)
private def box12184_3_gram37_run0 : Option (Grid 12) := box12184_3_gram37_run0Rows.map Grid.ofRows
private theorem box12184_3_gram37_run0_eq : (box12184_3_gram36_left.bind (run row12184Orientation.signs 3 0x403143717130)) = box12184_3_gram37_run0 := by decide +kernel

private theorem box12184_3_gram37_run : box12184_3_gram36_left.bind (run row12184Orientation.signs 3 0x403143717130) = box12184_3_gram37_run0 :=
  box12184_3_gram37_run0_eq

private def box12184_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram37_run0 0 0 0 5 (181710956565044) false).map Grid.toRows)
private def box12184_3_gram37_left : Option (Grid 12) := box12184_3_gram37_leftRows.map Grid.ofRows
private theorem box12184_3_gram37_left_eq : splitChild? row12184Orientation.signs box12184_3_gram37_run0 0 0 0 5 (181710956565044) false = box12184_3_gram37_left := by decide +kernel

private def box12184_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram37_run0 0 0 0 5 (181710956565044) true).map Grid.toRows)
private def box12184_3_gram37_right : Option (Grid 12) := box12184_3_gram37_rightRows.map Grid.ofRows
private theorem box12184_3_gram37_right_eq : splitChild? row12184Orientation.signs box12184_3_gram37_run0 0 0 0 5 (181710956565044) true = box12184_3_gram37_right := by decide +kernel

private def box12184_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram37_left.bind (run row12184Orientation.signs 4 0xb0a5a075a0525310))).map Grid.toRows)
private def box12184_3_gram38_run0 : Option (Grid 12) := box12184_3_gram38_run0Rows.map Grid.ofRows
private theorem box12184_3_gram38_run0_eq : (box12184_3_gram37_left.bind (run row12184Orientation.signs 4 0xb0a5a075a0525310)) = box12184_3_gram38_run0 := by decide +kernel

private theorem box12184_3_gram38_run : box12184_3_gram37_left.bind (run row12184Orientation.signs 4 0xb0a5a075a0525310) = box12184_3_gram38_run0 :=
  box12184_3_gram38_run0_eq

private def box12184_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram38_run0 0 0 0 7 (136349961869815) false).map Grid.toRows)
private def box12184_3_gram38_left : Option (Grid 12) := box12184_3_gram38_leftRows.map Grid.ofRows
private theorem box12184_3_gram38_left_eq : splitChild? row12184Orientation.signs box12184_3_gram38_run0 0 0 0 7 (136349961869815) false = box12184_3_gram38_left := by decide +kernel

private def box12184_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram38_run0 0 0 0 7 (136349961869815) true).map Grid.toRows)
private def box12184_3_gram38_right : Option (Grid 12) := box12184_3_gram38_rightRows.map Grid.ofRows
private theorem box12184_3_gram38_right_eq : splitChild? row12184Orientation.signs box12184_3_gram38_run0 0 0 0 7 (136349961869815) true = box12184_3_gram38_right := by decide +kernel

private def box12184_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram38_left.bind (run row12184Orientation.signs 32 0x7520721072ba217661b461a4b183a25364b17251a6b064b061b0a1b751b7a675b375b175b1838173b0736052653287b0637032703210b3a7b3a5a375b07561526052725153705170217072507130))).map Grid.toRows)
private def box12184_3_gram39_run0 : Option (Grid 12) := box12184_3_gram39_run0Rows.map Grid.ofRows
private theorem box12184_3_gram39_run0_eq : (box12184_3_gram38_left.bind (run row12184Orientation.signs 32 0x7520721072ba217661b461a4b183a25364b17251a6b064b061b0a1b751b7a675b375b175b1838173b0736052653287b0637032703210b3a7b3a5a375b07561526052725153705170217072507130)) = box12184_3_gram39_run0 := by decide +kernel

private def box12184_3_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram39_run0.bind (run row12184Orientation.signs 7 0x7520721072ba217661b461a4b183))).map Grid.toRows)
private def box12184_3_gram39_run32 : Option (Grid 12) := box12184_3_gram39_run32Rows.map Grid.ofRows
private theorem box12184_3_gram39_run32_eq : (box12184_3_gram39_run0.bind (run row12184Orientation.signs 7 0x7520721072ba217661b461a4b183)) = box12184_3_gram39_run32 := by decide +kernel

private theorem box12184_3_gram39_run : box12184_3_gram38_left.bind (run row12184Orientation.signs 39 0x7520721072ba217661b461a4b183a25364b17251a6b064b061b0a1b751b7a675b375b175b1838173b0736052653287b0637032703210b3a7b3a5a375b07561526052725153705170217072507130) = box12184_3_gram39_run32 :=
  run_from_eq row12184Orientation.signs 32 7 0x7520721072ba217661b461a4b183a25364b17251a6b064b061b0a1b751b7a675b375b175b1838173b0736052653287b0637032703210b3a7b3a5a375b07561526052725153705170217072507130 box12184_3_gram39_run0_eq (box12184_3_gram39_run32_eq)

def box12184_3_gram39 : Tree 12 := .close 39 0x7520721072ba217661b461a4b183a25364b17251a6b064b061b0a1b751b7a675b375b175b1838173b0736052653287b0637032703210b3a7b3a5a375b07561526052725153705170217072507130
private theorem box12184_3_gram39_checked : box12184_3_gram39.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram39_run (by decide +kernel)

private def box12184_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram38_right.bind (run row12184Orientation.signs 32 0x86b9b986b2a586b940b6b986b073a253b3a2a05260526532403186b064b032a063705360431040b6b2a5b0a56375b073a253b3a2a0526052653264b032a06370a253a05260526532403132a06370a2505310b0a5b075a07560756052437151707130))).map Grid.toRows)
private def box12184_3_gram40_run0 : Option (Grid 12) := box12184_3_gram40_run0Rows.map Grid.ofRows
private theorem box12184_3_gram40_run0_eq : (box12184_3_gram38_right.bind (run row12184Orientation.signs 32 0x86b9b986b2a586b940b6b986b073a253b3a2a05260526532403186b064b032a063705360431040b6b2a5b0a56375b073a253b3a2a0526052653264b032a06370a253a05260526532403132a06370a2505310b0a5b075a07560756052437151707130)) = box12184_3_gram40_run0 := by decide +kernel

private def box12184_3_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram40_run0.bind (run row12184Orientation.signs 17 0x86b9b986b2a586b940b6b986b073a253b3a2a05260526532403186b064b032a06370))).map Grid.toRows)
private def box12184_3_gram40_run32 : Option (Grid 12) := box12184_3_gram40_run32Rows.map Grid.ofRows
private theorem box12184_3_gram40_run32_eq : (box12184_3_gram40_run0.bind (run row12184Orientation.signs 17 0x86b9b986b2a586b940b6b986b073a253b3a2a05260526532403186b064b032a06370)) = box12184_3_gram40_run32 := by decide +kernel

private theorem box12184_3_gram40_run : box12184_3_gram38_right.bind (run row12184Orientation.signs 49 0x86b9b986b2a586b940b6b986b073a253b3a2a05260526532403186b064b032a063705360431040b6b2a5b0a56375b073a253b3a2a0526052653264b032a06370a253a05260526532403132a06370a2505310b0a5b075a07560756052437151707130) = box12184_3_gram40_run32 :=
  run_from_eq row12184Orientation.signs 32 17 0x86b9b986b2a586b940b6b986b073a253b3a2a05260526532403186b064b032a063705360431040b6b2a5b0a56375b073a253b3a2a0526052653264b032a06370a253a05260526532403132a06370a2505310b0a5b075a07560756052437151707130 box12184_3_gram40_run0_eq (box12184_3_gram40_run32_eq)

private def box12184_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram40_run32 0 0 0 5 (169933621464444) false).map Grid.toRows)
private def box12184_3_gram40_left : Option (Grid 12) := box12184_3_gram40_leftRows.map Grid.ofRows
private theorem box12184_3_gram40_left_eq : splitChild? row12184Orientation.signs box12184_3_gram40_run32 0 0 0 5 (169933621464444) false = box12184_3_gram40_left := by decide +kernel

private def box12184_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram40_run32 0 0 0 5 (169933621464444) true).map Grid.toRows)
private def box12184_3_gram40_right : Option (Grid 12) := box12184_3_gram40_rightRows.map Grid.ofRows
private theorem box12184_3_gram40_right_eq : splitChild? row12184Orientation.signs box12184_3_gram40_run32 0 0 0 5 (169933621464444) true = box12184_3_gram40_right := by decide +kernel

private def box12184_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram40_left.bind (run row12184Orientation.signs 32 0xb6416498b6a78496a675b175617561b461a4b183a18381736532513287b086b084b064b032a05170217053b7b6a787a5b0a5a675b375a3756375a07585a35173b073a653a2537253b3a2605265325370a250))).map Grid.toRows)
private def box12184_3_gram41_run0 : Option (Grid 12) := box12184_3_gram41_run0Rows.map Grid.ofRows
private theorem box12184_3_gram41_run0_eq : (box12184_3_gram40_left.bind (run row12184Orientation.signs 32 0xb6416498b6a78496a675b175617561b461a4b183a18381736532513287b086b084b064b032a05170217053b7b6a787a5b0a5a675b375a3756375a07585a35173b073a653a2537253b3a2605265325370a250)) = box12184_3_gram41_run0 := by decide +kernel

private def box12184_3_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram41_run0.bind (run row12184Orientation.signs 9 0xb6416498b6a78496a675b175617561b461a4))).map Grid.toRows)
private def box12184_3_gram41_run32 : Option (Grid 12) := box12184_3_gram41_run32Rows.map Grid.ofRows
private theorem box12184_3_gram41_run32_eq : (box12184_3_gram41_run0.bind (run row12184Orientation.signs 9 0xb6416498b6a78496a675b175617561b461a4)) = box12184_3_gram41_run32 := by decide +kernel

private theorem box12184_3_gram41_run : box12184_3_gram40_left.bind (run row12184Orientation.signs 41 0xb6416498b6a78496a675b175617561b461a4b183a18381736532513287b086b084b064b032a05170217053b7b6a787a5b0a5a675b375a3756375a07585a35173b073a653a2537253b3a2605265325370a250) = box12184_3_gram41_run32 :=
  run_from_eq row12184Orientation.signs 32 9 0xb6416498b6a78496a675b175617561b461a4b183a18381736532513287b086b084b064b032a05170217053b7b6a787a5b0a5a675b375a3756375a07585a35173b073a653a2537253b3a2605265325370a250 box12184_3_gram41_run0_eq (box12184_3_gram41_run32_eq)

def box12184_3_gram41 : Tree 12 := .close 41 0xb6416498b6a78496a675b175617561b461a4b183a18381736532513287b086b084b064b032a05170217053b7b6a787a5b0a5a675b375a3756375a07585a35173b073a653a2537253b3a2605265325370a250
private theorem box12184_3_gram41_checked : box12184_3_gram41.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram41_run (by decide +kernel)

private def box12184_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram40_right.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a675b07360526532403186b084b064b032a0431086b953b7b6a740b6b986b675a675b3756375b075b073a653a253b3a2a05260526532403186b064b032a063705370a2505310431040b6b2a5b0a56375a0756075b073b3a2a05260526532403164b032a05170a25053104310))).map Grid.toRows)
private def box12184_3_gram42_run0 : Option (Grid 12) := box12184_3_gram42_run0Rows.map Grid.ofRows
private theorem box12184_3_gram42_run0_eq : (box12184_3_gram40_right.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a675b07360526532403186b084b064b032a0431086b953b7b6a740b6b986b675a675b3756375b075b073a653a253b3a2a05260526532403186b064b032a063705370a2505310431040b6b2a5b0a56375a0756075b073b3a2a05260526532403164b032a05170a25053104310)) = box12184_3_gram42_run0 := by decide +kernel

private def box12184_3_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram42_run0.bind (run row12184Orientation.signs 26 0xb6406498b6a78496a675b07360526532403186b084b064b032a0431086b953b7b6a740b6b986b675a675b3756375b075b073a653))).map Grid.toRows)
private def box12184_3_gram42_run32 : Option (Grid 12) := box12184_3_gram42_run32Rows.map Grid.ofRows
private theorem box12184_3_gram42_run32_eq : (box12184_3_gram42_run0.bind (run row12184Orientation.signs 26 0xb6406498b6a78496a675b07360526532403186b084b064b032a0431086b953b7b6a740b6b986b675a675b3756375b075b073a653)) = box12184_3_gram42_run32 := by decide +kernel

private theorem box12184_3_gram42_run : box12184_3_gram40_right.bind (run row12184Orientation.signs 58 0xb6406498b6a78496a675b07360526532403186b084b064b032a0431086b953b7b6a740b6b986b675a675b3756375b075b073a653a253b3a2a05260526532403186b064b032a063705370a2505310431040b6b2a5b0a56375a0756075b073b3a2a05260526532403164b032a05170a25053104310) = box12184_3_gram42_run32 :=
  run_from_eq row12184Orientation.signs 32 26 0xb6406498b6a78496a675b07360526532403186b084b064b032a0431086b953b7b6a740b6b986b675a675b3756375b075b073a653a253b3a2a05260526532403186b064b032a063705370a2505310431040b6b2a5b0a56375a0756075b073b3a2a05260526532403164b032a05170a25053104310 box12184_3_gram42_run0_eq (box12184_3_gram42_run32_eq)

def box12184_3_gram42 : Tree 12 := .close 58 0xb6406498b6a78496a675b07360526532403186b084b064b032a0431086b953b7b6a740b6b986b675a675b3756375b075b073a653a253b3a2a05260526532403186b064b032a063705370a2505310431040b6b2a5b0a56375a0756075b073b3a2a05260526532403164b032a05170a25053104310
private theorem box12184_3_gram42_checked : box12184_3_gram42.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box12184_3_gram42_run (by decide +kernel)

def box12184_3_gram40 : Tree 12 := .split 49 0x86b9b986b2a586b940b6b986b073a253b3a2a05260526532403186b064b032a063705360431040b6b2a5b0a56375b073a253b3a2a0526052653264b032a06370a253a05260526532403132a06370a2505310b0a5b075a07560756052437151707130 0 5 (169933621464444) box12184_3_gram41 box12184_3_gram42
private theorem box12184_3_gram40_checked : box12184_3_gram40.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram40_run box12184_3_gram40_left_eq box12184_3_gram40_right_eq box12184_3_gram41_checked box12184_3_gram42_checked

def box12184_3_gram38 : Tree 12 := .split 4 0xb0a5a075a0525310 0 7 (136349961869815) box12184_3_gram39 box12184_3_gram40
private theorem box12184_3_gram38_checked : box12184_3_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box12184_3_gram38_run box12184_3_gram38_left_eq box12184_3_gram38_right_eq box12184_3_gram39_checked box12184_3_gram40_checked

private def box12184_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram37_right.bind (run row12184Orientation.signs 12 0xb0a5a0526052a25065b2a052a250a052a250a075a0525120))).map Grid.toRows)
private def box12184_3_gram43_run0 : Option (Grid 12) := box12184_3_gram43_run0Rows.map Grid.ofRows
private theorem box12184_3_gram43_run0_eq : (box12184_3_gram37_right.bind (run row12184Orientation.signs 12 0xb0a5a0526052a25065b2a052a250a052a250a075a0525120)) = box12184_3_gram43_run0 := by decide +kernel

private theorem box12184_3_gram43_run : box12184_3_gram37_right.bind (run row12184Orientation.signs 12 0xb0a5a0526052a25065b2a052a250a052a250a075a0525120) = box12184_3_gram43_run0 :=
  box12184_3_gram43_run0_eq

private def box12184_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram43_run0 0 0 0 7 (136349961869815) false).map Grid.toRows)
private def box12184_3_gram43_left : Option (Grid 12) := box12184_3_gram43_leftRows.map Grid.ofRows
private theorem box12184_3_gram43_left_eq : splitChild? row12184Orientation.signs box12184_3_gram43_run0 0 0 0 7 (136349961869815) false = box12184_3_gram43_left := by decide +kernel

private def box12184_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram43_run0 0 0 0 7 (136349961869815) true).map Grid.toRows)
private def box12184_3_gram43_right : Option (Grid 12) := box12184_3_gram43_rightRows.map Grid.ofRows
private theorem box12184_3_gram43_right_eq : splitChild? row12184Orientation.signs box12184_3_gram43_run0 0 0 0 7 (136349961869815) true = box12184_3_gram43_right := by decide +kernel

private def box12184_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram43_left.bind (run row12184Orientation.signs 3 0x613063707130))).map Grid.toRows)
private def box12184_3_gram44_run0 : Option (Grid 12) := box12184_3_gram44_run0Rows.map Grid.ofRows
private theorem box12184_3_gram44_run0_eq : (box12184_3_gram43_left.bind (run row12184Orientation.signs 3 0x613063707130)) = box12184_3_gram44_run0 := by decide +kernel

private theorem box12184_3_gram44_run : box12184_3_gram43_left.bind (run row12184Orientation.signs 3 0x613063707130) = box12184_3_gram44_run0 :=
  box12184_3_gram44_run0_eq

private def box12184_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram44_run0 0 0 0 5 (193488291665644) false).map Grid.toRows)
private def box12184_3_gram44_left : Option (Grid 12) := box12184_3_gram44_leftRows.map Grid.ofRows
private theorem box12184_3_gram44_left_eq : splitChild? row12184Orientation.signs box12184_3_gram44_run0 0 0 0 5 (193488291665644) false = box12184_3_gram44_left := by decide +kernel

private def box12184_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram44_run0 0 0 0 5 (193488291665644) true).map Grid.toRows)
private def box12184_3_gram44_right : Option (Grid 12) := box12184_3_gram44_rightRows.map Grid.ofRows
private theorem box12184_3_gram44_right_eq : splitChild? row12184Orientation.signs box12184_3_gram44_run0 0 0 0 5 (193488291665644) true = box12184_3_gram44_right := by decide +kernel

private def box12184_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram44_left.bind (run row12184Orientation.signs 30 0x506265716071617061b460b461a4b183a18340b1a6b064b0a675b375b075b183817340b187b0b170b3a5b1a5b0a5b175a175b075a075537051705310))).map Grid.toRows)
private def box12184_3_gram45_run0 : Option (Grid 12) := box12184_3_gram45_run0Rows.map Grid.ofRows
private theorem box12184_3_gram45_run0_eq : (box12184_3_gram44_left.bind (run row12184Orientation.signs 30 0x506265716071617061b460b461a4b183a18340b1a6b064b0a675b375b075b183817340b187b0b170b3a5b1a5b0a5b175a175b075a075537051705310)) = box12184_3_gram45_run0 := by decide +kernel

private theorem box12184_3_gram45_run : box12184_3_gram44_left.bind (run row12184Orientation.signs 30 0x506265716071617061b460b461a4b183a18340b1a6b064b0a675b375b075b183817340b187b0b170b3a5b1a5b0a5b175a175b075a075537051705310) = box12184_3_gram45_run0 :=
  box12184_3_gram45_run0_eq

def box12184_3_gram45 : Tree 12 := .close 30 0x506265716071617061b460b461a4b183a18340b1a6b064b0a675b375b075b183817340b187b0b170b3a5b1a5b0a5b175a175b075a075537051705310
private theorem box12184_3_gram45_checked : box12184_3_gram45.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram45_run (by decide +kernel)

private def box12184_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram44_right.bind (run row12184Orientation.signs 32 0x649864a78496a675869486b084b064b0652074106498b6a740b68496a6756052403186b084b064b06520431086b9b6a740b6b986a67560526071403186b06520431040b6b07561b461a4b1a264b0b6a7b176b2a5b0a5a675a05260524031a6b0b2a061702170a250a1306520431072ba40b6b0a5a05260524031a2506520431040b6b2a5b0a5b1756175b075a0756075a05260526570a2505120))).map Grid.toRows)
private def box12184_3_gram46_run0 : Option (Grid 12) := box12184_3_gram46_run0Rows.map Grid.ofRows
private theorem box12184_3_gram46_run0_eq : (box12184_3_gram44_right.bind (run row12184Orientation.signs 32 0x649864a78496a675869486b084b064b0652074106498b6a740b68496a6756052403186b084b064b06520431086b9b6a740b6b986a67560526071403186b06520431040b6b07561b461a4b1a264b0b6a7b176b2a5b0a5a675a05260524031a6b0b2a061702170a250a1306520431072ba40b6b0a5a05260524031a2506520431040b6b2a5b0a5b1756175b075a0756075a05260526570a2505120)) = box12184_3_gram46_run0 := by decide +kernel

private def box12184_3_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram46_run0.bind (run row12184Orientation.signs 32 0x649864a78496a675869486b084b064b0652074106498b6a740b68496a6756052403186b084b064b06520431086b9b6a740b6b986a67560526071403186b06520431040b6b07561b461a4b1a264b0b6a7b176b2a5b0a5a675a052))).map Grid.toRows)
private def box12184_3_gram46_run32 : Option (Grid 12) := box12184_3_gram46_run32Rows.map Grid.ofRows
private theorem box12184_3_gram46_run32_eq : (box12184_3_gram46_run0.bind (run row12184Orientation.signs 32 0x649864a78496a675869486b084b064b0652074106498b6a740b68496a6756052403186b084b064b06520431086b9b6a740b6b986a67560526071403186b06520431040b6b07561b461a4b1a264b0b6a7b176b2a5b0a5a675a052)) = box12184_3_gram46_run32 := by decide +kernel

private def box12184_3_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram46_run32.bind (run row12184Orientation.signs 13 0x649864a78496a675869486b084b064b0652074106498b6a740b6))).map Grid.toRows)
private def box12184_3_gram46_run64 : Option (Grid 12) := box12184_3_gram46_run64Rows.map Grid.ofRows
private theorem box12184_3_gram46_run64_eq : (box12184_3_gram46_run32.bind (run row12184Orientation.signs 13 0x649864a78496a675869486b084b064b0652074106498b6a740b6)) = box12184_3_gram46_run64 := by decide +kernel

private theorem box12184_3_gram46_run : box12184_3_gram44_right.bind (run row12184Orientation.signs 77 0x649864a78496a675869486b084b064b0652074106498b6a740b68496a6756052403186b084b064b06520431086b9b6a740b6b986a67560526071403186b06520431040b6b07561b461a4b1a264b0b6a7b176b2a5b0a5a675a05260524031a6b0b2a061702170a250a1306520431072ba40b6b0a5a05260524031a2506520431040b6b2a5b0a5b1756175b075a0756075a05260526570a2505120) = box12184_3_gram46_run64 :=
  run_from_eq row12184Orientation.signs 32 45 0x649864a78496a675869486b084b064b0652074106498b6a740b68496a6756052403186b084b064b06520431086b9b6a740b6b986a67560526071403186b06520431040b6b07561b461a4b1a264b0b6a7b176b2a5b0a5a675a05260524031a6b0b2a061702170a250a1306520431072ba40b6b0a5a05260524031a2506520431040b6b2a5b0a5b1756175b075a0756075a05260526570a2505120 box12184_3_gram46_run0_eq (run_from_eq row12184Orientation.signs 32 13 0x649864a78496a675869486b084b064b0652074106498b6a740b68496a6756052403186b084b064b06520431086b9b6a740b6b986a67560526071403186b06520431040b6b07561b461a4b1a264b0b6a7b176b2a5b0a5a675a052 box12184_3_gram46_run32_eq (box12184_3_gram46_run64_eq))

def box12184_3_gram46 : Tree 12 := .close 77 0x649864a78496a675869486b084b064b0652074106498b6a740b68496a6756052403186b084b064b06520431086b9b6a740b6b986a67560526071403186b06520431040b6b07561b461a4b1a264b0b6a7b176b2a5b0a5a675a05260524031a6b0b2a061702170a250a1306520431072ba40b6b0a5a05260524031a2506520431040b6b2a5b0a5b1756175b075a0756075a05260526570a2505120
private theorem box12184_3_gram46_checked : box12184_3_gram46.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box12184_3_gram46_run (by decide +kernel)

def box12184_3_gram44 : Tree 12 := .split 3 0x613063707130 0 5 (193488291665644) box12184_3_gram45 box12184_3_gram46
private theorem box12184_3_gram44_checked : box12184_3_gram44.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram43_left = true :=
  Tree.checkToFrom_split_eq box12184_3_gram44_run box12184_3_gram44_left_eq box12184_3_gram44_right_eq box12184_3_gram45_checked box12184_3_gram46_checked

private def box12184_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram43_right.bind (run row12184Orientation.signs 32 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a0637061305310431086b9b6a740b6b986a2b5b2a5a675b075a07561b4b0a250a2a052605265326071403186b064b0b2a032a06370431053b7b6a740b6b176a2b5b2a5a67561b4b3a2b0a2a05260526532403164b0b2a032a063704310b6a740b6b176a2b5b2a5b0a5a67561a4a05260526532403164b0b2a032a063706170a13061304310b6a740b6a2b5b2a5b0a5a675a052605265324031a6b064b0b2a032a06370a2505310431040b6b0a5b175b075a0756075a052605264b065705170a2507130))).map Grid.toRows)
private def box12184_3_gram47_run0 : Option (Grid 12) := box12184_3_gram47_run0Rows.map Grid.ofRows
private theorem box12184_3_gram47_run0_eq : (box12184_3_gram43_right.bind (run row12184Orientation.signs 32 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a0637061305310431086b9b6a740b6b986a2b5b2a5a675b075a07561b4b0a250a2a052605265326071403186b064b0b2a032a06370431053b7b6a740b6b176a2b5b2a5a67561b4b3a2b0a2a05260526532403164b0b2a032a063704310b6a740b6b176a2b5b2a5b0a5a67561a4a05260526532403164b0b2a032a063706170a13061304310b6a740b6a2b5b2a5b0a5a675a052605265324031a6b064b0b2a032a06370a2505310431040b6b0a5b175b075a0756075a052605264b065705170a2507130)) = box12184_3_gram47_run0 := by decide +kernel

private def box12184_3_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram47_run0.bind (run row12184Orientation.signs 32 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a0637061305310431086b9b6a740b6b986a2b5b2a5a675b075a07561b4b0a250a2a052605265326071403186b064b0b2a032a06370431053b7b6a740b6b176a2b5b2a5a67561b4b3a2b0a2a05260526532403164b0b2a032a063704310b6a740b6b176a2b5b2a5b0a5a67561a4a05260526532403164b0b2a032a063706170a1306130))).map Grid.toRows)
private def box12184_3_gram47_run32 : Option (Grid 12) := box12184_3_gram47_run32Rows.map Grid.ofRows
private theorem box12184_3_gram47_run32_eq : (box12184_3_gram47_run0.bind (run row12184Orientation.signs 32 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a0637061305310431086b9b6a740b6b986a2b5b2a5a675b075a07561b4b0a250a2a052605265326071403186b064b0b2a032a06370431053b7b6a740b6b176a2b5b2a5a67561b4b3a2b0a2a05260526532403164b0b2a032a063704310b6a740b6b176a2b5b2a5b0a5a67561a4a05260526532403164b0b2a032a063706170a1306130)) = box12184_3_gram47_run32 := by decide +kernel

private def box12184_3_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram47_run32.bind (run row12184Orientation.signs 32 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a0637061305310431086b9b6a740b6b986a2b5b2a5a675b075a07561b4b0a250a2a052605265326071403186b064b0b2a032a06370431053b7b6a740b6b176a2b5b2a5))).map Grid.toRows)
private def box12184_3_gram47_run64 : Option (Grid 12) := box12184_3_gram47_run64Rows.map Grid.ofRows
private theorem box12184_3_gram47_run64_eq : (box12184_3_gram47_run32.bind (run row12184Orientation.signs 32 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a0637061305310431086b9b6a740b6b986a2b5b2a5a675b075a07561b4b0a250a2a052605265326071403186b064b0b2a032a06370431053b7b6a740b6b176a2b5b2a5)) = box12184_3_gram47_run64 := by decide +kernel

private def box12184_3_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram47_run64.bind (run row12184Orientation.signs 32 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a06370))).map Grid.toRows)
private def box12184_3_gram47_run96 : Option (Grid 12) := box12184_3_gram47_run96Rows.map Grid.ofRows
private theorem box12184_3_gram47_run96_eq : (box12184_3_gram47_run64.bind (run row12184Orientation.signs 32 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a06370)) = box12184_3_gram47_run96 := by decide +kernel

private def box12184_3_gram47_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram47_run96.bind (run row12184Orientation.signs 8 0x40a840b6849660b48694403164b084a0))).map Grid.toRows)
private def box12184_3_gram47_run128 : Option (Grid 12) := box12184_3_gram47_run128Rows.map Grid.ofRows
private theorem box12184_3_gram47_run128_eq : (box12184_3_gram47_run96.bind (run row12184Orientation.signs 8 0x40a840b6849660b48694403164b084a0)) = box12184_3_gram47_run128 := by decide +kernel

private theorem box12184_3_gram47_run : box12184_3_gram43_right.bind (run row12184Orientation.signs 136 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a0637061305310431086b9b6a740b6b986a2b5b2a5a675b075a07561b4b0a250a2a052605265326071403186b064b0b2a032a06370431053b7b6a740b6b176a2b5b2a5a67561b4b3a2b0a2a05260526532403164b0b2a032a063704310b6a740b6b176a2b5b2a5b0a5a67561a4a05260526532403164b0b2a032a063706170a13061304310b6a740b6a2b5b2a5b0a5a675a052605265324031a6b064b0b2a032a06370a2505310431040b6b0a5b175b075a0756075a052605264b065705170a2507130) = box12184_3_gram47_run128 :=
  run_from_eq row12184Orientation.signs 32 104 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a0637061305310431086b9b6a740b6b986a2b5b2a5a675b075a07561b4b0a250a2a052605265326071403186b064b0b2a032a06370431053b7b6a740b6b176a2b5b2a5a67561b4b3a2b0a2a05260526532403164b0b2a032a063704310b6a740b6b176a2b5b2a5b0a5a67561a4a05260526532403164b0b2a032a063706170a13061304310b6a740b6a2b5b2a5b0a5a675a052605265324031a6b064b0b2a032a06370a2505310431040b6b0a5b175b075a0756075a052605264b065705170a2507130 box12184_3_gram47_run0_eq (run_from_eq row12184Orientation.signs 32 72 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a0637061305310431086b9b6a740b6b986a2b5b2a5a675b075a07561b4b0a250a2a052605265326071403186b064b0b2a032a06370431053b7b6a740b6b176a2b5b2a5a67561b4b3a2b0a2a05260526532403164b0b2a032a063704310b6a740b6b176a2b5b2a5b0a5a67561a4a05260526532403164b0b2a032a063706170a1306130 box12184_3_gram47_run32_eq (run_from_eq row12184Orientation.signs 32 40 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a0637061305310431086b9b6a740b6b986a2b5b2a5a675b075a07561b4b0a250a2a052605265326071403186b064b0b2a032a06370431053b7b6a740b6b176a2b5b2a5 box12184_3_gram47_run64_eq (run_from_eq row12184Orientation.signs 32 8 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a06370 box12184_3_gram47_run96_eq (box12184_3_gram47_run128_eq))))

def box12184_3_gram47 : Tree 12 := .close 136 0x40a840b6849660b48694403164b084a043a064988496869440a3a052403186b064b084a043a04310b6a740b68496a2b5b2a5a675b075a075b0a250a2a052605265326071403186b064b0b2a032a0637061305310431086b9b6a740b6b986a2b5b2a5a675b075a07561b4b0a250a2a052605265326071403186b064b0b2a032a06370431053b7b6a740b6b176a2b5b2a5a67561b4b3a2b0a2a05260526532403164b0b2a032a063704310b6a740b6b176a2b5b2a5b0a5a67561a4a05260526532403164b0b2a032a063706170a13061304310b6a740b6a2b5b2a5b0a5a675a052605265324031a6b064b0b2a032a06370a2505310431040b6b0a5b175b075a0756075a052605264b065705170a2507130
private theorem box12184_3_gram47_checked : box12184_3_gram47.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box12184_3_gram47_run (by decide +kernel)

def box12184_3_gram43 : Tree 12 := .split 12 0xb0a5a0526052a25065b2a052a250a052a250a075a0525120 0 7 (136349961869815) box12184_3_gram44 box12184_3_gram47
private theorem box12184_3_gram43_checked : box12184_3_gram43.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram43_run box12184_3_gram43_left_eq box12184_3_gram43_right_eq box12184_3_gram44_checked box12184_3_gram47_checked

def box12184_3_gram37 : Tree 12 := .split 3 0x403143717130 0 5 (181710956565044) box12184_3_gram38 box12184_3_gram43
private theorem box12184_3_gram37_checked : box12184_3_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram36_left = true :=
  Tree.checkToFrom_split_eq box12184_3_gram37_run box12184_3_gram37_left_eq box12184_3_gram37_right_eq box12184_3_gram38_checked box12184_3_gram43_checked

private def box12184_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram36_right.bind (run row12184Orientation.signs 8 0xa2b5b265a052605265206075a0736052))).map Grid.toRows)
private def box12184_3_gram48_run0 : Option (Grid 12) := box12184_3_gram48_run0Rows.map Grid.ofRows
private theorem box12184_3_gram48_run0_eq : (box12184_3_gram36_right.bind (run row12184Orientation.signs 8 0xa2b5b265a052605265206075a0736052)) = box12184_3_gram48_run0 := by decide +kernel

private theorem box12184_3_gram48_run : box12184_3_gram36_right.bind (run row12184Orientation.signs 8 0xa2b5b265a052605265206075a0736052) = box12184_3_gram48_run0 :=
  box12184_3_gram48_run0_eq

private def box12184_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram48_run0 0 0 0 5 (181710956565044) false).map Grid.toRows)
private def box12184_3_gram48_left : Option (Grid 12) := box12184_3_gram48_leftRows.map Grid.ofRows
private theorem box12184_3_gram48_left_eq : splitChild? row12184Orientation.signs box12184_3_gram48_run0 0 0 0 5 (181710956565044) false = box12184_3_gram48_left := by decide +kernel

private def box12184_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram48_run0 0 0 0 5 (181710956565044) true).map Grid.toRows)
private def box12184_3_gram48_right : Option (Grid 12) := box12184_3_gram48_rightRows.map Grid.ofRows
private theorem box12184_3_gram48_right_eq : splitChild? row12184Orientation.signs box12184_3_gram48_run0 0 0 0 5 (181710956565044) true = box12184_3_gram48_right := by decide +kernel

private def box12184_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram48_left.bind (run row12184Orientation.signs 32 0x94309310431040b990b6b09691a490a440a1b980a980a130a3b7b6a790b6b0a5a675b37590a4a05260526532b980a9805360637590a480a3a25390626052653240a132a0a9805360a13092b8a3b7b6a7b986b2a5b0a5a675b375637580a3a2539062a05260526532904186b082a032a0536092b8a3b753b7b6a7b986b2a5a675b375637580a3a253b3a2a052605240a186b082a032a05360a250a1306520a6b5b0a56375a075a0526052a25065205310))).map Grid.toRows)
private def box12184_3_gram49_run0 : Option (Grid 12) := box12184_3_gram49_run0Rows.map Grid.ofRows
private theorem box12184_3_gram49_run0_eq : (box12184_3_gram48_left.bind (run row12184Orientation.signs 32 0x94309310431040b990b6b09691a490a440a1b980a980a130a3b7b6a790b6b0a5a675b37590a4a05260526532b980a9805360637590a480a3a25390626052653240a132a0a9805360a13092b8a3b7b6a7b986b2a5b0a5a675b375637580a3a2539062a05260526532904186b082a032a0536092b8a3b753b7b6a7b986b2a5a675b375637580a3a253b3a2a052605240a186b082a032a05360a250a1306520a6b5b0a56375a075a0526052a25065205310)) = box12184_3_gram49_run0 := by decide +kernel

private def box12184_3_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram49_run0.bind (run row12184Orientation.signs 32 0x94309310431040b990b6b09691a490a440a1b980a980a130a3b7b6a790b6b0a5a675b37590a4a05260526532b980a9805360637590a480a3a25390626052653240a132a0a9805360a13092b8a3b7b6a7b986b2a5b0a5a675b375637580a3a2539062a05260526532904186b082a032a0))).map Grid.toRows)
private def box12184_3_gram49_run32 : Option (Grid 12) := box12184_3_gram49_run32Rows.map Grid.ofRows
private theorem box12184_3_gram49_run32_eq : (box12184_3_gram49_run0.bind (run row12184Orientation.signs 32 0x94309310431040b990b6b09691a490a440a1b980a980a130a3b7b6a790b6b0a5a675b37590a4a05260526532b980a9805360637590a480a3a25390626052653240a132a0a9805360a13092b8a3b7b6a7b986b2a5b0a5a675b375637580a3a2539062a05260526532904186b082a032a0)) = box12184_3_gram49_run32 := by decide +kernel

private def box12184_3_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram49_run32.bind (run row12184Orientation.signs 24 0x94309310431040b990b6b09691a490a440a1b980a980a130a3b7b6a790b6b0a5a675b37590a4a05260526532b980a980))).map Grid.toRows)
private def box12184_3_gram49_run64 : Option (Grid 12) := box12184_3_gram49_run64Rows.map Grid.ofRows
private theorem box12184_3_gram49_run64_eq : (box12184_3_gram49_run32.bind (run row12184Orientation.signs 24 0x94309310431040b990b6b09691a490a440a1b980a980a130a3b7b6a790b6b0a5a675b37590a4a05260526532b980a980)) = box12184_3_gram49_run64 := by decide +kernel

private theorem box12184_3_gram49_run : box12184_3_gram48_left.bind (run row12184Orientation.signs 88 0x94309310431040b990b6b09691a490a440a1b980a980a130a3b7b6a790b6b0a5a675b37590a4a05260526532b980a9805360637590a480a3a25390626052653240a132a0a9805360a13092b8a3b7b6a7b986b2a5b0a5a675b375637580a3a2539062a05260526532904186b082a032a0536092b8a3b753b7b6a7b986b2a5a675b375637580a3a253b3a2a052605240a186b082a032a05360a250a1306520a6b5b0a56375a075a0526052a25065205310) = box12184_3_gram49_run64 :=
  run_from_eq row12184Orientation.signs 32 56 0x94309310431040b990b6b09691a490a440a1b980a980a130a3b7b6a790b6b0a5a675b37590a4a05260526532b980a9805360637590a480a3a25390626052653240a132a0a9805360a13092b8a3b7b6a7b986b2a5b0a5a675b375637580a3a2539062a05260526532904186b082a032a0536092b8a3b753b7b6a7b986b2a5a675b375637580a3a253b3a2a052605240a186b082a032a05360a250a1306520a6b5b0a56375a075a0526052a25065205310 box12184_3_gram49_run0_eq (run_from_eq row12184Orientation.signs 32 24 0x94309310431040b990b6b09691a490a440a1b980a980a130a3b7b6a790b6b0a5a675b37590a4a05260526532b980a9805360637590a480a3a25390626052653240a132a0a9805360a13092b8a3b7b6a7b986b2a5b0a5a675b375637580a3a2539062a05260526532904186b082a032a0 box12184_3_gram49_run32_eq (box12184_3_gram49_run64_eq))

def box12184_3_gram49 : Tree 12 := .close 88 0x94309310431040b990b6b09691a490a440a1b980a980a130a3b7b6a790b6b0a5a675b37590a4a05260526532b980a9805360637590a480a3a25390626052653240a132a0a9805360a13092b8a3b7b6a7b986b2a5b0a5a675b375637580a3a2539062a05260526532904186b082a032a0536092b8a3b753b7b6a7b986b2a5a675b375637580a3a253b3a2a052605240a186b082a032a05360a250a1306520a6b5b0a56375a075a0526052a25065205310
private theorem box12184_3_gram49_checked : box12184_3_gram49.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram49_run (by decide +kernel)

private def box12184_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram48_right.bind (run row12184Orientation.signs 2 0xa570a052))).map Grid.toRows)
private def box12184_3_gram50_run0 : Option (Grid 12) := box12184_3_gram50_run0Rows.map Grid.ofRows
private theorem box12184_3_gram50_run0_eq : (box12184_3_gram48_right.bind (run row12184Orientation.signs 2 0xa570a052)) = box12184_3_gram50_run0 := by decide +kernel

private theorem box12184_3_gram50_run : box12184_3_gram48_right.bind (run row12184Orientation.signs 2 0xa570a052) = box12184_3_gram50_run0 :=
  box12184_3_gram50_run0_eq

def box12184_3_gram50 : Tree 12 := .close 2 0xa570a052
private theorem box12184_3_gram50_checked : box12184_3_gram50.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box12184_3_gram50_run (by decide +kernel)

def box12184_3_gram48 : Tree 12 := .split 8 0xa2b5b265a052605265206075a0736052 0 5 (181710956565044) box12184_3_gram49 box12184_3_gram50
private theorem box12184_3_gram48_checked : box12184_3_gram48.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram48_run box12184_3_gram48_left_eq box12184_3_gram48_right_eq box12184_3_gram49_checked box12184_3_gram50_checked

def box12184_3_gram36 : Tree 12 := .split 2 0x61755120 0 7 (159321850168625) box12184_3_gram37 box12184_3_gram48
theorem box12184_3_gram36_checked : box12184_3_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram36_run box12184_3_gram36_left_eq box12184_3_gram36_right_eq box12184_3_gram37_checked box12184_3_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
