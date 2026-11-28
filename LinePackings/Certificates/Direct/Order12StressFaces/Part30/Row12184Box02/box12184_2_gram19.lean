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
private theorem box12184_2_gram19_run : box12184_2_gram18_left.bind (run row12184Orientation.signs 0 0x0) = box12184_2_gram18_left :=
  run_from_zero row12184Orientation.signs 0 box12184_2_gram18_left

private def box12184_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram18_left 0 0 0 7 (158793572483719) false).map Grid.toRows)
private def box12184_2_gram19_left : Option (Grid 12) := box12184_2_gram19_leftRows.map Grid.ofRows
private theorem box12184_2_gram19_left_eq : splitChild? row12184Orientation.signs box12184_2_gram18_left 0 0 0 7 (158793572483719) false = box12184_2_gram19_left := by decide +kernel

private def box12184_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram18_left 0 0 0 7 (158793572483719) true).map Grid.toRows)
private def box12184_2_gram19_right : Option (Grid 12) := box12184_2_gram19_rightRows.map Grid.ofRows
private theorem box12184_2_gram19_right_eq : splitChild? row12184Orientation.signs box12184_2_gram18_left 0 0 0 7 (158793572483719) true = box12184_2_gram19_right := by decide +kernel

private theorem box12184_2_gram20_run : box12184_2_gram19_left.bind (run row12184Orientation.signs 0 0x0) = box12184_2_gram19_left :=
  run_from_zero row12184Orientation.signs 0 box12184_2_gram19_left

private def box12184_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram19_left 0 0 0 5 (133967693008527) false).map Grid.toRows)
private def box12184_2_gram20_left : Option (Grid 12) := box12184_2_gram20_leftRows.map Grid.ofRows
private theorem box12184_2_gram20_left_eq : splitChild? row12184Orientation.signs box12184_2_gram19_left 0 0 0 5 (133967693008527) false = box12184_2_gram20_left := by decide +kernel

private def box12184_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram19_left 0 0 0 5 (133967693008527) true).map Grid.toRows)
private def box12184_2_gram20_right : Option (Grid 12) := box12184_2_gram20_rightRows.map Grid.ofRows
private theorem box12184_2_gram20_right_eq : splitChild? row12184Orientation.signs box12184_2_gram19_left 0 0 0 5 (133967693008527) true = box12184_2_gram20_right := by decide +kernel

private def box12184_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram20_left.bind (run row12184Orientation.signs 3 0x705353705310))).map Grid.toRows)
private def box12184_2_gram21_run0 : Option (Grid 12) := box12184_2_gram21_run0Rows.map Grid.ofRows
private theorem box12184_2_gram21_run0_eq : (box12184_2_gram20_left.bind (run row12184Orientation.signs 3 0x705353705310)) = box12184_2_gram21_run0 := by decide +kernel

private theorem box12184_2_gram21_run : box12184_2_gram20_left.bind (run row12184Orientation.signs 3 0x705353705310) = box12184_2_gram21_run0 :=
  box12184_2_gram21_run0_eq

def box12184_2_gram21 : Tree 12 := .close 3 0x705353705310
private theorem box12184_2_gram21_checked : box12184_2_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box12184_2_gram21_run (by decide +kernel)

private def box12184_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram20_right.bind (run row12184Orientation.signs 6 0x32a0a2505310a075a0525120))).map Grid.toRows)
private def box12184_2_gram22_run0 : Option (Grid 12) := box12184_2_gram22_run0Rows.map Grid.ofRows
private theorem box12184_2_gram22_run0_eq : (box12184_2_gram20_right.bind (run row12184Orientation.signs 6 0x32a0a2505310a075a0525120)) = box12184_2_gram22_run0 := by decide +kernel

private theorem box12184_2_gram22_run : box12184_2_gram20_right.bind (run row12184Orientation.signs 6 0x32a0a2505310a075a0525120) = box12184_2_gram22_run0 :=
  box12184_2_gram22_run0_eq

private def box12184_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram22_run0 0 0 0 7 (135742263295922) false).map Grid.toRows)
private def box12184_2_gram22_left : Option (Grid 12) := box12184_2_gram22_leftRows.map Grid.ofRows
private theorem box12184_2_gram22_left_eq : splitChild? row12184Orientation.signs box12184_2_gram22_run0 0 0 0 7 (135742263295922) false = box12184_2_gram22_left := by decide +kernel

private def box12184_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram22_run0 0 0 0 7 (135742263295922) true).map Grid.toRows)
private def box12184_2_gram22_right : Option (Grid 12) := box12184_2_gram22_rightRows.map Grid.ofRows
private theorem box12184_2_gram22_right_eq : splitChild? row12184Orientation.signs box12184_2_gram22_run0 0 0 0 7 (135742263295922) true = box12184_2_gram22_right := by decide +kernel

private def box12184_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram22_left.bind (run row12184Orientation.signs 7 0x1053513253705170217072507130))).map Grid.toRows)
private def box12184_2_gram23_run0 : Option (Grid 12) := box12184_2_gram23_run0Rows.map Grid.ofRows
private theorem box12184_2_gram23_run0_eq : (box12184_2_gram22_left.bind (run row12184Orientation.signs 7 0x1053513253705170217072507130)) = box12184_2_gram23_run0 := by decide +kernel

private theorem box12184_2_gram23_run : box12184_2_gram22_left.bind (run row12184Orientation.signs 7 0x1053513253705170217072507130) = box12184_2_gram23_run0 :=
  box12184_2_gram23_run0_eq

def box12184_2_gram23 : Tree 12 := .close 7 0x1053513253705170217072507130
private theorem box12184_2_gram23_checked : box12184_2_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box12184_2_gram23_run (by decide +kernel)

private def box12184_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram22_right.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_2_gram24_run0 : Option (Grid 12) := box12184_2_gram24_run0Rows.map Grid.ofRows
private theorem box12184_2_gram24_run0_eq : (box12184_2_gram22_right.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_2_gram24_run0 := by decide +kernel

private theorem box12184_2_gram24_run : box12184_2_gram22_right.bind (run row12184Orientation.signs 2 0x70535370) = box12184_2_gram24_run0 :=
  box12184_2_gram24_run0_eq

def box12184_2_gram24 : Tree 12 := .close 2 0x70535370
private theorem box12184_2_gram24_checked : box12184_2_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box12184_2_gram24_run (by decide +kernel)

def box12184_2_gram22 : Tree 12 := .split 6 0x32a0a2505310a075a0525120 0 7 (135742263295922) box12184_2_gram23 box12184_2_gram24
private theorem box12184_2_gram22_checked : box12184_2_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box12184_2_gram22_run box12184_2_gram22_left_eq box12184_2_gram22_right_eq box12184_2_gram23_checked box12184_2_gram24_checked

def box12184_2_gram20 : Tree 12 := .split 0 0x0 0 5 (133967693008527) box12184_2_gram21 box12184_2_gram22
private theorem box12184_2_gram20_checked : box12184_2_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box12184_2_gram20_run box12184_2_gram20_left_eq box12184_2_gram20_right_eq box12184_2_gram21_checked box12184_2_gram22_checked

private theorem box12184_2_gram25_run : box12184_2_gram19_right.bind (run row12184Orientation.signs 0 0x0) = box12184_2_gram19_right :=
  run_from_zero row12184Orientation.signs 0 box12184_2_gram19_right

private def box12184_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram19_right 0 0 0 5 (133967693008527) false).map Grid.toRows)
private def box12184_2_gram25_left : Option (Grid 12) := box12184_2_gram25_leftRows.map Grid.ofRows
private theorem box12184_2_gram25_left_eq : splitChild? row12184Orientation.signs box12184_2_gram19_right 0 0 0 5 (133967693008527) false = box12184_2_gram25_left := by decide +kernel

private def box12184_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram19_right 0 0 0 5 (133967693008527) true).map Grid.toRows)
private def box12184_2_gram25_right : Option (Grid 12) := box12184_2_gram25_rightRows.map Grid.ofRows
private theorem box12184_2_gram25_right_eq : splitChild? row12184Orientation.signs box12184_2_gram19_right 0 0 0 5 (133967693008527) true = box12184_2_gram25_right := by decide +kernel

private def box12184_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram25_left.bind (run row12184Orientation.signs 32 0x809480a3a053906240314321a8b084a043a021305320431092b842b684964296b98686b5b2a5b675607585a382a380a3a253a05370536053653264b140b14051a8b032a05320612092b8a3b7b986b0a5b3756375b175617582a380a3b173b073a253a0536532603286b0b2a032a0637021507130513021305320a3b7b37580a3b073a253a0537053603232a05320a3b753b7b0a5b375a253a053b3a232505310b2a5a25332a051a0a250a130a0755310))).map Grid.toRows)
private def box12184_2_gram26_run0 : Option (Grid 12) := box12184_2_gram26_run0Rows.map Grid.ofRows
private theorem box12184_2_gram26_run0_eq : (box12184_2_gram25_left.bind (run row12184Orientation.signs 32 0x809480a3a053906240314321a8b084a043a021305320431092b842b684964296b98686b5b2a5b675607585a382a380a3a253a05370536053653264b140b14051a8b032a05320612092b8a3b7b986b0a5b3756375b175617582a380a3b173b073a253a0536532603286b0b2a032a0637021507130513021305320a3b7b37580a3b073a253a0537053603232a05320a3b753b7b0a5b375a253a053b3a232505310b2a5a25332a051a0a250a130a0755310)) = box12184_2_gram26_run0 := by decide +kernel

private def box12184_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram26_run0.bind (run row12184Orientation.signs 32 0x809480a3a053906240314321a8b084a043a021305320431092b842b684964296b98686b5b2a5b675607585a382a380a3a253a05370536053653264b140b14051a8b032a05320612092b8a3b7b986b0a5b3756375b175617582a380a3b173b073a253a0536532603286b0b2a032a06370))).map Grid.toRows)
private def box12184_2_gram26_run32 : Option (Grid 12) := box12184_2_gram26_run32Rows.map Grid.ofRows
private theorem box12184_2_gram26_run32_eq : (box12184_2_gram26_run0.bind (run row12184Orientation.signs 32 0x809480a3a053906240314321a8b084a043a021305320431092b842b684964296b98686b5b2a5b675607585a382a380a3a253a05370536053653264b140b14051a8b032a05320612092b8a3b7b986b0a5b3756375b175617582a380a3b173b073a253a0536532603286b0b2a032a06370)) = box12184_2_gram26_run32 := by decide +kernel

private def box12184_2_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram26_run32.bind (run row12184Orientation.signs 24 0x809480a3a053906240314321a8b084a043a021305320431092b842b684964296b98686b5b2a5b675607585a382a380a3))).map Grid.toRows)
private def box12184_2_gram26_run64 : Option (Grid 12) := box12184_2_gram26_run64Rows.map Grid.ofRows
private theorem box12184_2_gram26_run64_eq : (box12184_2_gram26_run32.bind (run row12184Orientation.signs 24 0x809480a3a053906240314321a8b084a043a021305320431092b842b684964296b98686b5b2a5b675607585a382a380a3)) = box12184_2_gram26_run64 := by decide +kernel

private theorem box12184_2_gram26_run : box12184_2_gram25_left.bind (run row12184Orientation.signs 88 0x809480a3a053906240314321a8b084a043a021305320431092b842b684964296b98686b5b2a5b675607585a382a380a3a253a05370536053653264b140b14051a8b032a05320612092b8a3b7b986b0a5b3756375b175617582a380a3b173b073a253a0536532603286b0b2a032a0637021507130513021305320a3b7b37580a3b073a253a0537053603232a05320a3b753b7b0a5b375a253a053b3a232505310b2a5a25332a051a0a250a130a0755310) = box12184_2_gram26_run64 :=
  run_from_eq row12184Orientation.signs 32 56 0x809480a3a053906240314321a8b084a043a021305320431092b842b684964296b98686b5b2a5b675607585a382a380a3a253a05370536053653264b140b14051a8b032a05320612092b8a3b7b986b0a5b3756375b175617582a380a3b173b073a253a0536532603286b0b2a032a0637021507130513021305320a3b7b37580a3b073a253a0537053603232a05320a3b753b7b0a5b375a253a053b3a232505310b2a5a25332a051a0a250a130a0755310 box12184_2_gram26_run0_eq (run_from_eq row12184Orientation.signs 32 24 0x809480a3a053906240314321a8b084a043a021305320431092b842b684964296b98686b5b2a5b675607585a382a380a3a253a05370536053653264b140b14051a8b032a05320612092b8a3b7b986b0a5b3756375b175617582a380a3b173b073a253a0536532603286b0b2a032a06370 box12184_2_gram26_run32_eq (box12184_2_gram26_run64_eq))

def box12184_2_gram26 : Tree 12 := .close 88 0x809480a3a053906240314321a8b084a043a021305320431092b842b684964296b98686b5b2a5b675607585a382a380a3a253a05370536053653264b140b14051a8b032a05320612092b8a3b7b986b0a5b3756375b175617582a380a3b173b073a253a0536532603286b0b2a032a0637021507130513021305320a3b7b37580a3b073a253a0537053603232a05320a3b753b7b0a5b375a253a053b3a232505310b2a5a25332a051a0a250a130a0755310
private theorem box12184_2_gram26_checked : box12184_2_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box12184_2_gram26_run (by decide +kernel)

private def box12184_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram25_right.bind (run row12184Orientation.signs 32 0x86b992b8b6a7b986b2a5a675637591a451a482a3a25360539062653286b032a0a98086b992b854b6b2a5637582a380a3b073a2539062653232a092b8a3b7b6a7b2a5a675b375637582a3a253605365325310a3b7b375637551a454b6b986653286b064b053a032a0a3b7b6a7a675b375637565326375b073a253a6326532637565326375653253a032a0a3b753b7b3756375a253b3a26532904132a05310a25340a132a051a06370a250a1305310b0a5a0756075a05260525120))).map Grid.toRows)
private def box12184_2_gram27_run0 : Option (Grid 12) := box12184_2_gram27_run0Rows.map Grid.ofRows
private theorem box12184_2_gram27_run0_eq : (box12184_2_gram25_right.bind (run row12184Orientation.signs 32 0x86b992b8b6a7b986b2a5a675637591a451a482a3a25360539062653286b032a0a98086b992b854b6b2a5637582a380a3b073a2539062653232a092b8a3b7b6a7b2a5a675b375637582a3a253605365325310a3b7b375637551a454b6b986653286b064b053a032a0a3b7b6a7a675b375637565326375b073a253a6326532637565326375653253a032a0a3b753b7b3756375a253b3a26532904132a05310a25340a132a051a06370a250a1305310b0a5a0756075a05260525120)) = box12184_2_gram27_run0 := by decide +kernel

private def box12184_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram27_run0.bind (run row12184Orientation.signs 32 0x86b992b8b6a7b986b2a5a675637591a451a482a3a25360539062653286b032a0a98086b992b854b6b2a5637582a380a3b073a2539062653232a092b8a3b7b6a7b2a5a675b375637582a3a253605365325310a3b7b375637551a454b6b986653286b064b053a032a0a3b7b6a7a675b375637565326375b073a253))).map Grid.toRows)
private def box12184_2_gram27_run32 : Option (Grid 12) := box12184_2_gram27_run32Rows.map Grid.ofRows
private theorem box12184_2_gram27_run32_eq : (box12184_2_gram27_run0.bind (run row12184Orientation.signs 32 0x86b992b8b6a7b986b2a5a675637591a451a482a3a25360539062653286b032a0a98086b992b854b6b2a5637582a380a3b073a2539062653232a092b8a3b7b6a7b2a5a675b375637582a3a253605365325310a3b7b375637551a454b6b986653286b064b053a032a0a3b7b6a7a675b375637565326375b073a253)) = box12184_2_gram27_run32 := by decide +kernel

private def box12184_2_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram27_run32.bind (run row12184Orientation.signs 29 0x86b992b8b6a7b986b2a5a675637591a451a482a3a25360539062653286b032a0a98086b992b854b6b2a5637582a380a3b073a2539062653232a0))).map Grid.toRows)
private def box12184_2_gram27_run64 : Option (Grid 12) := box12184_2_gram27_run64Rows.map Grid.ofRows
private theorem box12184_2_gram27_run64_eq : (box12184_2_gram27_run32.bind (run row12184Orientation.signs 29 0x86b992b8b6a7b986b2a5a675637591a451a482a3a25360539062653286b032a0a98086b992b854b6b2a5637582a380a3b073a2539062653232a0)) = box12184_2_gram27_run64 := by decide +kernel

private theorem box12184_2_gram27_run : box12184_2_gram25_right.bind (run row12184Orientation.signs 93 0x86b992b8b6a7b986b2a5a675637591a451a482a3a25360539062653286b032a0a98086b992b854b6b2a5637582a380a3b073a2539062653232a092b8a3b7b6a7b2a5a675b375637582a3a253605365325310a3b7b375637551a454b6b986653286b064b053a032a0a3b7b6a7a675b375637565326375b073a253a6326532637565326375653253a032a0a3b753b7b3756375a253b3a26532904132a05310a25340a132a051a06370a250a1305310b0a5a0756075a05260525120) = box12184_2_gram27_run64 :=
  run_from_eq row12184Orientation.signs 32 61 0x86b992b8b6a7b986b2a5a675637591a451a482a3a25360539062653286b032a0a98086b992b854b6b2a5637582a380a3b073a2539062653232a092b8a3b7b6a7b2a5a675b375637582a3a253605365325310a3b7b375637551a454b6b986653286b064b053a032a0a3b7b6a7a675b375637565326375b073a253a6326532637565326375653253a032a0a3b753b7b3756375a253b3a26532904132a05310a25340a132a051a06370a250a1305310b0a5a0756075a05260525120 box12184_2_gram27_run0_eq (run_from_eq row12184Orientation.signs 32 29 0x86b992b8b6a7b986b2a5a675637591a451a482a3a25360539062653286b032a0a98086b992b854b6b2a5637582a380a3b073a2539062653232a092b8a3b7b6a7b2a5a675b375637582a3a253605365325310a3b7b375637551a454b6b986653286b064b053a032a0a3b7b6a7a675b375637565326375b073a253 box12184_2_gram27_run32_eq (box12184_2_gram27_run64_eq))

private def box12184_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram27_run64 0 0 0 7 (181844881671515) false).map Grid.toRows)
private def box12184_2_gram27_left : Option (Grid 12) := box12184_2_gram27_leftRows.map Grid.ofRows
private theorem box12184_2_gram27_left_eq : splitChild? row12184Orientation.signs box12184_2_gram27_run64 0 0 0 7 (181844881671515) false = box12184_2_gram27_left := by decide +kernel

private def box12184_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram27_run64 0 0 0 7 (181844881671515) true).map Grid.toRows)
private def box12184_2_gram27_right : Option (Grid 12) := box12184_2_gram27_rightRows.map Grid.ofRows
private theorem box12184_2_gram27_right_eq : splitChild? row12184Orientation.signs box12184_2_gram27_run64 0 0 0 7 (181844881671515) true = box12184_2_gram27_right := by decide +kernel

private def box12184_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram27_left.bind (run row12184Orientation.signs 32 0x971091b690b6b1969765b165b06561b490b491a461a490a46053653264b140b1b980a98053706170b6a795b690b697a6a6756375b1756532904153a032a0b980a1305130b0a5a07591a4b173b073906251329041a980713061302130))).map Grid.toRows)
private def box12184_2_gram28_run0 : Option (Grid 12) := box12184_2_gram28_run0Rows.map Grid.ofRows
private theorem box12184_2_gram28_run0_eq : (box12184_2_gram27_left.bind (run row12184Orientation.signs 32 0x971091b690b6b1969765b165b06561b490b491a461a490a46053653264b140b1b980a98053706170b6a795b690b697a6a6756375b1756532904153a032a0b980a1305130b0a5a07591a4b173b073906251329041a980713061302130)) = box12184_2_gram28_run0 := by decide +kernel

private def box12184_2_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram28_run0.bind (run row12184Orientation.signs 14 0x971091b690b6b1969765b165b06561b490b491a461a490a460536532))).map Grid.toRows)
private def box12184_2_gram28_run32 : Option (Grid 12) := box12184_2_gram28_run32Rows.map Grid.ofRows
private theorem box12184_2_gram28_run32_eq : (box12184_2_gram28_run0.bind (run row12184Orientation.signs 14 0x971091b690b6b1969765b165b06561b490b491a461a490a460536532)) = box12184_2_gram28_run32 := by decide +kernel

private theorem box12184_2_gram28_run : box12184_2_gram27_left.bind (run row12184Orientation.signs 46 0x971091b690b6b1969765b165b06561b490b491a461a490a46053653264b140b1b980a98053706170b6a795b690b697a6a6756375b1756532904153a032a0b980a1305130b0a5a07591a4b173b073906251329041a980713061302130) = box12184_2_gram28_run32 :=
  run_from_eq row12184Orientation.signs 32 14 0x971091b690b6b1969765b165b06561b490b491a461a490a46053653264b140b1b980a98053706170b6a795b690b697a6a6756375b1756532904153a032a0b980a1305130b0a5a07591a4b173b073906251329041a980713061302130 box12184_2_gram28_run0_eq (box12184_2_gram28_run32_eq)

def box12184_2_gram28 : Tree 12 := .close 46 0x971091b690b6b1969765b165b06561b490b491a461a490a46053653264b140b1b980a98053706170b6a795b690b697a6a6756375b1756532904153a032a0b980a1305130b0a5a07591a4b173b073906251329041a980713061302130
private theorem box12184_2_gram28_checked : box12184_2_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box12184_2_gram28_run (by decide +kernel)

private def box12184_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram27_right.bind (run row12184Orientation.signs 32 0x91868695619591a461a4a1948193a983817391729562936265329271976186b085a032a06130213072ba93b8a3b7b6a795b685b692b687b5b2a5a675b375637561b491a461a487b380a3b173b073a2537253b3a25362653264b185a053a032a021a0b980a980a1306130513086b9b6a785b697a6b986b0a5a6756375b1756175a075607580a3b1735173a07390626532904186b032a051707130))).map Grid.toRows)
private def box12184_2_gram29_run0 : Option (Grid 12) := box12184_2_gram29_run0Rows.map Grid.ofRows
private theorem box12184_2_gram29_run0_eq : (box12184_2_gram27_right.bind (run row12184Orientation.signs 32 0x91868695619591a461a4a1948193a983817391729562936265329271976186b085a032a06130213072ba93b8a3b7b6a795b685b692b687b5b2a5a675b375637561b491a461a487b380a3b173b073a2537253b3a25362653264b185a053a032a021a0b980a980a1306130513086b9b6a785b697a6b986b0a5a6756375b1756175a075607580a3b1735173a07390626532904186b032a051707130)) = box12184_2_gram29_run0 := by decide +kernel

private def box12184_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram29_run0.bind (run row12184Orientation.signs 32 0x91868695619591a461a4a1948193a983817391729562936265329271976186b085a032a06130213072ba93b8a3b7b6a795b685b692b687b5b2a5a675b375637561b491a461a487b380a3b173b073a2537253b3a25362653264b1))).map Grid.toRows)
private def box12184_2_gram29_run32 : Option (Grid 12) := box12184_2_gram29_run32Rows.map Grid.ofRows
private theorem box12184_2_gram29_run32_eq : (box12184_2_gram29_run0.bind (run row12184Orientation.signs 32 0x91868695619591a461a4a1948193a983817391729562936265329271976186b085a032a06130213072ba93b8a3b7b6a795b685b692b687b5b2a5a675b375637561b491a461a487b380a3b173b073a2537253b3a25362653264b1)) = box12184_2_gram29_run32 := by decide +kernel

private def box12184_2_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram29_run32.bind (run row12184Orientation.signs 13 0x91868695619591a461a4a1948193a98381739172956293626532))).map Grid.toRows)
private def box12184_2_gram29_run64 : Option (Grid 12) := box12184_2_gram29_run64Rows.map Grid.ofRows
private theorem box12184_2_gram29_run64_eq : (box12184_2_gram29_run32.bind (run row12184Orientation.signs 13 0x91868695619591a461a4a1948193a98381739172956293626532)) = box12184_2_gram29_run64 := by decide +kernel

private theorem box12184_2_gram29_run : box12184_2_gram27_right.bind (run row12184Orientation.signs 77 0x91868695619591a461a4a1948193a983817391729562936265329271976186b085a032a06130213072ba93b8a3b7b6a795b685b692b687b5b2a5a675b375637561b491a461a487b380a3b173b073a2537253b3a25362653264b185a053a032a021a0b980a980a1306130513086b9b6a785b697a6b986b0a5a6756375b1756175a075607580a3b1735173a07390626532904186b032a051707130) = box12184_2_gram29_run64 :=
  run_from_eq row12184Orientation.signs 32 45 0x91868695619591a461a4a1948193a983817391729562936265329271976186b085a032a06130213072ba93b8a3b7b6a795b685b692b687b5b2a5a675b375637561b491a461a487b380a3b173b073a2537253b3a25362653264b185a053a032a021a0b980a980a1306130513086b9b6a785b697a6b986b0a5a6756375b1756175a075607580a3b1735173a07390626532904186b032a051707130 box12184_2_gram29_run0_eq (run_from_eq row12184Orientation.signs 32 13 0x91868695619591a461a4a1948193a983817391729562936265329271976186b085a032a06130213072ba93b8a3b7b6a795b685b692b687b5b2a5a675b375637561b491a461a487b380a3b173b073a2537253b3a25362653264b1 box12184_2_gram29_run32_eq (box12184_2_gram29_run64_eq))

def box12184_2_gram29 : Tree 12 := .close 77 0x91868695619591a461a4a1948193a983817391729562936265329271976186b085a032a06130213072ba93b8a3b7b6a795b685b692b687b5b2a5a675b375637561b491a461a487b380a3b173b073a2537253b3a25362653264b185a053a032a021a0b980a980a1306130513086b9b6a785b697a6b986b0a5a6756375b1756175a075607580a3b1735173a07390626532904186b032a051707130
private theorem box12184_2_gram29_checked : box12184_2_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box12184_2_gram29_run (by decide +kernel)

def box12184_2_gram27 : Tree 12 := .split 93 0x86b992b8b6a7b986b2a5a675637591a451a482a3a25360539062653286b032a0a98086b992b854b6b2a5637582a380a3b073a2539062653232a092b8a3b7b6a7b2a5a675b375637582a3a253605365325310a3b7b375637551a454b6b986653286b064b053a032a0a3b7b6a7a675b375637565326375b073a253a6326532637565326375653253a032a0a3b753b7b3756375a253b3a26532904132a05310a25340a132a051a06370a250a1305310b0a5a0756075a05260525120 0 7 (181844881671515) box12184_2_gram28 box12184_2_gram29
private theorem box12184_2_gram27_checked : box12184_2_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram25_right = true :=
  Tree.checkToFrom_split_eq box12184_2_gram27_run box12184_2_gram27_left_eq box12184_2_gram27_right_eq box12184_2_gram28_checked box12184_2_gram29_checked

def box12184_2_gram25 : Tree 12 := .split 0 0x0 0 5 (133967693008527) box12184_2_gram26 box12184_2_gram27
private theorem box12184_2_gram25_checked : box12184_2_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box12184_2_gram25_run box12184_2_gram25_left_eq box12184_2_gram25_right_eq box12184_2_gram26_checked box12184_2_gram27_checked

def box12184_2_gram19 : Tree 12 := .split 0 0x0 0 7 (158793572483719) box12184_2_gram20 box12184_2_gram25
theorem box12184_2_gram19_checked : box12184_2_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box12184_2_gram19_run box12184_2_gram19_left_eq box12184_2_gram19_right_eq box12184_2_gram20_checked box12184_2_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
