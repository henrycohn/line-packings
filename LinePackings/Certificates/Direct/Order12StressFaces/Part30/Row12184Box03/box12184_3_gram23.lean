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
private theorem box12184_3_gram23_run : box12184_3_gram22_left.bind (run row12184Orientation.signs 0 0x0) = box12184_3_gram22_left :=
  run_from_zero row12184Orientation.signs 0 box12184_3_gram22_left

private def box12184_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram22_left 0 0 0 7 (159321850168625) false).map Grid.toRows)
private def box12184_3_gram23_left : Option (Grid 12) := box12184_3_gram23_leftRows.map Grid.ofRows
private theorem box12184_3_gram23_left_eq : splitChild? row12184Orientation.signs box12184_3_gram22_left 0 0 0 7 (159321850168625) false = box12184_3_gram23_left := by decide +kernel

private def box12184_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram22_left 0 0 0 7 (159321850168625) true).map Grid.toRows)
private def box12184_3_gram23_right : Option (Grid 12) := box12184_3_gram23_rightRows.map Grid.ofRows
private theorem box12184_3_gram23_right_eq : splitChild? row12184Orientation.signs box12184_3_gram22_left 0 0 0 7 (159321850168625) true = box12184_3_gram23_right := by decide +kernel

private theorem box12184_3_gram24_run : box12184_3_gram23_left.bind (run row12184Orientation.signs 0 0x0) = box12184_3_gram23_left :=
  run_from_zero row12184Orientation.signs 0 box12184_3_gram23_left

private def box12184_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram23_left 0 0 0 5 (134601616162643) false).map Grid.toRows)
private def box12184_3_gram24_left : Option (Grid 12) := box12184_3_gram24_leftRows.map Grid.ofRows
private theorem box12184_3_gram24_left_eq : splitChild? row12184Orientation.signs box12184_3_gram23_left 0 0 0 5 (134601616162643) false = box12184_3_gram24_left := by decide +kernel

private def box12184_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram23_left 0 0 0 5 (134601616162643) true).map Grid.toRows)
private def box12184_3_gram24_right : Option (Grid 12) := box12184_3_gram24_rightRows.map Grid.ofRows
private theorem box12184_3_gram24_right_eq : splitChild? row12184Orientation.signs box12184_3_gram23_left 0 0 0 5 (134601616162643) true = box12184_3_gram24_right := by decide +kernel

private def box12184_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram24_left.bind (run row12184Orientation.signs 3 0x537070535310))).map Grid.toRows)
private def box12184_3_gram25_run0 : Option (Grid 12) := box12184_3_gram25_run0Rows.map Grid.ofRows
private theorem box12184_3_gram25_run0_eq : (box12184_3_gram24_left.bind (run row12184Orientation.signs 3 0x537070535310)) = box12184_3_gram25_run0 := by decide +kernel

private theorem box12184_3_gram25_run : box12184_3_gram24_left.bind (run row12184Orientation.signs 3 0x537070535310) = box12184_3_gram25_run0 :=
  box12184_3_gram25_run0_eq

def box12184_3_gram25 : Tree 12 := .close 3 0x537070535310
private theorem box12184_3_gram25_checked : box12184_3_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram25_run (by decide +kernel)

private def box12184_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram24_right.bind (run row12184Orientation.signs 2 0x53105120))).map Grid.toRows)
private def box12184_3_gram26_run0 : Option (Grid 12) := box12184_3_gram26_run0Rows.map Grid.ofRows
private theorem box12184_3_gram26_run0_eq : (box12184_3_gram24_right.bind (run row12184Orientation.signs 2 0x53105120)) = box12184_3_gram26_run0 := by decide +kernel

private theorem box12184_3_gram26_run : box12184_3_gram24_right.bind (run row12184Orientation.signs 2 0x53105120) = box12184_3_gram26_run0 :=
  box12184_3_gram26_run0_eq

private def box12184_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram26_run0 0 0 0 7 (136349961869815) false).map Grid.toRows)
private def box12184_3_gram26_left : Option (Grid 12) := box12184_3_gram26_leftRows.map Grid.ofRows
private theorem box12184_3_gram26_left_eq : splitChild? row12184Orientation.signs box12184_3_gram26_run0 0 0 0 7 (136349961869815) false = box12184_3_gram26_left := by decide +kernel

private def box12184_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram26_run0 0 0 0 7 (136349961869815) true).map Grid.toRows)
private def box12184_3_gram26_right : Option (Grid 12) := box12184_3_gram26_rightRows.map Grid.ofRows
private theorem box12184_3_gram26_right_eq : splitChild? row12184Orientation.signs box12184_3_gram26_run0 0 0 0 7 (136349961869815) true = box12184_3_gram26_right := by decide +kernel

private def box12184_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram26_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_3_gram27_run0 : Option (Grid 12) := box12184_3_gram27_run0Rows.map Grid.ofRows
private theorem box12184_3_gram27_run0_eq : (box12184_3_gram26_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_3_gram27_run0 := by decide +kernel

private theorem box12184_3_gram27_run : box12184_3_gram26_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_3_gram27_run0 :=
  box12184_3_gram27_run0_eq

def box12184_3_gram27 : Tree 12 := .close 2 0x70535370
private theorem box12184_3_gram27_checked : box12184_3_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram27_run (by decide +kernel)

private def box12184_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram26_right.bind (run row12184Orientation.signs 4 0x3075507370535370))).map Grid.toRows)
private def box12184_3_gram28_run0 : Option (Grid 12) := box12184_3_gram28_run0Rows.map Grid.ofRows
private theorem box12184_3_gram28_run0_eq : (box12184_3_gram26_right.bind (run row12184Orientation.signs 4 0x3075507370535370)) = box12184_3_gram28_run0 := by decide +kernel

private theorem box12184_3_gram28_run : box12184_3_gram26_right.bind (run row12184Orientation.signs 4 0x3075507370535370) = box12184_3_gram28_run0 :=
  box12184_3_gram28_run0_eq

def box12184_3_gram28 : Tree 12 := .close 4 0x3075507370535370
private theorem box12184_3_gram28_checked : box12184_3_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box12184_3_gram28_run (by decide +kernel)

def box12184_3_gram26 : Tree 12 := .split 2 0x53105120 0 7 (136349961869815) box12184_3_gram27 box12184_3_gram28
private theorem box12184_3_gram26_checked : box12184_3_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram26_run box12184_3_gram26_left_eq box12184_3_gram26_right_eq box12184_3_gram27_checked box12184_3_gram28_checked

def box12184_3_gram24 : Tree 12 := .split 0 0x0 0 5 (134601616162643) box12184_3_gram25 box12184_3_gram26
private theorem box12184_3_gram24_checked : box12184_3_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box12184_3_gram24_run box12184_3_gram24_left_eq box12184_3_gram24_right_eq box12184_3_gram25_checked box12184_3_gram26_checked

private theorem box12184_3_gram29_run : box12184_3_gram23_right.bind (run row12184Orientation.signs 0 0x0) = box12184_3_gram23_right :=
  run_from_zero row12184Orientation.signs 0 box12184_3_gram23_right

private def box12184_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram23_right 0 0 0 5 (134601616162643) false).map Grid.toRows)
private def box12184_3_gram29_left : Option (Grid 12) := box12184_3_gram29_leftRows.map Grid.ofRows
private theorem box12184_3_gram29_left_eq : splitChild? row12184Orientation.signs box12184_3_gram23_right 0 0 0 5 (134601616162643) false = box12184_3_gram29_left := by decide +kernel

private def box12184_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram23_right 0 0 0 5 (134601616162643) true).map Grid.toRows)
private def box12184_3_gram29_right : Option (Grid 12) := box12184_3_gram29_rightRows.map Grid.ofRows
private theorem box12184_3_gram29_right_eq : splitChild? row12184Orientation.signs box12184_3_gram23_right 0 0 0 5 (134601616162643) true = box12184_3_gram29_right := by decide +kernel

private def box12184_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram29_left.bind (run row12184Orientation.signs 32 0x4310409890b643a6b98686b5b675a6756375607590a485a380a3a983b073a053b0a293629062653264b140b1a8b084b032a05320612086b993b892b8a3b7b6a7b986b2a5b675a675b3756375b17582a3b073a653a253a05360536532405186b0b2a032a07130532051205410a3b7b0a5b3756375617580a3b173b073a253a0537053653232a0637021507130513021305320a3b7b375a253a0537053603240a132a051a05320a3b753b7b375a253a053b3a232505310b2a5a25332a051a0a250a130a0755310))).map Grid.toRows)
private def box12184_3_gram30_run0 : Option (Grid 12) := box12184_3_gram30_run0Rows.map Grid.ofRows
private theorem box12184_3_gram30_run0_eq : (box12184_3_gram29_left.bind (run row12184Orientation.signs 32 0x4310409890b643a6b98686b5b675a6756375607590a485a380a3a983b073a053b0a293629062653264b140b1a8b084b032a05320612086b993b892b8a3b7b6a7b986b2a5b675a675b3756375b17582a3b073a653a253a05360536532405186b0b2a032a07130532051205410a3b7b0a5b3756375617580a3b173b073a253a0537053653232a0637021507130513021305320a3b7b375a253a0537053603240a132a051a05320a3b753b7b375a253a053b3a232505310b2a5a25332a051a0a250a130a0755310)) = box12184_3_gram30_run0 := by decide +kernel

private def box12184_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram30_run0.bind (run row12184Orientation.signs 32 0x4310409890b643a6b98686b5b675a6756375607590a485a380a3a983b073a053b0a293629062653264b140b1a8b084b032a05320612086b993b892b8a3b7b6a7b986b2a5b675a675b3756375b17582a3b073a653a253a05360536532405186b0b2a032a07130532051205410a3b7b0a5b3756375617580a3b173b073a253a0537053653232a0))).map Grid.toRows)
private def box12184_3_gram30_run32 : Option (Grid 12) := box12184_3_gram30_run32Rows.map Grid.ofRows
private theorem box12184_3_gram30_run32_eq : (box12184_3_gram30_run0.bind (run row12184Orientation.signs 32 0x4310409890b643a6b98686b5b675a6756375607590a485a380a3a983b073a053b0a293629062653264b140b1a8b084b032a05320612086b993b892b8a3b7b6a7b986b2a5b675a675b3756375b17582a3b073a653a253a05360536532405186b0b2a032a07130532051205410a3b7b0a5b3756375617580a3b173b073a253a0537053653232a0)) = box12184_3_gram30_run32 := by decide +kernel

private def box12184_3_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram30_run32.bind (run row12184Orientation.signs 32 0x4310409890b643a6b98686b5b675a6756375607590a485a380a3a983b073a053b0a293629062653264b140b1a8b084b032a05320612086b993b892b8a3b7b6a7b986b2a5b675))).map Grid.toRows)
private def box12184_3_gram30_run64 : Option (Grid 12) := box12184_3_gram30_run64Rows.map Grid.ofRows
private theorem box12184_3_gram30_run64_eq : (box12184_3_gram30_run32.bind (run row12184Orientation.signs 32 0x4310409890b643a6b98686b5b675a6756375607590a485a380a3a983b073a053b0a293629062653264b140b1a8b084b032a05320612086b993b892b8a3b7b6a7b986b2a5b675)) = box12184_3_gram30_run64 := by decide +kernel

private def box12184_3_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram30_run64.bind (run row12184Orientation.signs 3 0x4310409890b6))).map Grid.toRows)
private def box12184_3_gram30_run96 : Option (Grid 12) := box12184_3_gram30_run96Rows.map Grid.ofRows
private theorem box12184_3_gram30_run96_eq : (box12184_3_gram30_run64.bind (run row12184Orientation.signs 3 0x4310409890b6)) = box12184_3_gram30_run96 := by decide +kernel

private theorem box12184_3_gram30_run : box12184_3_gram29_left.bind (run row12184Orientation.signs 99 0x4310409890b643a6b98686b5b675a6756375607590a485a380a3a983b073a053b0a293629062653264b140b1a8b084b032a05320612086b993b892b8a3b7b6a7b986b2a5b675a675b3756375b17582a3b073a653a253a05360536532405186b0b2a032a07130532051205410a3b7b0a5b3756375617580a3b173b073a253a0537053653232a0637021507130513021305320a3b7b375a253a0537053603240a132a051a05320a3b753b7b375a253a053b3a232505310b2a5a25332a051a0a250a130a0755310) = box12184_3_gram30_run96 :=
  run_from_eq row12184Orientation.signs 32 67 0x4310409890b643a6b98686b5b675a6756375607590a485a380a3a983b073a053b0a293629062653264b140b1a8b084b032a05320612086b993b892b8a3b7b6a7b986b2a5b675a675b3756375b17582a3b073a653a253a05360536532405186b0b2a032a07130532051205410a3b7b0a5b3756375617580a3b173b073a253a0537053653232a0637021507130513021305320a3b7b375a253a0537053603240a132a051a05320a3b753b7b375a253a053b3a232505310b2a5a25332a051a0a250a130a0755310 box12184_3_gram30_run0_eq (run_from_eq row12184Orientation.signs 32 35 0x4310409890b643a6b98686b5b675a6756375607590a485a380a3a983b073a053b0a293629062653264b140b1a8b084b032a05320612086b993b892b8a3b7b6a7b986b2a5b675a675b3756375b17582a3b073a653a253a05360536532405186b0b2a032a07130532051205410a3b7b0a5b3756375617580a3b173b073a253a0537053653232a0 box12184_3_gram30_run32_eq (run_from_eq row12184Orientation.signs 32 3 0x4310409890b643a6b98686b5b675a6756375607590a485a380a3a983b073a053b0a293629062653264b140b1a8b084b032a05320612086b993b892b8a3b7b6a7b986b2a5b675 box12184_3_gram30_run64_eq (box12184_3_gram30_run96_eq)))

def box12184_3_gram30 : Tree 12 := .close 99 0x4310409890b643a6b98686b5b675a6756375607590a485a380a3a983b073a053b0a293629062653264b140b1a8b084b032a05320612086b993b892b8a3b7b6a7b986b2a5b675a675b3756375b17582a3b073a653a253a05360536532405186b0b2a032a07130532051205410a3b7b0a5b3756375617580a3b173b073a253a0537053653232a0637021507130513021305320a3b7b375a253a0537053603240a132a051a05320a3b753b7b375a253a053b3a232505310b2a5a25332a051a0a250a130a0755310
private theorem box12184_3_gram30_checked : box12184_3_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram30_run (by decide +kernel)

private def box12184_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram29_right.bind (run row12184Orientation.signs 32 0x60536375653292b8b6a7b986b2a5a675637582a3607365326375653286b032a0b6a7a6756375a253a63265326375653232a063756532a3b753b7b3756375a253b3a26532904132a05310b2a5a25340a132a051a06370a250a1305310b0a5a0756075a05260525120))).map Grid.toRows)
private def box12184_3_gram31_run0 : Option (Grid 12) := box12184_3_gram31_run0Rows.map Grid.ofRows
private theorem box12184_3_gram31_run0_eq : (box12184_3_gram29_right.bind (run row12184Orientation.signs 32 0x60536375653292b8b6a7b986b2a5a675637582a3607365326375653286b032a0b6a7a6756375a253a63265326375653232a063756532a3b753b7b3756375a253b3a26532904132a05310b2a5a25340a132a051a06370a250a1305310b0a5a0756075a05260525120)) = box12184_3_gram31_run0 := by decide +kernel

private def box12184_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram31_run0.bind (run row12184Orientation.signs 20 0x60536375653292b8b6a7b986b2a5a675637582a3607365326375653286b032a0b6a7a6756375a253))).map Grid.toRows)
private def box12184_3_gram31_run32 : Option (Grid 12) := box12184_3_gram31_run32Rows.map Grid.ofRows
private theorem box12184_3_gram31_run32_eq : (box12184_3_gram31_run0.bind (run row12184Orientation.signs 20 0x60536375653292b8b6a7b986b2a5a675637582a3607365326375653286b032a0b6a7a6756375a253)) = box12184_3_gram31_run32 := by decide +kernel

private theorem box12184_3_gram31_run : box12184_3_gram29_right.bind (run row12184Orientation.signs 52 0x60536375653292b8b6a7b986b2a5a675637582a3607365326375653286b032a0b6a7a6756375a253a63265326375653232a063756532a3b753b7b3756375a253b3a26532904132a05310b2a5a25340a132a051a06370a250a1305310b0a5a0756075a05260525120) = box12184_3_gram31_run32 :=
  run_from_eq row12184Orientation.signs 32 20 0x60536375653292b8b6a7b986b2a5a675637582a3607365326375653286b032a0b6a7a6756375a253a63265326375653232a063756532a3b753b7b3756375a253b3a26532904132a05310b2a5a25340a132a051a06370a250a1305310b0a5a0756075a05260525120 box12184_3_gram31_run0_eq (box12184_3_gram31_run32_eq)

private def box12184_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram31_run32 0 0 0 7 (182293738467435) false).map Grid.toRows)
private def box12184_3_gram31_left : Option (Grid 12) := box12184_3_gram31_leftRows.map Grid.ofRows
private theorem box12184_3_gram31_left_eq : splitChild? row12184Orientation.signs box12184_3_gram31_run32 0 0 0 7 (182293738467435) false = box12184_3_gram31_left := by decide +kernel

private def box12184_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram31_run32 0 0 0 7 (182293738467435) true).map Grid.toRows)
private def box12184_3_gram31_right : Option (Grid 12) := box12184_3_gram31_rightRows.map Grid.ofRows
private theorem box12184_3_gram31_right_eq : splitChild? row12184Orientation.signs box12184_3_gram31_run32 0 0 0 7 (182293738467435) true = box12184_3_gram31_right := by decide +kernel

private def box12184_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram31_left.bind (run row12184Orientation.signs 16 0x92b8b986b2a582a380a3b073a253605332a0a3b7b3756375a253531051707130))).map Grid.toRows)
private def box12184_3_gram32_run0 : Option (Grid 12) := box12184_3_gram32_run0Rows.map Grid.ofRows
private theorem box12184_3_gram32_run0_eq : (box12184_3_gram31_left.bind (run row12184Orientation.signs 16 0x92b8b986b2a582a380a3b073a253605332a0a3b7b3756375a253531051707130)) = box12184_3_gram32_run0 := by decide +kernel

private theorem box12184_3_gram32_run : box12184_3_gram31_left.bind (run row12184Orientation.signs 16 0x92b8b986b2a582a380a3b073a253605332a0a3b7b3756375a253531051707130) = box12184_3_gram32_run0 :=
  box12184_3_gram32_run0_eq

private def box12184_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram32_run0 0 0 0 5 (146378951263243) false).map Grid.toRows)
private def box12184_3_gram32_left : Option (Grid 12) := box12184_3_gram32_leftRows.map Grid.ofRows
private theorem box12184_3_gram32_left_eq : splitChild? row12184Orientation.signs box12184_3_gram32_run0 0 0 0 5 (146378951263243) false = box12184_3_gram32_left := by decide +kernel

private def box12184_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram32_run0 0 0 0 5 (146378951263243) true).map Grid.toRows)
private def box12184_3_gram32_right : Option (Grid 12) := box12184_3_gram32_rightRows.map Grid.ofRows
private theorem box12184_3_gram32_right_eq : splitChild? row12184Orientation.signs box12184_3_gram32_run0 0 0 0 5 (146378951263243) true = box12184_3_gram32_right := by decide +kernel

private def box12184_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram32_left.bind (run row12184Orientation.signs 2 0x73505370))).map Grid.toRows)
private def box12184_3_gram33_run0 : Option (Grid 12) := box12184_3_gram33_run0Rows.map Grid.ofRows
private theorem box12184_3_gram33_run0_eq : (box12184_3_gram32_left.bind (run row12184Orientation.signs 2 0x73505370)) = box12184_3_gram33_run0 := by decide +kernel

private theorem box12184_3_gram33_run : box12184_3_gram32_left.bind (run row12184Orientation.signs 2 0x73505370) = box12184_3_gram33_run0 :=
  box12184_3_gram33_run0_eq

def box12184_3_gram33 : Tree 12 := .close 2 0x73505370
private theorem box12184_3_gram33_checked : box12184_3_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram33_run (by decide +kernel)

private def box12184_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram32_right.bind (run row12184Orientation.signs 32 0xb641b190b980649891b690b68496b986b675b175b07561b491a461a490a480a3b173b0736532b13240b140a186b084b064b0b2a032a0a9802150b130a1306130513086b9a3b7b6a7b2a5b0a5a675b3756375b175a0755173a25360539062a0526052653253705170))).map Grid.toRows)
private def box12184_3_gram34_run0 : Option (Grid 12) := box12184_3_gram34_run0Rows.map Grid.ofRows
private theorem box12184_3_gram34_run0_eq : (box12184_3_gram32_right.bind (run row12184Orientation.signs 32 0xb641b190b980649891b690b68496b986b675b175b07561b491a461a490a480a3b173b0736532b13240b140a186b084b064b0b2a032a0a9802150b130a1306130513086b9a3b7b6a7b2a5b0a5a675b3756375b175a0755173a25360539062a0526052653253705170)) = box12184_3_gram34_run0 := by decide +kernel

private def box12184_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram34_run0.bind (run row12184Orientation.signs 20 0xb641b190b980649891b690b68496b986b675b175b07561b491a461a490a480a3b173b0736532b132))).map Grid.toRows)
private def box12184_3_gram34_run32 : Option (Grid 12) := box12184_3_gram34_run32Rows.map Grid.ofRows
private theorem box12184_3_gram34_run32_eq : (box12184_3_gram34_run0.bind (run row12184Orientation.signs 20 0xb641b190b980649891b690b68496b986b675b175b07561b491a461a490a480a3b173b0736532b132)) = box12184_3_gram34_run32 := by decide +kernel

private theorem box12184_3_gram34_run : box12184_3_gram32_right.bind (run row12184Orientation.signs 52 0xb641b190b980649891b690b68496b986b675b175b07561b491a461a490a480a3b173b0736532b13240b140a186b084b064b0b2a032a0a9802150b130a1306130513086b9a3b7b6a7b2a5b0a5a675b3756375b175a0755173a25360539062a0526052653253705170) = box12184_3_gram34_run32 :=
  run_from_eq row12184Orientation.signs 32 20 0xb641b190b980649891b690b68496b986b675b175b07561b491a461a490a480a3b173b0736532b13240b140a186b084b064b0b2a032a0a9802150b130a1306130513086b9a3b7b6a7b2a5b0a5a675b3756375b175a0755173a25360539062a0526052653253705170 box12184_3_gram34_run0_eq (box12184_3_gram34_run32_eq)

def box12184_3_gram34 : Tree 12 := .close 52 0xb641b190b980649891b690b68496b986b675b175b07561b491a461a490a480a3b173b0736532b13240b140a186b084b064b0b2a032a0a9802150b130a1306130513086b9a3b7b6a7b2a5b0a5a675b3756375b175a0755173a25360539062a0526052653253705170
private theorem box12184_3_gram34_checked : box12184_3_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box12184_3_gram34_run (by decide +kernel)

def box12184_3_gram32 : Tree 12 := .split 16 0x92b8b986b2a582a380a3b073a253605332a0a3b7b3756375a253531051707130 0 5 (146378951263243) box12184_3_gram33 box12184_3_gram34
private theorem box12184_3_gram32_checked : box12184_3_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box12184_3_gram32_run box12184_3_gram32_left_eq box12184_3_gram32_right_eq box12184_3_gram33_checked box12184_3_gram34_checked

private def box12184_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram31_right.bind (run row12184Orientation.signs 32 0xa094906240b192316031a9806130213093b892b621b690b693a6b986b2a5a675637561b491a480a3b173b073a253b3a2b0a253629062653264b1903186b032a0a98086b993b892b8a3b7b6a7b986b2a5a675b3756375b175617591a480a3b173b073a253b3a253629062653286b064b053a082a032a0a9806370a130613086b9b6a7b986b0a5a6756375a075607580a35173a0739062653286b051707130))).map Grid.toRows)
private def box12184_3_gram35_run0 : Option (Grid 12) := box12184_3_gram35_run0Rows.map Grid.ofRows
private theorem box12184_3_gram35_run0_eq : (box12184_3_gram31_right.bind (run row12184Orientation.signs 32 0xa094906240b192316031a9806130213093b892b621b690b693a6b986b2a5a675637561b491a480a3b173b073a253b3a2b0a253629062653264b1903186b032a0a98086b993b892b8a3b7b6a7b986b2a5a675b3756375b175617591a480a3b173b073a253b3a253629062653286b064b053a082a032a0a9806370a130613086b9b6a7b986b0a5a6756375a075607580a35173a0739062653286b051707130)) = box12184_3_gram35_run0 := by decide +kernel

private def box12184_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram35_run0.bind (run row12184Orientation.signs 32 0xa094906240b192316031a9806130213093b892b621b690b693a6b986b2a5a675637561b491a480a3b173b073a253b3a2b0a253629062653264b1903186b032a0a98086b993b892b8a3b7b6a7b986b2a5a675b3756375b175617591a480a3))).map Grid.toRows)
private def box12184_3_gram35_run32 : Option (Grid 12) := box12184_3_gram35_run32Rows.map Grid.ofRows
private theorem box12184_3_gram35_run32_eq : (box12184_3_gram35_run0.bind (run row12184Orientation.signs 32 0xa094906240b192316031a9806130213093b892b621b690b693a6b986b2a5a675637561b491a480a3b173b073a253b3a2b0a253629062653264b1903186b032a0a98086b993b892b8a3b7b6a7b986b2a5a675b3756375b175617591a480a3)) = box12184_3_gram35_run32 := by decide +kernel

private def box12184_3_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram35_run32.bind (run row12184Orientation.signs 15 0xa094906240b192316031a9806130213093b892b621b690b693a6b986b2a5))).map Grid.toRows)
private def box12184_3_gram35_run64 : Option (Grid 12) := box12184_3_gram35_run64Rows.map Grid.ofRows
private theorem box12184_3_gram35_run64_eq : (box12184_3_gram35_run32.bind (run row12184Orientation.signs 15 0xa094906240b192316031a9806130213093b892b621b690b693a6b986b2a5)) = box12184_3_gram35_run64 := by decide +kernel

private theorem box12184_3_gram35_run : box12184_3_gram31_right.bind (run row12184Orientation.signs 79 0xa094906240b192316031a9806130213093b892b621b690b693a6b986b2a5a675637561b491a480a3b173b073a253b3a2b0a253629062653264b1903186b032a0a98086b993b892b8a3b7b6a7b986b2a5a675b3756375b175617591a480a3b173b073a253b3a253629062653286b064b053a082a032a0a9806370a130613086b9b6a7b986b0a5a6756375a075607580a35173a0739062653286b051707130) = box12184_3_gram35_run64 :=
  run_from_eq row12184Orientation.signs 32 47 0xa094906240b192316031a9806130213093b892b621b690b693a6b986b2a5a675637561b491a480a3b173b073a253b3a2b0a253629062653264b1903186b032a0a98086b993b892b8a3b7b6a7b986b2a5a675b3756375b175617591a480a3b173b073a253b3a253629062653286b064b053a082a032a0a9806370a130613086b9b6a7b986b0a5a6756375a075607580a35173a0739062653286b051707130 box12184_3_gram35_run0_eq (run_from_eq row12184Orientation.signs 32 15 0xa094906240b192316031a9806130213093b892b621b690b693a6b986b2a5a675637561b491a480a3b173b073a253b3a2b0a253629062653264b1903186b032a0a98086b993b892b8a3b7b6a7b986b2a5a675b3756375b175617591a480a3 box12184_3_gram35_run32_eq (box12184_3_gram35_run64_eq))

def box12184_3_gram35 : Tree 12 := .close 79 0xa094906240b192316031a9806130213093b892b621b690b693a6b986b2a5a675637561b491a480a3b173b073a253b3a2b0a253629062653264b1903186b032a0a98086b993b892b8a3b7b6a7b986b2a5a675b3756375b175617591a480a3b173b073a253b3a253629062653286b064b053a082a032a0a9806370a130613086b9b6a7b986b0a5a6756375a075607580a35173a0739062653286b051707130
private theorem box12184_3_gram35_checked : box12184_3_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box12184_3_gram35_run (by decide +kernel)

def box12184_3_gram31 : Tree 12 := .split 52 0x60536375653292b8b6a7b986b2a5a675637582a3607365326375653286b032a0b6a7a6756375a253a63265326375653232a063756532a3b753b7b3756375a253b3a26532904132a05310b2a5a25340a132a051a06370a250a1305310b0a5a0756075a05260525120 0 7 (182293738467435) box12184_3_gram32 box12184_3_gram35
private theorem box12184_3_gram31_checked : box12184_3_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram31_run box12184_3_gram31_left_eq box12184_3_gram31_right_eq box12184_3_gram32_checked box12184_3_gram35_checked

def box12184_3_gram29 : Tree 12 := .split 0 0x0 0 5 (134601616162643) box12184_3_gram30 box12184_3_gram31
private theorem box12184_3_gram29_checked : box12184_3_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram29_run box12184_3_gram29_left_eq box12184_3_gram29_right_eq box12184_3_gram30_checked box12184_3_gram31_checked

def box12184_3_gram23 : Tree 12 := .split 0 0x0 0 7 (159321850168625) box12184_3_gram24 box12184_3_gram29
theorem box12184_3_gram23_checked : box12184_3_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box12184_3_gram23_run box12184_3_gram23_left_eq box12184_3_gram23_right_eq box12184_3_gram24_checked box12184_3_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
