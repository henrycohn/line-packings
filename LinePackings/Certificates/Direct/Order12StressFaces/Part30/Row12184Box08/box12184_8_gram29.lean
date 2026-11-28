module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.Bounds

/-! # Gram checks for row 12184 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_8_gram29_run : box12184_8_gram28_left.bind (run row12184Orientation.signs 0 0x0) = box12184_8_gram28_left :=
  run_from_zero row12184Orientation.signs 0 box12184_8_gram28_left

private def box12184_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram28_left 0 0 0 7 (161973164625161) false).map Grid.toRows)
private def box12184_8_gram29_left : Option (Grid 12) := box12184_8_gram29_leftRows.map Grid.ofRows
private theorem box12184_8_gram29_left_eq : splitChild? row12184Orientation.signs box12184_8_gram28_left 0 0 0 7 (161973164625161) false = box12184_8_gram29_left := by decide +kernel

private def box12184_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram28_left 0 0 0 7 (161973164625161) true).map Grid.toRows)
private def box12184_8_gram29_right : Option (Grid 12) := box12184_8_gram29_rightRows.map Grid.ofRows
private theorem box12184_8_gram29_right_eq : splitChild? row12184Orientation.signs box12184_8_gram28_left 0 0 0 7 (161973164625161) true = box12184_8_gram29_right := by decide +kernel

private theorem box12184_8_gram30_run : box12184_8_gram29_left.bind (run row12184Orientation.signs 0 0x0) = box12184_8_gram29_left :=
  run_from_zero row12184Orientation.signs 0 box12184_8_gram29_left

private def box12184_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram29_left 0 0 0 5 (137782141837352) false).map Grid.toRows)
private def box12184_8_gram30_left : Option (Grid 12) := box12184_8_gram30_leftRows.map Grid.ofRows
private theorem box12184_8_gram30_left_eq : splitChild? row12184Orientation.signs box12184_8_gram29_left 0 0 0 5 (137782141837352) false = box12184_8_gram30_left := by decide +kernel

private def box12184_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram29_left 0 0 0 5 (137782141837352) true).map Grid.toRows)
private def box12184_8_gram30_right : Option (Grid 12) := box12184_8_gram30_rightRows.map Grid.ofRows
private theorem box12184_8_gram30_right_eq : splitChild? row12184Orientation.signs box12184_8_gram29_left 0 0 0 5 (137782141837352) true = box12184_8_gram30_right := by decide +kernel

private def box12184_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram30_left.bind (run row12184Orientation.signs 7 0x7053537070535310512021707250))).map Grid.toRows)
private def box12184_8_gram31_run0 : Option (Grid 12) := box12184_8_gram31_run0Rows.map Grid.ofRows
private theorem box12184_8_gram31_run0_eq : (box12184_8_gram30_left.bind (run row12184Orientation.signs 7 0x7053537070535310512021707250)) = box12184_8_gram31_run0 := by decide +kernel

private theorem box12184_8_gram31_run : box12184_8_gram30_left.bind (run row12184Orientation.signs 7 0x7053537070535310512021707250) = box12184_8_gram31_run0 :=
  box12184_8_gram31_run0_eq

def box12184_8_gram31 : Tree 12 := .close 7 0x7053537070535310512021707250
private theorem box12184_8_gram31_checked : box12184_8_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram31_run (by decide +kernel)

private def box12184_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram30_right.bind (run row12184Orientation.signs 5 0x5310b0a5a075a0525120))).map Grid.toRows)
private def box12184_8_gram32_run0 : Option (Grid 12) := box12184_8_gram32_run0Rows.map Grid.ofRows
private theorem box12184_8_gram32_run0_eq : (box12184_8_gram30_right.bind (run row12184Orientation.signs 5 0x5310b0a5a075a0525120)) = box12184_8_gram32_run0 := by decide +kernel

private theorem box12184_8_gram32_run : box12184_8_gram30_right.bind (run row12184Orientation.signs 5 0x5310b0a5a075a0525120) = box12184_8_gram32_run0 :=
  box12184_8_gram32_run0_eq

private def box12184_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram32_run0 0 0 0 7 (139403343787288) false).map Grid.toRows)
private def box12184_8_gram32_left : Option (Grid 12) := box12184_8_gram32_leftRows.map Grid.ofRows
private theorem box12184_8_gram32_left_eq : splitChild? row12184Orientation.signs box12184_8_gram32_run0 0 0 0 7 (139403343787288) false = box12184_8_gram32_left := by decide +kernel

private def box12184_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram32_run0 0 0 0 7 (139403343787288) true).map Grid.toRows)
private def box12184_8_gram32_right : Option (Grid 12) := box12184_8_gram32_rightRows.map Grid.ofRows
private theorem box12184_8_gram32_right_eq : splitChild? row12184Orientation.signs box12184_8_gram32_run0 0 0 0 7 (139403343787288) true = box12184_8_gram32_right := by decide +kernel

private def box12184_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram32_left.bind (run row12184Orientation.signs 6 0x30b7b3a5b075507370535370))).map Grid.toRows)
private def box12184_8_gram33_run0 : Option (Grid 12) := box12184_8_gram33_run0Rows.map Grid.ofRows
private theorem box12184_8_gram33_run0_eq : (box12184_8_gram32_left.bind (run row12184Orientation.signs 6 0x30b7b3a5b075507370535370)) = box12184_8_gram33_run0 := by decide +kernel

private theorem box12184_8_gram33_run : box12184_8_gram32_left.bind (run row12184Orientation.signs 6 0x30b7b3a5b075507370535370) = box12184_8_gram33_run0 :=
  box12184_8_gram33_run0_eq

def box12184_8_gram33 : Tree 12 := .close 6 0x30b7b3a5b075507370535370
private theorem box12184_8_gram33_checked : box12184_8_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram33_run (by decide +kernel)

private def box12184_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram32_right.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a6756075653264b140b186b084b03250531086b9b6a7b986a6756375b1756175607561a4b183a1838173b07360735073653240b14051a8b087b086b0b170325051305310a3b7b6a7a675b3756375b075a075b0735073a65360526532513253705170217072503250b130613053b7b3a7a3756375b075517350737253b3a2653232a063705370a2505310a075607551707130))).map Grid.toRows)
private def box12184_8_gram34_run0 : Option (Grid 12) := box12184_8_gram34_run0Rows.map Grid.ofRows
private theorem box12184_8_gram34_run0_eq : (box12184_8_gram32_right.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a6756075653264b140b186b084b03250531086b9b6a7b986a6756375b1756175607561a4b183a1838173b07360735073653240b14051a8b087b086b0b170325051305310a3b7b6a7a675b3756375b075a075b0735073a65360526532513253705170217072503250b130613053b7b3a7a3756375b075517350737253b3a2653232a063705370a2505310a075607551707130)) = box12184_8_gram34_run0 := by decide +kernel

private def box12184_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram34_run0.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a6756075653264b140b186b084b03250531086b9b6a7b986a6756375b1756175607561a4b183a1838173b07360735073653240b14051a8b087b086b0b170325051305310a3b7b6a7a675b3756375b075a075))).map Grid.toRows)
private def box12184_8_gram34_run32 : Option (Grid 12) := box12184_8_gram34_run32Rows.map Grid.ofRows
private theorem box12184_8_gram34_run32_eq : (box12184_8_gram34_run0.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a6756075653264b140b186b084b03250531086b9b6a7b986a6756375b1756175607561a4b183a1838173b07360735073653240b14051a8b087b086b0b170325051305310a3b7b6a7a675b3756375b075a075)) = box12184_8_gram34_run32 := by decide +kernel

private def box12184_8_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram34_run32.bind (run row12184Orientation.signs 13 0xb6406498b6a78496a6756075653264b140b186b084b032505310))).map Grid.toRows)
private def box12184_8_gram34_run64 : Option (Grid 12) := box12184_8_gram34_run64Rows.map Grid.ofRows
private theorem box12184_8_gram34_run64_eq : (box12184_8_gram34_run32.bind (run row12184Orientation.signs 13 0xb6406498b6a78496a6756075653264b140b186b084b032505310)) = box12184_8_gram34_run64 := by decide +kernel

private theorem box12184_8_gram34_run : box12184_8_gram32_right.bind (run row12184Orientation.signs 77 0xb6406498b6a78496a6756075653264b140b186b084b03250531086b9b6a7b986a6756375b1756175607561a4b183a1838173b07360735073653240b14051a8b087b086b0b170325051305310a3b7b6a7a675b3756375b075a075b0735073a65360526532513253705170217072503250b130613053b7b3a7a3756375b075517350737253b3a2653232a063705370a2505310a075607551707130) = box12184_8_gram34_run64 :=
  run_from_eq row12184Orientation.signs 32 45 0xb6406498b6a78496a6756075653264b140b186b084b03250531086b9b6a7b986a6756375b1756175607561a4b183a1838173b07360735073653240b14051a8b087b086b0b170325051305310a3b7b6a7a675b3756375b075a075b0735073a65360526532513253705170217072503250b130613053b7b3a7a3756375b075517350737253b3a2653232a063705370a2505310a075607551707130 box12184_8_gram34_run0_eq (run_from_eq row12184Orientation.signs 32 13 0xb6406498b6a78496a6756075653264b140b186b084b03250531086b9b6a7b986a6756375b1756175607561a4b183a1838173b07360735073653240b14051a8b087b086b0b170325051305310a3b7b6a7a675b3756375b075a075 box12184_8_gram34_run32_eq (box12184_8_gram34_run64_eq))

def box12184_8_gram34 : Tree 12 := .close 77 0xb6406498b6a78496a6756075653264b140b186b084b03250531086b9b6a7b986a6756375b1756175607561a4b183a1838173b07360735073653240b14051a8b087b086b0b170325051305310a3b7b6a7a675b3756375b075a075b0735073a65360526532513253705170217072503250b130613053b7b3a7a3756375b075517350737253b3a2653232a063705370a2505310a075607551707130
private theorem box12184_8_gram34_checked : box12184_8_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram34_run (by decide +kernel)

def box12184_8_gram32 : Tree 12 := .split 5 0x5310b0a5a075a0525120 0 7 (139403343787288) box12184_8_gram33 box12184_8_gram34
private theorem box12184_8_gram32_checked : box12184_8_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram32_run box12184_8_gram32_left_eq box12184_8_gram32_right_eq box12184_8_gram33_checked box12184_8_gram34_checked

def box12184_8_gram30 : Tree 12 := .split 0 0x0 0 5 (137782141837352) box12184_8_gram31 box12184_8_gram32
private theorem box12184_8_gram30_checked : box12184_8_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box12184_8_gram30_run box12184_8_gram30_left_eq box12184_8_gram30_right_eq box12184_8_gram31_checked box12184_8_gram32_checked

private theorem box12184_8_gram35_run : box12184_8_gram29_right.bind (run row12184Orientation.signs 0 0x0) = box12184_8_gram29_right :=
  run_from_zero row12184Orientation.signs 0 box12184_8_gram29_right

private def box12184_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram29_right 0 0 0 5 (137782141837352) false).map Grid.toRows)
private def box12184_8_gram35_left : Option (Grid 12) := box12184_8_gram35_leftRows.map Grid.ofRows
private theorem box12184_8_gram35_left_eq : splitChild? row12184Orientation.signs box12184_8_gram29_right 0 0 0 5 (137782141837352) false = box12184_8_gram35_left := by decide +kernel

private def box12184_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram29_right 0 0 0 5 (137782141837352) true).map Grid.toRows)
private def box12184_8_gram35_right : Option (Grid 12) := box12184_8_gram35_rightRows.map Grid.ofRows
private theorem box12184_8_gram35_right_eq : splitChild? row12184Orientation.signs box12184_8_gram29_right 0 0 0 5 (137782141837352) true = box12184_8_gram35_right := by decide +kernel

private def box12184_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram35_left.bind (run row12184Orientation.signs 32 0x92b8a3b7b6a7b986b2a5a675b375637582a3b263a253a05370536053653286b032a021305320a3b7b6a7b0a5a675b3756375b175a253a053a632653232a05320a3b7b375637580a3b073a253a053653232a05320a3b7b3756375a253a053653232a063705320a3b7b375a253a0536032405132a0215051305320a3b7b375a253a05332a051a0a1305320a253a05332a05320a3b7b375a253a05332a05320a3b7b375a25332a053b7b3a5a2533250531032a051a0a250a130a075))).map Grid.toRows)
private def box12184_8_gram36_run0 : Option (Grid 12) := box12184_8_gram36_run0Rows.map Grid.ofRows
private theorem box12184_8_gram36_run0_eq : (box12184_8_gram35_left.bind (run row12184Orientation.signs 32 0x92b8a3b7b6a7b986b2a5a675b375637582a3b263a253a05370536053653286b032a021305320a3b7b6a7b0a5a675b3756375b175a253a053a632653232a05320a3b7b375637580a3b073a253a053653232a05320a3b7b3756375a253a053653232a063705320a3b7b375a253a0536032405132a0215051305320a3b7b375a253a05332a051a0a1305320a253a05332a05320a3b7b375a253a05332a05320a3b7b375a25332a053b7b3a5a2533250531032a051a0a250a130a075)) = box12184_8_gram36_run0 := by decide +kernel

private def box12184_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram36_run0.bind (run row12184Orientation.signs 32 0x92b8a3b7b6a7b986b2a5a675b375637582a3b263a253a05370536053653286b032a021305320a3b7b6a7b0a5a675b3756375b175a253a053a632653232a05320a3b7b375637580a3b073a253a053653232a05320a3b7b3756375a253a053653232a063705320a3b7b375a253a0536032405132a0215051305320))).map Grid.toRows)
private def box12184_8_gram36_run32 : Option (Grid 12) := box12184_8_gram36_run32Rows.map Grid.ofRows
private theorem box12184_8_gram36_run32_eq : (box12184_8_gram36_run0.bind (run row12184Orientation.signs 32 0x92b8a3b7b6a7b986b2a5a675b375637582a3b263a253a05370536053653286b032a021305320a3b7b6a7b0a5a675b3756375b175a253a053a632653232a05320a3b7b375637580a3b073a253a053653232a05320a3b7b3756375a253a053653232a063705320a3b7b375a253a0536032405132a0215051305320)) = box12184_8_gram36_run32 := by decide +kernel

private def box12184_8_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram36_run32.bind (run row12184Orientation.signs 29 0x92b8a3b7b6a7b986b2a5a675b375637582a3b263a253a05370536053653286b032a021305320a3b7b6a7b0a5a675b3756375b175a253a053a632))).map Grid.toRows)
private def box12184_8_gram36_run64 : Option (Grid 12) := box12184_8_gram36_run64Rows.map Grid.ofRows
private theorem box12184_8_gram36_run64_eq : (box12184_8_gram36_run32.bind (run row12184Orientation.signs 29 0x92b8a3b7b6a7b986b2a5a675b375637582a3b263a253a05370536053653286b032a021305320a3b7b6a7b0a5a675b3756375b175a253a053a632)) = box12184_8_gram36_run64 := by decide +kernel

private theorem box12184_8_gram36_run : box12184_8_gram35_left.bind (run row12184Orientation.signs 93 0x92b8a3b7b6a7b986b2a5a675b375637582a3b263a253a05370536053653286b032a021305320a3b7b6a7b0a5a675b3756375b175a253a053a632653232a05320a3b7b375637580a3b073a253a053653232a05320a3b7b3756375a253a053653232a063705320a3b7b375a253a0536032405132a0215051305320a3b7b375a253a05332a051a0a1305320a253a05332a05320a3b7b375a253a05332a05320a3b7b375a25332a053b7b3a5a2533250531032a051a0a250a130a075) = box12184_8_gram36_run64 :=
  run_from_eq row12184Orientation.signs 32 61 0x92b8a3b7b6a7b986b2a5a675b375637582a3b263a253a05370536053653286b032a021305320a3b7b6a7b0a5a675b3756375b175a253a053a632653232a05320a3b7b375637580a3b073a253a053653232a05320a3b7b3756375a253a053653232a063705320a3b7b375a253a0536032405132a0215051305320a3b7b375a253a05332a051a0a1305320a253a05332a05320a3b7b375a253a05332a05320a3b7b375a25332a053b7b3a5a2533250531032a051a0a250a130a075 box12184_8_gram36_run0_eq (run_from_eq row12184Orientation.signs 32 29 0x92b8a3b7b6a7b986b2a5a675b375637582a3b263a253a05370536053653286b032a021305320a3b7b6a7b0a5a675b3756375b175a253a053a632653232a05320a3b7b375637580a3b073a253a053653232a05320a3b7b3756375a253a053653232a063705320a3b7b375a253a0536032405132a0215051305320 box12184_8_gram36_run32_eq (box12184_8_gram36_run64_eq))

private def box12184_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram36_run64 0 0 0 7 (185290767961933) false).map Grid.toRows)
private def box12184_8_gram36_left : Option (Grid 12) := box12184_8_gram36_leftRows.map Grid.ofRows
private theorem box12184_8_gram36_left_eq : splitChild? row12184Orientation.signs box12184_8_gram36_run64 0 0 0 7 (185290767961933) false = box12184_8_gram36_left := by decide +kernel

private def box12184_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram36_run64 0 0 0 7 (185290767961933) true).map Grid.toRows)
private def box12184_8_gram36_right : Option (Grid 12) := box12184_8_gram36_rightRows.map Grid.ofRows
private theorem box12184_8_gram36_right_eq : splitChild? row12184Orientation.signs box12184_8_gram36_run64 0 0 0 7 (185290767961933) true = box12184_8_gram36_right := by decide +kernel

private def box12184_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram36_left.bind (run row12184Orientation.signs 4 0x3075507370535370))).map Grid.toRows)
private def box12184_8_gram37_run0 : Option (Grid 12) := box12184_8_gram37_run0Rows.map Grid.ofRows
private theorem box12184_8_gram37_run0_eq : (box12184_8_gram36_left.bind (run row12184Orientation.signs 4 0x3075507370535370)) = box12184_8_gram37_run0 := by decide +kernel

private theorem box12184_8_gram37_run : box12184_8_gram36_left.bind (run row12184Orientation.signs 4 0x3075507370535370) = box12184_8_gram37_run0 :=
  box12184_8_gram37_run0_eq

def box12184_8_gram37 : Tree 12 := .close 4 0x3075507370535370
private theorem box12184_8_gram37_checked : box12184_8_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram37_run (by decide +kernel)

private def box12184_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram36_right.bind (run row12184Orientation.signs 32 0x30414398409890b6936580a3b0736053b0526532a8b084a032a0b9805320a3b7b6a795b690b6b2a5a675b3756375b06580a3b073b263a2536053653240b19041a8b032a0b9805320b6a7b986a675b3756375b175b06591a480a3b073a253605390626532a13240b186b032a0a98021305320512092b8a3b7b6a7b2a5a675b3756375b175a075b06582a380a3b173b073a073a25360539062653232a07130213053205120))).map Grid.toRows)
private def box12184_8_gram38_run0 : Option (Grid 12) := box12184_8_gram38_run0Rows.map Grid.ofRows
private theorem box12184_8_gram38_run0_eq : (box12184_8_gram36_right.bind (run row12184Orientation.signs 32 0x30414398409890b6936580a3b0736053b0526532a8b084a032a0b9805320a3b7b6a795b690b6b2a5a675b3756375b06580a3b073b263a2536053653240b19041a8b032a0b9805320b6a7b986a675b3756375b175b06591a480a3b073a253605390626532a13240b186b032a0a98021305320512092b8a3b7b6a7b2a5a675b3756375b175a075b06582a380a3b173b073a073a25360539062653232a07130213053205120)) = box12184_8_gram38_run0 := by decide +kernel

private def box12184_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram38_run0.bind (run row12184Orientation.signs 32 0x30414398409890b6936580a3b0736053b0526532a8b084a032a0b9805320a3b7b6a795b690b6b2a5a675b3756375b06580a3b073b263a2536053653240b19041a8b032a0b9805320b6a7b986a675b3756375b175b06591a480a3b073a253605390626532))).map Grid.toRows)
private def box12184_8_gram38_run32 : Option (Grid 12) := box12184_8_gram38_run32Rows.map Grid.ofRows
private theorem box12184_8_gram38_run32_eq : (box12184_8_gram38_run0.bind (run row12184Orientation.signs 32 0x30414398409890b6936580a3b0736053b0526532a8b084a032a0b9805320a3b7b6a795b690b6b2a5a675b3756375b06580a3b073b263a2536053653240b19041a8b032a0b9805320b6a7b986a675b3756375b175b06591a480a3b073a253605390626532)) = box12184_8_gram38_run32 := by decide +kernel

private def box12184_8_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram38_run32.bind (run row12184Orientation.signs 18 0x30414398409890b6936580a3b0736053b0526532a8b084a032a0b9805320a3b7b6a795b6))).map Grid.toRows)
private def box12184_8_gram38_run64 : Option (Grid 12) := box12184_8_gram38_run64Rows.map Grid.ofRows
private theorem box12184_8_gram38_run64_eq : (box12184_8_gram38_run32.bind (run row12184Orientation.signs 18 0x30414398409890b6936580a3b0736053b0526532a8b084a032a0b9805320a3b7b6a795b6)) = box12184_8_gram38_run64 := by decide +kernel

private theorem box12184_8_gram38_run : box12184_8_gram36_right.bind (run row12184Orientation.signs 82 0x30414398409890b6936580a3b0736053b0526532a8b084a032a0b9805320a3b7b6a795b690b6b2a5a675b3756375b06580a3b073b263a2536053653240b19041a8b032a0b9805320b6a7b986a675b3756375b175b06591a480a3b073a253605390626532a13240b186b032a0a98021305320512092b8a3b7b6a7b2a5a675b3756375b175a075b06582a380a3b173b073a073a25360539062653232a07130213053205120) = box12184_8_gram38_run64 :=
  run_from_eq row12184Orientation.signs 32 50 0x30414398409890b6936580a3b0736053b0526532a8b084a032a0b9805320a3b7b6a795b690b6b2a5a675b3756375b06580a3b073b263a2536053653240b19041a8b032a0b9805320b6a7b986a675b3756375b175b06591a480a3b073a253605390626532a13240b186b032a0a98021305320512092b8a3b7b6a7b2a5a675b3756375b175a075b06582a380a3b173b073a073a25360539062653232a07130213053205120 box12184_8_gram38_run0_eq (run_from_eq row12184Orientation.signs 32 18 0x30414398409890b6936580a3b0736053b0526532a8b084a032a0b9805320a3b7b6a795b690b6b2a5a675b3756375b06580a3b073b263a2536053653240b19041a8b032a0b9805320b6a7b986a675b3756375b175b06591a480a3b073a253605390626532 box12184_8_gram38_run32_eq (box12184_8_gram38_run64_eq))

def box12184_8_gram38 : Tree 12 := .close 82 0x30414398409890b6936580a3b0736053b0526532a8b084a032a0b9805320a3b7b6a795b690b6b2a5a675b3756375b06580a3b073b263a2536053653240b19041a8b032a0b9805320b6a7b986a675b3756375b175b06591a480a3b073a253605390626532a13240b186b032a0a98021305320512092b8a3b7b6a7b2a5a675b3756375b175a075b06582a380a3b173b073a073a25360539062653232a07130213053205120
private theorem box12184_8_gram38_checked : box12184_8_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram38_run (by decide +kernel)

def box12184_8_gram36 : Tree 12 := .split 93 0x92b8a3b7b6a7b986b2a5a675b375637582a3b263a253a05370536053653286b032a021305320a3b7b6a7b0a5a675b3756375b175a253a053a632653232a05320a3b7b375637580a3b073a253a053653232a05320a3b7b3756375a253a053653232a063705320a3b7b375a253a0536032405132a0215051305320a3b7b375a253a05332a051a0a1305320a253a05332a05320a3b7b375a253a05332a05320a3b7b375a25332a053b7b3a5a2533250531032a051a0a250a130a075 0 7 (185290767961933) box12184_8_gram37 box12184_8_gram38
private theorem box12184_8_gram36_checked : box12184_8_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box12184_8_gram36_run box12184_8_gram36_left_eq box12184_8_gram36_right_eq box12184_8_gram37_checked box12184_8_gram38_checked

private def box12184_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram35_right.bind (run row12184Orientation.signs 18 0xa3b753b7b375a253b3a232a0b2a5a25353a0531032a051a0a250a130a0756075a0526052))).map Grid.toRows)
private def box12184_8_gram39_run0 : Option (Grid 12) := box12184_8_gram39_run0Rows.map Grid.ofRows
private theorem box12184_8_gram39_run0_eq : (box12184_8_gram35_right.bind (run row12184Orientation.signs 18 0xa3b753b7b375a253b3a232a0b2a5a25353a0531032a051a0a250a130a0756075a0526052)) = box12184_8_gram39_run0 := by decide +kernel

private theorem box12184_8_gram39_run : box12184_8_gram35_right.bind (run row12184Orientation.signs 18 0xa3b753b7b375a253b3a232a0b2a5a25353a0531032a051a0a250a130a0756075a0526052) = box12184_8_gram39_run0 :=
  box12184_8_gram39_run0_eq

private def box12184_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram39_run0 0 0 0 7 (184542985463034) false).map Grid.toRows)
private def box12184_8_gram39_left : Option (Grid 12) := box12184_8_gram39_leftRows.map Grid.ofRows
private theorem box12184_8_gram39_left_eq : splitChild? row12184Orientation.signs box12184_8_gram39_run0 0 0 0 7 (184542985463034) false = box12184_8_gram39_left := by decide +kernel

private def box12184_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram39_run0 0 0 0 7 (184542985463034) true).map Grid.toRows)
private def box12184_8_gram39_right : Option (Grid 12) := box12184_8_gram39_rightRows.map Grid.ofRows
private theorem box12184_8_gram39_right_eq : splitChild? row12184Orientation.signs box12184_8_gram39_run0 0 0 0 7 (184542985463034) true = box12184_8_gram39_right := by decide +kernel

private def box12184_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram39_left.bind (run row12184Orientation.signs 5 0xa6b5b073653263707130))).map Grid.toRows)
private def box12184_8_gram40_run0 : Option (Grid 12) := box12184_8_gram40_run0Rows.map Grid.ofRows
private theorem box12184_8_gram40_run0_eq : (box12184_8_gram39_left.bind (run row12184Orientation.signs 5 0xa6b5b073653263707130)) = box12184_8_gram40_run0 := by decide +kernel

private theorem box12184_8_gram40_run : box12184_8_gram39_left.bind (run row12184Orientation.signs 5 0xa6b5b073653263707130) = box12184_8_gram40_run0 :=
  box12184_8_gram40_run0_eq

private def box12184_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram40_run0 0 0 0 5 (149337252581278) false).map Grid.toRows)
private def box12184_8_gram40_left : Option (Grid 12) := box12184_8_gram40_leftRows.map Grid.ofRows
private theorem box12184_8_gram40_left_eq : splitChild? row12184Orientation.signs box12184_8_gram40_run0 0 0 0 5 (149337252581278) false = box12184_8_gram40_left := by decide +kernel

private def box12184_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram40_run0 0 0 0 5 (149337252581278) true).map Grid.toRows)
private def box12184_8_gram40_right : Option (Grid 12) := box12184_8_gram40_rightRows.map Grid.ofRows
private theorem box12184_8_gram40_right_eq : splitChild? row12184Orientation.signs box12184_8_gram40_run0 0 0 0 5 (149337252581278) true = box12184_8_gram40_right := by decide +kernel

private def box12184_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram40_left.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a675653240b186b084b064b032a086b9b6a7a675b07580a3b173b073a2536053653240b140a13250b130b0a5b375a3756375b175a075537051305310))).map Grid.toRows)
private def box12184_8_gram41_run0 : Option (Grid 12) := box12184_8_gram41_run0Rows.map Grid.ofRows
private theorem box12184_8_gram41_run0_eq : (box12184_8_gram40_left.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a675653240b186b084b064b032a086b9b6a7a675b07580a3b173b073a2536053653240b140a13250b130b0a5b375a3756375b175a075537051305310)) = box12184_8_gram41_run0 := by decide +kernel

private def box12184_8_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram41_run0.bind (run row12184Orientation.signs 2 0xb6406498))).map Grid.toRows)
private def box12184_8_gram41_run32 : Option (Grid 12) := box12184_8_gram41_run32Rows.map Grid.ofRows
private theorem box12184_8_gram41_run32_eq : (box12184_8_gram41_run0.bind (run row12184Orientation.signs 2 0xb6406498)) = box12184_8_gram41_run32 := by decide +kernel

private theorem box12184_8_gram41_run : box12184_8_gram40_left.bind (run row12184Orientation.signs 34 0xb6406498b6a78496a675653240b186b084b064b032a086b9b6a7a675b07580a3b173b073a2536053653240b140a13250b130b0a5b375a3756375b175a075537051305310) = box12184_8_gram41_run32 :=
  run_from_eq row12184Orientation.signs 32 2 0xb6406498b6a78496a675653240b186b084b064b032a086b9b6a7a675b07580a3b173b073a2536053653240b140a13250b130b0a5b375a3756375b175a075537051305310 box12184_8_gram41_run0_eq (box12184_8_gram41_run32_eq)

def box12184_8_gram41 : Tree 12 := .close 34 0xb6406498b6a78496a675653240b186b084b064b032a086b9b6a7a675b07580a3b173b073a2536053653240b140a13250b130b0a5b375a3756375b175a075537051305310
private theorem box12184_8_gram41_checked : box12184_8_gram41.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram41_run (by decide +kernel)

private def box12184_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram40_right.bind (run row12184Orientation.signs 32 0x109881b791b690b6b196819687b591a461a490a486b085a0b980a980a13061306498b6a785b690b68496b986a675637587b380a3b173b073906265329041a8b086b064b084a053a086b992b8a3b7b6a7b986b2a5a675b375637591a480a3b073653240a1a8b086b053a082a032a0b1a06370a250a130a3b7b6a7b0a5a675b375a0756075a052605265325310))).map Grid.toRows)
private def box12184_8_gram42_run0 : Option (Grid 12) := box12184_8_gram42_run0Rows.map Grid.ofRows
private theorem box12184_8_gram42_run0_eq : (box12184_8_gram40_right.bind (run row12184Orientation.signs 32 0x109881b791b690b6b196819687b591a461a490a486b085a0b980a980a13061306498b6a785b690b68496b986a675637587b380a3b173b073906265329041a8b086b064b084a053a086b992b8a3b7b6a7b986b2a5a675b375637591a480a3b073653240a1a8b086b053a082a032a0b1a06370a250a130a3b7b6a7b0a5a675b375a0756075a052605265325310)) = box12184_8_gram42_run0 := by decide +kernel

private def box12184_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram42_run0.bind (run row12184Orientation.signs 32 0x109881b791b690b6b196819687b591a461a490a486b085a0b980a980a13061306498b6a785b690b68496b986a675637587b380a3b173b073906265329041a8b086b064b084a053a086b992b8))).map Grid.toRows)
private def box12184_8_gram42_run32 : Option (Grid 12) := box12184_8_gram42_run32Rows.map Grid.ofRows
private theorem box12184_8_gram42_run32_eq : (box12184_8_gram42_run0.bind (run row12184Orientation.signs 32 0x109881b791b690b6b196819687b591a461a490a486b085a0b980a980a13061306498b6a785b690b68496b986a675637587b380a3b173b073906265329041a8b086b064b084a053a086b992b8)) = box12184_8_gram42_run32 := by decide +kernel

private def box12184_8_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram42_run32.bind (run row12184Orientation.signs 6 0x109881b791b690b6b1968196))).map Grid.toRows)
private def box12184_8_gram42_run64 : Option (Grid 12) := box12184_8_gram42_run64Rows.map Grid.ofRows
private theorem box12184_8_gram42_run64_eq : (box12184_8_gram42_run32.bind (run row12184Orientation.signs 6 0x109881b791b690b6b1968196)) = box12184_8_gram42_run64 := by decide +kernel

private theorem box12184_8_gram42_run : box12184_8_gram40_right.bind (run row12184Orientation.signs 70 0x109881b791b690b6b196819687b591a461a490a486b085a0b980a980a13061306498b6a785b690b68496b986a675637587b380a3b173b073906265329041a8b086b064b084a053a086b992b8a3b7b6a7b986b2a5a675b375637591a480a3b073653240a1a8b086b053a082a032a0b1a06370a250a130a3b7b6a7b0a5a675b375a0756075a052605265325310) = box12184_8_gram42_run64 :=
  run_from_eq row12184Orientation.signs 32 38 0x109881b791b690b6b196819687b591a461a490a486b085a0b980a980a13061306498b6a785b690b68496b986a675637587b380a3b173b073906265329041a8b086b064b084a053a086b992b8a3b7b6a7b986b2a5a675b375637591a480a3b073653240a1a8b086b053a082a032a0b1a06370a250a130a3b7b6a7b0a5a675b375a0756075a052605265325310 box12184_8_gram42_run0_eq (run_from_eq row12184Orientation.signs 32 6 0x109881b791b690b6b196819687b591a461a490a486b085a0b980a980a13061306498b6a785b690b68496b986a675637587b380a3b173b073906265329041a8b086b064b084a053a086b992b8 box12184_8_gram42_run32_eq (box12184_8_gram42_run64_eq))

def box12184_8_gram42 : Tree 12 := .close 70 0x109881b791b690b6b196819687b591a461a490a486b085a0b980a980a13061306498b6a785b690b68496b986a675637587b380a3b173b073906265329041a8b086b064b084a053a086b992b8a3b7b6a7b986b2a5a675b375637591a480a3b073653240a1a8b086b053a082a032a0b1a06370a250a130a3b7b6a7b0a5a675b375a0756075a052605265325310
private theorem box12184_8_gram42_checked : box12184_8_gram42.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram42_run (by decide +kernel)

def box12184_8_gram40 : Tree 12 := .split 5 0xa6b5b073653263707130 0 5 (149337252581278) box12184_8_gram41 box12184_8_gram42
private theorem box12184_8_gram40_checked : box12184_8_gram40.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box12184_8_gram40_run box12184_8_gram40_left_eq box12184_8_gram40_right_eq box12184_8_gram41_checked box12184_8_gram42_checked

private def box12184_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram39_right.bind (run row12184Orientation.signs 32 0x619881b791b6b196819687b561b491a4b173b1a286b064b085a021a0b980a980a1306130213086b9a3b7b6a785b6b986b2a5a675b3756375b175b075a07580a35173b263a253b0a250a2536290626532b132a8b086b087a0b2a032a086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a07582a380a3a653a25350a25362653240a1a8b086b053a0b2a082a032a06370a250a130a3b7b0a7b675b3756375b075a075607580a3a073653253a032a063707130))).map Grid.toRows)
private def box12184_8_gram43_run0 : Option (Grid 12) := box12184_8_gram43_run0Rows.map Grid.ofRows
private theorem box12184_8_gram43_run0_eq : (box12184_8_gram39_right.bind (run row12184Orientation.signs 32 0x619881b791b6b196819687b561b491a4b173b1a286b064b085a021a0b980a980a1306130213086b9a3b7b6a785b6b986b2a5a675b3756375b175b075a07580a35173b263a253b0a250a2536290626532b132a8b086b087a0b2a032a086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a07582a380a3a653a25350a25362653240a1a8b086b053a0b2a082a032a06370a250a130a3b7b0a7b675b3756375b075a075607580a3a073653253a032a063707130)) = box12184_8_gram43_run0 := by decide +kernel

private def box12184_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram43_run0.bind (run row12184Orientation.signs 32 0x619881b791b6b196819687b561b491a4b173b1a286b064b085a021a0b980a980a1306130213086b9a3b7b6a785b6b986b2a5a675b3756375b175b075a07580a35173b263a253b0a250a2536290626532b132a8b086b087a0b2a032a086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a075))).map Grid.toRows)
private def box12184_8_gram43_run32 : Option (Grid 12) := box12184_8_gram43_run32Rows.map Grid.ofRows
private theorem box12184_8_gram43_run32_eq : (box12184_8_gram43_run0.bind (run row12184Orientation.signs 32 0x619881b791b6b196819687b561b491a4b173b1a286b064b085a021a0b980a980a1306130213086b9a3b7b6a785b6b986b2a5a675b3756375b175b075a07580a35173b263a253b0a250a2536290626532b132a8b086b087a0b2a032a086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a075)) = box12184_8_gram43_run32 := by decide +kernel

private def box12184_8_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram43_run32.bind (run row12184Orientation.signs 27 0x619881b791b6b196819687b561b491a4b173b1a286b064b085a021a0b980a980a1306130213086b9a3b7b6a785b6b986b2a5a675b375))).map Grid.toRows)
private def box12184_8_gram43_run64 : Option (Grid 12) := box12184_8_gram43_run64Rows.map Grid.ofRows
private theorem box12184_8_gram43_run64_eq : (box12184_8_gram43_run32.bind (run row12184Orientation.signs 27 0x619881b791b6b196819687b561b491a4b173b1a286b064b085a021a0b980a980a1306130213086b9a3b7b6a785b6b986b2a5a675b375)) = box12184_8_gram43_run64 := by decide +kernel

private theorem box12184_8_gram43_run : box12184_8_gram39_right.bind (run row12184Orientation.signs 91 0x619881b791b6b196819687b561b491a4b173b1a286b064b085a021a0b980a980a1306130213086b9a3b7b6a785b6b986b2a5a675b3756375b175b075a07580a35173b263a253b0a250a2536290626532b132a8b086b087a0b2a032a086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a07582a380a3a653a25350a25362653240a1a8b086b053a0b2a082a032a06370a250a130a3b7b0a7b675b3756375b075a075607580a3a073653253a032a063707130) = box12184_8_gram43_run64 :=
  run_from_eq row12184Orientation.signs 32 59 0x619881b791b6b196819687b561b491a4b173b1a286b064b085a021a0b980a980a1306130213086b9a3b7b6a785b6b986b2a5a675b3756375b175b075a07580a35173b263a253b0a250a2536290626532b132a8b086b087a0b2a032a086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a07582a380a3a653a25350a25362653240a1a8b086b053a0b2a082a032a06370a250a130a3b7b0a7b675b3756375b075a075607580a3a073653253a032a063707130 box12184_8_gram43_run0_eq (run_from_eq row12184Orientation.signs 32 27 0x619881b791b6b196819687b561b491a4b173b1a286b064b085a021a0b980a980a1306130213086b9a3b7b6a785b6b986b2a5a675b3756375b175b075a07580a35173b263a253b0a250a2536290626532b132a8b086b087a0b2a032a086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a075 box12184_8_gram43_run32_eq (box12184_8_gram43_run64_eq))

def box12184_8_gram43 : Tree 12 := .close 91 0x619881b791b6b196819687b561b491a4b173b1a286b064b085a021a0b980a980a1306130213086b9a3b7b6a785b6b986b2a5a675b3756375b175b075a07580a35173b263a253b0a250a2536290626532b132a8b086b087a0b2a032a086b992b8a3b7b6a7b0a7b986b2a5b675a675b3756375b075a07582a380a3a653a25350a25362653240a1a8b086b053a0b2a082a032a06370a250a130a3b7b0a7b675b3756375b075a075607580a3a073653253a032a063707130
private theorem box12184_8_gram43_checked : box12184_8_gram43.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram43_run (by decide +kernel)

def box12184_8_gram39 : Tree 12 := .split 18 0xa3b753b7b375a253b3a232a0b2a5a25353a0531032a051a0a250a130a0756075a0526052 0 7 (184542985463034) box12184_8_gram40 box12184_8_gram43
private theorem box12184_8_gram39_checked : box12184_8_gram39.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram39_run box12184_8_gram39_left_eq box12184_8_gram39_right_eq box12184_8_gram40_checked box12184_8_gram43_checked

def box12184_8_gram35 : Tree 12 := .split 0 0x0 0 5 (137782141837352) box12184_8_gram36 box12184_8_gram39
private theorem box12184_8_gram35_checked : box12184_8_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram35_run box12184_8_gram35_left_eq box12184_8_gram35_right_eq box12184_8_gram36_checked box12184_8_gram39_checked

def box12184_8_gram29 : Tree 12 := .split 0 0x0 0 7 (161973164625161) box12184_8_gram30 box12184_8_gram35
theorem box12184_8_gram29_checked : box12184_8_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box12184_8_gram29_run box12184_8_gram29_left_eq box12184_8_gram29_right_eq box12184_8_gram30_checked box12184_8_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
