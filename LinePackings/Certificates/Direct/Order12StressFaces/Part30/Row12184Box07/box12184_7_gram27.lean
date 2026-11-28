module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box07.Bounds

/-! # Gram checks for row 12184 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_7_gram27_run : box12184_7_gram26_left.bind (run row12184Orientation.signs 0 0x0) = box12184_7_gram26_left :=
  run_from_zero row12184Orientation.signs 0 box12184_7_gram26_left

private def box12184_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram26_left 0 0 0 7 (161441581636485) false).map Grid.toRows)
private def box12184_7_gram27_left : Option (Grid 12) := box12184_7_gram27_leftRows.map Grid.ofRows
private theorem box12184_7_gram27_left_eq : splitChild? row12184Orientation.signs box12184_7_gram26_left 0 0 0 7 (161441581636485) false = box12184_7_gram27_left := by decide +kernel

private def box12184_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram26_left 0 0 0 7 (161441581636485) true).map Grid.toRows)
private def box12184_7_gram27_right : Option (Grid 12) := box12184_7_gram27_rightRows.map Grid.ofRows
private theorem box12184_7_gram27_right_eq : splitChild? row12184Orientation.signs box12184_7_gram26_left 0 0 0 7 (161441581636485) true = box12184_7_gram27_right := by decide +kernel

private theorem box12184_7_gram28_run : box12184_7_gram27_left.bind (run row12184Orientation.signs 0 0x0) = box12184_7_gram27_left :=
  run_from_zero row12184Orientation.signs 0 box12184_7_gram27_left

private def box12184_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram27_left 0 0 0 5 (137144582048527) false).map Grid.toRows)
private def box12184_7_gram28_left : Option (Grid 12) := box12184_7_gram28_leftRows.map Grid.ofRows
private theorem box12184_7_gram28_left_eq : splitChild? row12184Orientation.signs box12184_7_gram27_left 0 0 0 5 (137144582048527) false = box12184_7_gram28_left := by decide +kernel

private def box12184_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram27_left 0 0 0 5 (137144582048527) true).map Grid.toRows)
private def box12184_7_gram28_right : Option (Grid 12) := box12184_7_gram28_rightRows.map Grid.ofRows
private theorem box12184_7_gram28_right_eq : splitChild? row12184Orientation.signs box12184_7_gram27_left 0 0 0 5 (137144582048527) true = box12184_7_gram28_right := by decide +kernel

private def box12184_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram28_left.bind (run row12184Orientation.signs 8 0x70535370531051207053217072505310))).map Grid.toRows)
private def box12184_7_gram29_run0 : Option (Grid 12) := box12184_7_gram29_run0Rows.map Grid.ofRows
private theorem box12184_7_gram29_run0_eq : (box12184_7_gram28_left.bind (run row12184Orientation.signs 8 0x70535370531051207053217072505310)) = box12184_7_gram29_run0 := by decide +kernel

private theorem box12184_7_gram29_run : box12184_7_gram28_left.bind (run row12184Orientation.signs 8 0x70535370531051207053217072505310) = box12184_7_gram29_run0 :=
  box12184_7_gram29_run0_eq

def box12184_7_gram29 : Tree 12 := .close 8 0x70535370531051207053217072505310
private theorem box12184_7_gram29_checked : box12184_7_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram29_run (by decide +kernel)

private def box12184_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram28_right.bind (run row12184Orientation.signs 3 0x5310a0525120))).map Grid.toRows)
private def box12184_7_gram30_run0 : Option (Grid 12) := box12184_7_gram30_run0Rows.map Grid.ofRows
private theorem box12184_7_gram30_run0_eq : (box12184_7_gram28_right.bind (run row12184Orientation.signs 3 0x5310a0525120)) = box12184_7_gram30_run0 := by decide +kernel

private theorem box12184_7_gram30_run : box12184_7_gram28_right.bind (run row12184Orientation.signs 3 0x5310a0525120) = box12184_7_gram30_run0 :=
  box12184_7_gram30_run0_eq

private def box12184_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram30_run0 0 0 0 7 (138790687257739) false).map Grid.toRows)
private def box12184_7_gram30_left : Option (Grid 12) := box12184_7_gram30_leftRows.map Grid.ofRows
private theorem box12184_7_gram30_left_eq : splitChild? row12184Orientation.signs box12184_7_gram30_run0 0 0 0 7 (138790687257739) false = box12184_7_gram30_left := by decide +kernel

private def box12184_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram30_run0 0 0 0 7 (138790687257739) true).map Grid.toRows)
private def box12184_7_gram30_right : Option (Grid 12) := box12184_7_gram30_rightRows.map Grid.ofRows
private theorem box12184_7_gram30_right_eq : splitChild? row12184Orientation.signs box12184_7_gram30_run0 0 0 0 7 (138790687257739) true = box12184_7_gram30_right := by decide +kernel

private def box12184_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram30_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_7_gram31_run0 : Option (Grid 12) := box12184_7_gram31_run0Rows.map Grid.ofRows
private theorem box12184_7_gram31_run0_eq : (box12184_7_gram30_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_7_gram31_run0 := by decide +kernel

private theorem box12184_7_gram31_run : box12184_7_gram30_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_7_gram31_run0 :=
  box12184_7_gram31_run0_eq

def box12184_7_gram31 : Tree 12 := .close 2 0x70535370
private theorem box12184_7_gram31_checked : box12184_7_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram31_run (by decide +kernel)

private def box12184_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram30_right.bind (run row12184Orientation.signs 32 0x649886a764a78496a67587a3653274b164b1a8b087b086b084b061b0325071305310b6a7a6756375b1756175b075b183b0735073a653705360526532405154a053705170325061305130a3b753b7b3756375a07560755073b3a265325132403132a063705370a2505310b275a075607543715170217072507130))).map Grid.toRows)
private def box12184_7_gram32_run0 : Option (Grid 12) := box12184_7_gram32_run0Rows.map Grid.ofRows
private theorem box12184_7_gram32_run0_eq : (box12184_7_gram30_right.bind (run row12184Orientation.signs 32 0x649886a764a78496a67587a3653274b164b1a8b087b086b084b061b0325071305310b6a7a6756375b1756175b075b183b0735073a653705360526532405154a053705170325061305130a3b753b7b3756375a07560755073b3a265325132403132a063705370a2505310b275a075607543715170217072507130)) = box12184_7_gram32_run0 := by decide +kernel

private def box12184_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram32_run0.bind (run row12184Orientation.signs 29 0x649886a764a78496a67587a3653274b164b1a8b087b086b084b061b0325071305310b6a7a6756375b1756175b075b183b0735073a65370536052))).map Grid.toRows)
private def box12184_7_gram32_run32 : Option (Grid 12) := box12184_7_gram32_run32Rows.map Grid.ofRows
private theorem box12184_7_gram32_run32_eq : (box12184_7_gram32_run0.bind (run row12184Orientation.signs 29 0x649886a764a78496a67587a3653274b164b1a8b087b086b084b061b0325071305310b6a7a6756375b1756175b075b183b0735073a65370536052)) = box12184_7_gram32_run32 := by decide +kernel

private theorem box12184_7_gram32_run : box12184_7_gram30_right.bind (run row12184Orientation.signs 61 0x649886a764a78496a67587a3653274b164b1a8b087b086b084b061b0325071305310b6a7a6756375b1756175b075b183b0735073a653705360526532405154a053705170325061305130a3b753b7b3756375a07560755073b3a265325132403132a063705370a2505310b275a075607543715170217072507130) = box12184_7_gram32_run32 :=
  run_from_eq row12184Orientation.signs 32 29 0x649886a764a78496a67587a3653274b164b1a8b087b086b084b061b0325071305310b6a7a6756375b1756175b075b183b0735073a653705360526532405154a053705170325061305130a3b753b7b3756375a07560755073b3a265325132403132a063705370a2505310b275a075607543715170217072507130 box12184_7_gram32_run0_eq (box12184_7_gram32_run32_eq)

def box12184_7_gram32 : Tree 12 := .close 61 0x649886a764a78496a67587a3653274b164b1a8b087b086b084b061b0325071305310b6a7a6756375b1756175b075b183b0735073a653705360526532405154a053705170325061305130a3b753b7b3756375a07560755073b3a265325132403132a063705370a2505310b275a075607543715170217072507130
private theorem box12184_7_gram32_checked : box12184_7_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box12184_7_gram32_run (by decide +kernel)

def box12184_7_gram30 : Tree 12 := .split 3 0x5310a0525120 0 7 (138790687257739) box12184_7_gram31 box12184_7_gram32
private theorem box12184_7_gram30_checked : box12184_7_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram30_run box12184_7_gram30_left_eq box12184_7_gram30_right_eq box12184_7_gram31_checked box12184_7_gram32_checked

def box12184_7_gram28 : Tree 12 := .split 0 0x0 0 5 (137144582048527) box12184_7_gram29 box12184_7_gram30
private theorem box12184_7_gram28_checked : box12184_7_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box12184_7_gram28_run box12184_7_gram28_left_eq box12184_7_gram28_right_eq box12184_7_gram29_checked box12184_7_gram30_checked

private theorem box12184_7_gram33_run : box12184_7_gram27_right.bind (run row12184Orientation.signs 0 0x0) = box12184_7_gram27_right :=
  run_from_zero row12184Orientation.signs 0 box12184_7_gram27_right

private def box12184_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram27_right 0 0 0 5 (137144582048527) false).map Grid.toRows)
private def box12184_7_gram33_left : Option (Grid 12) := box12184_7_gram33_leftRows.map Grid.ofRows
private theorem box12184_7_gram33_left_eq : splitChild? row12184Orientation.signs box12184_7_gram27_right 0 0 0 5 (137144582048527) false = box12184_7_gram33_left := by decide +kernel

private def box12184_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram27_right 0 0 0 5 (137144582048527) true).map Grid.toRows)
private def box12184_7_gram33_right : Option (Grid 12) := box12184_7_gram33_rightRows.map Grid.ofRows
private theorem box12184_7_gram33_right_eq : splitChild? row12184Orientation.signs box12184_7_gram27_right 0 0 0 5 (137144582048527) true = box12184_7_gram33_right := by decide +kernel

private def box12184_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram33_left.bind (run row12184Orientation.signs 32 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675a675b375637582a3b263a253a0536053653286b032a071302130532086b9a3b7b6a7b986b675a675b375637580a3b073a253a05370536053b0a26152a6326532603286b0b2a032a0532086b9a3b7b986b2a5b0a5b375637580a3b173b073a253a053653286b032a063705320a3b7b0a5b37580a3a253a0537053603232a0215051305320a3b7b3756375a253a05365b232a051a05320b073a253a05332a05320a3b7b2a5b375a25332a0532053b7b3a5a2533250531032a051a0a250a130a075))).map Grid.toRows)
private def box12184_7_gram34_run0 : Option (Grid 12) := box12184_7_gram34_run0Rows.map Grid.ofRows
private theorem box12184_7_gram34_run0_eq : (box12184_7_gram33_left.bind (run row12184Orientation.signs 32 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675a675b375637582a3b263a253a0536053653286b032a071302130532086b9a3b7b6a7b986b675a675b375637580a3b073a253a05370536053b0a26152a6326532603286b0b2a032a0532086b9a3b7b986b2a5b0a5b375637580a3b173b073a253a053653286b032a063705320a3b7b0a5b37580a3a253a0537053603232a0215051305320a3b7b3756375a253a05365b232a051a05320b073a253a05332a05320a3b7b2a5b375a25332a0532053b7b3a5a2533250531032a051a0a250a130a075)) = box12184_7_gram34_run0 := by decide +kernel

private def box12184_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram34_run0.bind (run row12184Orientation.signs 32 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675a675b375637582a3b263a253a0536053653286b032a071302130532086b9a3b7b6a7b986b675a675b375637580a3b073a253a05370536053b0a26152a6326532603286b0b2a032a0532086b9a3b7b986b2a5b0a5b375637580a3b173b073a253a053653286b032a063705320a3b7b0a5b37580a3a253a0537053603232a02150))).map Grid.toRows)
private def box12184_7_gram34_run32 : Option (Grid 12) := box12184_7_gram34_run32Rows.map Grid.ofRows
private theorem box12184_7_gram34_run32_eq : (box12184_7_gram34_run0.bind (run row12184Orientation.signs 32 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675a675b375637582a3b263a253a0536053653286b032a071302130532086b9a3b7b6a7b986b675a675b375637580a3b073a253a05370536053b0a26152a6326532603286b0b2a032a0532086b9a3b7b986b2a5b0a5b375637580a3b173b073a253a053653286b032a063705320a3b7b0a5b37580a3a253a0537053603232a02150)) = box12184_7_gram34_run32 := by decide +kernel

private def box12184_7_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram34_run32.bind (run row12184Orientation.signs 32 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675a675b375637582a3b263a253a0536053653286b032a071302130532086b9a3b7b6a7b986b675a675b375637580a3b073a253a05370536053b0a26152a6326532))).map Grid.toRows)
private def box12184_7_gram34_run64 : Option (Grid 12) := box12184_7_gram34_run64Rows.map Grid.ofRows
private theorem box12184_7_gram34_run64_eq : (box12184_7_gram34_run32.bind (run row12184Orientation.signs 32 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675a675b375637582a3b263a253a0536053653286b032a071302130532086b9a3b7b6a7b986b675a675b375637580a3b073a253a05370536053b0a26152a6326532)) = box12184_7_gram34_run64 := by decide +kernel

private def box12184_7_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram34_run64.bind (run row12184Orientation.signs 32 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675))).map Grid.toRows)
private def box12184_7_gram34_run96 : Option (Grid 12) := box12184_7_gram34_run96Rows.map Grid.ofRows
private theorem box12184_7_gram34_run96_eq : (box12184_7_gram34_run64.bind (run row12184Orientation.signs 32 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675)) = box12184_7_gram34_run96 := by decide +kernel

private def box12184_7_gram34_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram34_run96.bind (run row12184Orientation.signs 29 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320))).map Grid.toRows)
private def box12184_7_gram34_run128 : Option (Grid 12) := box12184_7_gram34_run128Rows.map Grid.ofRows
private theorem box12184_7_gram34_run128_eq : (box12184_7_gram34_run96.bind (run row12184Orientation.signs 29 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320)) = box12184_7_gram34_run128 := by decide +kernel

private theorem box12184_7_gram34_run : box12184_7_gram33_left.bind (run row12184Orientation.signs 157 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675a675b375637582a3b263a253a0536053653286b032a071302130532086b9a3b7b6a7b986b675a675b375637580a3b073a253a05370536053b0a26152a6326532603286b0b2a032a0532086b9a3b7b986b2a5b0a5b375637580a3b173b073a253a053653286b032a063705320a3b7b0a5b37580a3a253a0537053603232a0215051305320a3b7b3756375a253a05365b232a051a05320b073a253a05332a05320a3b7b2a5b375a25332a0532053b7b3a5a2533250531032a051a0a250a130a075) = box12184_7_gram34_run128 :=
  run_from_eq row12184Orientation.signs 32 125 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675a675b375637582a3b263a253a0536053653286b032a071302130532086b9a3b7b6a7b986b675a675b375637580a3b073a253a05370536053b0a26152a6326532603286b0b2a032a0532086b9a3b7b986b2a5b0a5b375637580a3b173b073a253a053653286b032a063705320a3b7b0a5b37580a3a253a0537053603232a0215051305320a3b7b3756375a253a05365b232a051a05320b073a253a05332a05320a3b7b2a5b375a25332a0532053b7b3a5a2533250531032a051a0a250a130a075 box12184_7_gram34_run0_eq (run_from_eq row12184Orientation.signs 32 93 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675a675b375637582a3b263a253a0536053653286b032a071302130532086b9a3b7b6a7b986b675a675b375637580a3b073a253a05370536053b0a26152a6326532603286b0b2a032a0532086b9a3b7b986b2a5b0a5b375637580a3b173b073a253a053653286b032a063705320a3b7b0a5b37580a3a253a0537053603232a02150 box12184_7_gram34_run32_eq (run_from_eq row12184Orientation.signs 32 61 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675a675b375637582a3b263a253a0536053653286b032a071302130532086b9a3b7b6a7b986b675a675b375637580a3b073a253a05370536053b0a26152a6326532 box12184_7_gram34_run64_eq (run_from_eq row12184Orientation.signs 32 29 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675 box12184_7_gram34_run96_eq (box12184_7_gram34_run128_eq))))

private def box12184_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram34_run128 0 0 0 7 (187739760644016) false).map Grid.toRows)
private def box12184_7_gram34_left : Option (Grid 12) := box12184_7_gram34_leftRows.map Grid.ofRows
private theorem box12184_7_gram34_left_eq : splitChild? row12184Orientation.signs box12184_7_gram34_run128 0 0 0 7 (187739760644016) false = box12184_7_gram34_left := by decide +kernel

private def box12184_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram34_run128 0 0 0 7 (187739760644016) true).map Grid.toRows)
private def box12184_7_gram34_right : Option (Grid 12) := box12184_7_gram34_rightRows.map Grid.ofRows
private theorem box12184_7_gram34_right_eq : splitChild? row12184Orientation.signs box12184_7_gram34_run128 0 0 0 7 (187739760644016) true = box12184_7_gram34_right := by decide +kernel

private def box12184_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram34_left.bind (run row12184Orientation.signs 10 0xa194a98391838173875393629271976153707130))).map Grid.toRows)
private def box12184_7_gram35_run0 : Option (Grid 12) := box12184_7_gram35_run0Rows.map Grid.ofRows
private theorem box12184_7_gram35_run0_eq : (box12184_7_gram34_left.bind (run row12184Orientation.signs 10 0xa194a98391838173875393629271976153707130)) = box12184_7_gram35_run0 := by decide +kernel

private theorem box12184_7_gram35_run : box12184_7_gram34_left.bind (run row12184Orientation.signs 10 0xa194a98391838173875393629271976153707130) = box12184_7_gram35_run0 :=
  box12184_7_gram35_run0_eq

def box12184_7_gram35 : Tree 12 := .close 10 0xa194a98391838173875393629271976153707130
private theorem box12184_7_gram35_checked : box12184_7_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram35_run (by decide +kernel)

private def box12184_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram34_right.bind (run row12184Orientation.signs 16 0x2196619591a4a98393626532a1326132957192719761a8b032a0713021305120))).map Grid.toRows)
private def box12184_7_gram36_run0 : Option (Grid 12) := box12184_7_gram36_run0Rows.map Grid.ofRows
private theorem box12184_7_gram36_run0_eq : (box12184_7_gram34_right.bind (run row12184Orientation.signs 16 0x2196619591a4a98393626532a1326132957192719761a8b032a0713021305120)) = box12184_7_gram36_run0 := by decide +kernel

private theorem box12184_7_gram36_run : box12184_7_gram34_right.bind (run row12184Orientation.signs 16 0x2196619591a4a98393626532a1326132957192719761a8b032a0713021305120) = box12184_7_gram36_run0 :=
  box12184_7_gram36_run0_eq

def box12184_7_gram36 : Tree 12 := .close 16 0x2196619591a4a98393626532a1326132957192719761a8b032a0713021305120
private theorem box12184_7_gram36_checked : box12184_7_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box12184_7_gram36_run (by decide +kernel)

def box12184_7_gram34 : Tree 12 := .split 157 0x72ba93b8a3b795b685b692b691b6b2a5b3756375b17561b491a480a3b073a2537253a053b0526532a132613264b132a0b980a980713021305320512086b9a3b7b6a7b986b2a5a675b3756375b175b06580a3b073b263a253a0537053605390626532613232a021305320512092b8a3b7b6a797a6b986b2a5b675a675b375637582a3b263a253a0536053653286b032a071302130532086b9a3b7b6a7b986b675a675b375637580a3b073a253a05370536053b0a26152a6326532603286b0b2a032a0532086b9a3b7b986b2a5b0a5b375637580a3b173b073a253a053653286b032a063705320a3b7b0a5b37580a3a253a0537053603232a0215051305320a3b7b3756375a253a05365b232a051a05320b073a253a05332a05320a3b7b2a5b375a25332a0532053b7b3a5a2533250531032a051a0a250a130a075 0 7 (187739760644016) box12184_7_gram35 box12184_7_gram36
private theorem box12184_7_gram34_checked : box12184_7_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box12184_7_gram34_run box12184_7_gram34_left_eq box12184_7_gram34_right_eq box12184_7_gram35_checked box12184_7_gram36_checked

private def box12184_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram33_right.bind (run row12184Orientation.signs 14 0xb37553b7b3a2b2a5a25332a0531051a0a250a130a0756075a0526052))).map Grid.toRows)
private def box12184_7_gram37_run0 : Option (Grid 12) := box12184_7_gram37_run0Rows.map Grid.ofRows
private theorem box12184_7_gram37_run0_eq : (box12184_7_gram33_right.bind (run row12184Orientation.signs 14 0xb37553b7b3a2b2a5a25332a0531051a0a250a130a0756075a0526052)) = box12184_7_gram37_run0 := by decide +kernel

private theorem box12184_7_gram37_run : box12184_7_gram33_right.bind (run row12184Orientation.signs 14 0xb37553b7b3a2b2a5a25332a0531051a0a250a130a0756075a0526052) = box12184_7_gram37_run0 :=
  box12184_7_gram37_run0_eq

private def box12184_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram37_run0 0 0 0 7 (184092476015230) false).map Grid.toRows)
private def box12184_7_gram37_left : Option (Grid 12) := box12184_7_gram37_leftRows.map Grid.ofRows
private theorem box12184_7_gram37_left_eq : splitChild? row12184Orientation.signs box12184_7_gram37_run0 0 0 0 7 (184092476015230) false = box12184_7_gram37_left := by decide +kernel

private def box12184_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram37_run0 0 0 0 7 (184092476015230) true).map Grid.toRows)
private def box12184_7_gram37_right : Option (Grid 12) := box12184_7_gram37_rightRows.map Grid.ofRows
private theorem box12184_7_gram37_right_eq : splitChild? row12184Orientation.signs box12184_7_gram37_run0 0 0 0 7 (184092476015230) true = box12184_7_gram37_right := by decide +kernel

private def box12184_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram37_left.bind (run row12184Orientation.signs 12 0xb6a7a675607380a3a3b7a6b56375b073653232a063707130))).map Grid.toRows)
private def box12184_7_gram38_run0 : Option (Grid 12) := box12184_7_gram38_run0Rows.map Grid.ofRows
private theorem box12184_7_gram38_run0_eq : (box12184_7_gram37_left.bind (run row12184Orientation.signs 12 0xb6a7a675607380a3a3b7a6b56375b073653232a063707130)) = box12184_7_gram38_run0 := by decide +kernel

private theorem box12184_7_gram38_run : box12184_7_gram37_left.bind (run row12184Orientation.signs 12 0xb6a7a675607380a3a3b7a6b56375b073653232a063707130) = box12184_7_gram38_run0 :=
  box12184_7_gram38_run0_eq

private def box12184_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram38_run0 0 0 0 5 (148744380106102) false).map Grid.toRows)
private def box12184_7_gram38_left : Option (Grid 12) := box12184_7_gram38_leftRows.map Grid.ofRows
private theorem box12184_7_gram38_left_eq : splitChild? row12184Orientation.signs box12184_7_gram38_run0 0 0 0 5 (148744380106102) false = box12184_7_gram38_left := by decide +kernel

private def box12184_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram38_run0 0 0 0 5 (148744380106102) true).map Grid.toRows)
private def box12184_7_gram38_right : Option (Grid 12) := box12184_7_gram38_rightRows.map Grid.ofRows
private theorem box12184_7_gram38_right_eq : splitChild? row12184Orientation.signs box12184_7_gram38_run0 0 0 0 5 (148744380106102) true = box12184_7_gram38_right := by decide +kernel

private def box12184_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram38_left.bind (run row12184Orientation.signs 32 0x8496869486b084b064b0b4a0b6a78496a675b075607580a3b073a0536053653264b140b14051a8b086b032a0b130613086b9a3b7b6a754b6b986b0a5a675b3756375b1756175a075a2536053653232a063705370a25051305310))).map Grid.toRows)
private def box12184_7_gram39_run0 : Option (Grid 12) := box12184_7_gram39_run0Rows.map Grid.ofRows
private theorem box12184_7_gram39_run0_eq : (box12184_7_gram38_left.bind (run row12184Orientation.signs 32 0x8496869486b084b064b0b4a0b6a78496a675b075607580a3b073a0536053653264b140b14051a8b086b032a0b130613086b9a3b7b6a754b6b986b0a5a675b3756375b1756175a075a2536053653232a063705370a25051305310)) = box12184_7_gram39_run0 := by decide +kernel

private def box12184_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram39_run0.bind (run row12184Orientation.signs 13 0x8496869486b084b064b0b4a0b6a78496a675b075607580a3b073))).map Grid.toRows)
private def box12184_7_gram39_run32 : Option (Grid 12) := box12184_7_gram39_run32Rows.map Grid.ofRows
private theorem box12184_7_gram39_run32_eq : (box12184_7_gram39_run0.bind (run row12184Orientation.signs 13 0x8496869486b084b064b0b4a0b6a78496a675b075607580a3b073)) = box12184_7_gram39_run32 := by decide +kernel

private theorem box12184_7_gram39_run : box12184_7_gram38_left.bind (run row12184Orientation.signs 45 0x8496869486b084b064b0b4a0b6a78496a675b075607580a3b073a0536053653264b140b14051a8b086b032a0b130613086b9a3b7b6a754b6b986b0a5a675b3756375b1756175a075a2536053653232a063705370a25051305310) = box12184_7_gram39_run32 :=
  run_from_eq row12184Orientation.signs 32 13 0x8496869486b084b064b0b4a0b6a78496a675b075607580a3b073a0536053653264b140b14051a8b086b032a0b130613086b9a3b7b6a754b6b986b0a5a675b3756375b1756175a075a2536053653232a063705370a25051305310 box12184_7_gram39_run0_eq (box12184_7_gram39_run32_eq)

def box12184_7_gram39 : Tree 12 := .close 45 0x8496869486b084b064b0b4a0b6a78496a675b075607580a3b073a0536053653264b140b14051a8b086b032a0b130613086b9a3b7b6a754b6b986b0a5a675b3756375b1756175a075a2536053653232a063705370a25051305310
private theorem box12184_7_gram39_checked : box12184_7_gram39.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram39_run (by decide +kernel)

private def box12184_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram38_right.bind (run row12184Orientation.signs 32 0xb19691a461a4b173b980a980a13061306498b6a790b68496b986a675b375637580a3b073b1a2906265329041a8b086b064b084a053a086b992b8a3b7b6a7b986a675b375637591a482a380a3b073653240a1a8b086b053a032a06370a250a130a3b7b0a5b375a0756075a05260525310))).map Grid.toRows)
private def box12184_7_gram40_run0 : Option (Grid 12) := box12184_7_gram40_run0Rows.map Grid.ofRows
private theorem box12184_7_gram40_run0_eq : (box12184_7_gram38_right.bind (run row12184Orientation.signs 32 0xb19691a461a4b173b980a980a13061306498b6a790b68496b986a675b375637580a3b073b1a2906265329041a8b086b064b084a053a086b992b8a3b7b6a7b986a675b375637591a482a380a3b073653240a1a8b086b053a032a06370a250a130a3b7b0a5b375a0756075a05260525310)) = box12184_7_gram40_run0 := by decide +kernel

private def box12184_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram40_run0.bind (run row12184Orientation.signs 24 0xb19691a461a4b173b980a980a13061306498b6a790b68496b986a675b375637580a3b073b1a2906265329041a8b086b0))).map Grid.toRows)
private def box12184_7_gram40_run32 : Option (Grid 12) := box12184_7_gram40_run32Rows.map Grid.ofRows
private theorem box12184_7_gram40_run32_eq : (box12184_7_gram40_run0.bind (run row12184Orientation.signs 24 0xb19691a461a4b173b980a980a13061306498b6a790b68496b986a675b375637580a3b073b1a2906265329041a8b086b0)) = box12184_7_gram40_run32 := by decide +kernel

private theorem box12184_7_gram40_run : box12184_7_gram38_right.bind (run row12184Orientation.signs 56 0xb19691a461a4b173b980a980a13061306498b6a790b68496b986a675b375637580a3b073b1a2906265329041a8b086b064b084a053a086b992b8a3b7b6a7b986a675b375637591a482a380a3b073653240a1a8b086b053a032a06370a250a130a3b7b0a5b375a0756075a05260525310) = box12184_7_gram40_run32 :=
  run_from_eq row12184Orientation.signs 32 24 0xb19691a461a4b173b980a980a13061306498b6a790b68496b986a675b375637580a3b073b1a2906265329041a8b086b064b084a053a086b992b8a3b7b6a7b986a675b375637591a482a380a3b073653240a1a8b086b053a032a06370a250a130a3b7b0a5b375a0756075a05260525310 box12184_7_gram40_run0_eq (box12184_7_gram40_run32_eq)

def box12184_7_gram40 : Tree 12 := .close 56 0xb19691a461a4b173b980a980a13061306498b6a790b68496b986a675b375637580a3b073b1a2906265329041a8b086b064b084a053a086b992b8a3b7b6a7b986a675b375637591a482a380a3b073653240a1a8b086b053a032a06370a250a130a3b7b0a5b375a0756075a05260525310
private theorem box12184_7_gram40_checked : box12184_7_gram40.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box12184_7_gram40_run (by decide +kernel)

def box12184_7_gram38 : Tree 12 := .split 12 0xb6a7a675607380a3a3b7a6b56375b073653232a063707130 0 5 (148744380106102) box12184_7_gram39 box12184_7_gram40
private theorem box12184_7_gram38_checked : box12184_7_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box12184_7_gram38_run box12184_7_gram38_left_eq box12184_7_gram38_right_eq box12184_7_gram39_checked box12184_7_gram40_checked

private def box12184_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram37_right.bind (run row12184Orientation.signs 32 0x6310619881b791b6b196819687b5637561b491a4b17353626532b13264b186b085a0b980a9806130213086b9b6a785b6b986a675b375637561a480a3b1a2b0a2536290626532b132a8b086b064b087a032a0213086b992b8a3b7b6a7b986b2a5b675a675b3756375b17582a380a3a2535362a632653240a1a8b086b053a0b2a082a032a06370a250a130b0a56375b075a075607580a3a0736532637051707130))).map Grid.toRows)
private def box12184_7_gram41_run0 : Option (Grid 12) := box12184_7_gram41_run0Rows.map Grid.ofRows
private theorem box12184_7_gram41_run0_eq : (box12184_7_gram37_right.bind (run row12184Orientation.signs 32 0x6310619881b791b6b196819687b5637561b491a4b17353626532b13264b186b085a0b980a9806130213086b9b6a785b6b986a675b375637561a480a3b1a2b0a2536290626532b132a8b086b064b087a032a0213086b992b8a3b7b6a7b986b2a5b675a675b3756375b17582a380a3a2535362a632653240a1a8b086b053a0b2a082a032a06370a250a130b0a56375b075a075607580a3a0736532637051707130)) = box12184_7_gram41_run0 := by decide +kernel

private def box12184_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram41_run0.bind (run row12184Orientation.signs 32 0x6310619881b791b6b196819687b5637561b491a4b17353626532b13264b186b085a0b980a9806130213086b9b6a785b6b986a675b375637561a480a3b1a2b0a2536290626532b132a8b086b064b087a032a0213086b992b8a3b7b6a7b986b2a5))).map Grid.toRows)
private def box12184_7_gram41_run32 : Option (Grid 12) := box12184_7_gram41_run32Rows.map Grid.ofRows
private theorem box12184_7_gram41_run32_eq : (box12184_7_gram41_run0.bind (run row12184Orientation.signs 32 0x6310619881b791b6b196819687b5637561b491a4b17353626532b13264b186b085a0b980a9806130213086b9b6a785b6b986a675b375637561a480a3b1a2b0a2536290626532b132a8b086b064b087a032a0213086b992b8a3b7b6a7b986b2a5)) = box12184_7_gram41_run32 := by decide +kernel

private def box12184_7_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram41_run32.bind (run row12184Orientation.signs 16 0x6310619881b791b6b196819687b5637561b491a4b17353626532b13264b186b0))).map Grid.toRows)
private def box12184_7_gram41_run64 : Option (Grid 12) := box12184_7_gram41_run64Rows.map Grid.ofRows
private theorem box12184_7_gram41_run64_eq : (box12184_7_gram41_run32.bind (run row12184Orientation.signs 16 0x6310619881b791b6b196819687b5637561b491a4b17353626532b13264b186b0)) = box12184_7_gram41_run64 := by decide +kernel

private theorem box12184_7_gram41_run : box12184_7_gram37_right.bind (run row12184Orientation.signs 80 0x6310619881b791b6b196819687b5637561b491a4b17353626532b13264b186b085a0b980a9806130213086b9b6a785b6b986a675b375637561a480a3b1a2b0a2536290626532b132a8b086b064b087a032a0213086b992b8a3b7b6a7b986b2a5b675a675b3756375b17582a380a3a2535362a632653240a1a8b086b053a0b2a082a032a06370a250a130b0a56375b075a075607580a3a0736532637051707130) = box12184_7_gram41_run64 :=
  run_from_eq row12184Orientation.signs 32 48 0x6310619881b791b6b196819687b5637561b491a4b17353626532b13264b186b085a0b980a9806130213086b9b6a785b6b986a675b375637561a480a3b1a2b0a2536290626532b132a8b086b064b087a032a0213086b992b8a3b7b6a7b986b2a5b675a675b3756375b17582a380a3a2535362a632653240a1a8b086b053a0b2a082a032a06370a250a130b0a56375b075a075607580a3a0736532637051707130 box12184_7_gram41_run0_eq (run_from_eq row12184Orientation.signs 32 16 0x6310619881b791b6b196819687b5637561b491a4b17353626532b13264b186b085a0b980a9806130213086b9b6a785b6b986a675b375637561a480a3b1a2b0a2536290626532b132a8b086b064b087a032a0213086b992b8a3b7b6a7b986b2a5 box12184_7_gram41_run32_eq (box12184_7_gram41_run64_eq))

def box12184_7_gram41 : Tree 12 := .close 80 0x6310619881b791b6b196819687b5637561b491a4b17353626532b13264b186b085a0b980a9806130213086b9b6a785b6b986a675b375637561a480a3b1a2b0a2536290626532b132a8b086b064b087a032a0213086b992b8a3b7b6a7b986b2a5b675a675b3756375b17582a380a3a2535362a632653240a1a8b086b053a0b2a082a032a06370a250a130b0a56375b075a075607580a3a0736532637051707130
private theorem box12184_7_gram41_checked : box12184_7_gram41.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box12184_7_gram41_run (by decide +kernel)

def box12184_7_gram37 : Tree 12 := .split 14 0xb37553b7b3a2b2a5a25332a0531051a0a250a130a0756075a0526052 0 7 (184092476015230) box12184_7_gram38 box12184_7_gram41
private theorem box12184_7_gram37_checked : box12184_7_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram37_run box12184_7_gram37_left_eq box12184_7_gram37_right_eq box12184_7_gram38_checked box12184_7_gram41_checked

def box12184_7_gram33 : Tree 12 := .split 0 0x0 0 5 (137144582048527) box12184_7_gram34 box12184_7_gram37
private theorem box12184_7_gram33_checked : box12184_7_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram33_run box12184_7_gram33_left_eq box12184_7_gram33_right_eq box12184_7_gram34_checked box12184_7_gram37_checked

def box12184_7_gram27 : Tree 12 := .split 0 0x0 0 7 (161441581636485) box12184_7_gram28 box12184_7_gram33
theorem box12184_7_gram27_checked : box12184_7_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box12184_7_gram27_run box12184_7_gram27_left_eq box12184_7_gram27_right_eq box12184_7_gram28_checked box12184_7_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
