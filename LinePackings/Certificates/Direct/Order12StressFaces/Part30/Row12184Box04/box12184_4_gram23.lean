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
private theorem box12184_4_gram23_run : box12184_4_gram22_left.bind (run row12184Orientation.signs 0 0x0) = box12184_4_gram22_left :=
  run_from_zero row12184Orientation.signs 0 box12184_4_gram22_left

private def box12184_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram22_left 0 0 0 7 (159850790940001) false).map Grid.toRows)
private def box12184_4_gram23_left : Option (Grid 12) := box12184_4_gram23_leftRows.map Grid.ofRows
private theorem box12184_4_gram23_left_eq : splitChild? row12184Orientation.signs box12184_4_gram22_left 0 0 0 7 (159850790940001) false = box12184_4_gram23_left := by decide +kernel

private def box12184_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram22_left 0 0 0 7 (159850790940001) true).map Grid.toRows)
private def box12184_4_gram23_right : Option (Grid 12) := box12184_4_gram23_rightRows.map Grid.ofRows
private theorem box12184_4_gram23_right_eq : splitChild? row12184Orientation.signs box12184_4_gram22_left 0 0 0 7 (159850790940001) true = box12184_4_gram23_right := by decide +kernel

private theorem box12184_4_gram24_run : box12184_4_gram23_left.bind (run row12184Orientation.signs 0 0x0) = box12184_4_gram23_left :=
  run_from_zero row12184Orientation.signs 0 box12184_4_gram23_left

private def box12184_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram23_left 0 0 0 5 (135236266643701) false).map Grid.toRows)
private def box12184_4_gram24_left : Option (Grid 12) := box12184_4_gram24_leftRows.map Grid.ofRows
private theorem box12184_4_gram24_left_eq : splitChild? row12184Orientation.signs box12184_4_gram23_left 0 0 0 5 (135236266643701) false = box12184_4_gram24_left := by decide +kernel

private def box12184_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram23_left 0 0 0 5 (135236266643701) true).map Grid.toRows)
private def box12184_4_gram24_right : Option (Grid 12) := box12184_4_gram24_rightRows.map Grid.ofRows
private theorem box12184_4_gram24_right_eq : splitChild? row12184Orientation.signs box12184_4_gram23_left 0 0 0 5 (135236266643701) true = box12184_4_gram24_right := by decide +kernel

private def box12184_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram24_left.bind (run row12184Orientation.signs 3 0x537070535310))).map Grid.toRows)
private def box12184_4_gram25_run0 : Option (Grid 12) := box12184_4_gram25_run0Rows.map Grid.ofRows
private theorem box12184_4_gram25_run0_eq : (box12184_4_gram24_left.bind (run row12184Orientation.signs 3 0x537070535310)) = box12184_4_gram25_run0 := by decide +kernel

private theorem box12184_4_gram25_run : box12184_4_gram24_left.bind (run row12184Orientation.signs 3 0x537070535310) = box12184_4_gram25_run0 :=
  box12184_4_gram25_run0_eq

def box12184_4_gram25 : Tree 12 := .close 3 0x537070535310
private theorem box12184_4_gram25_checked : box12184_4_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram25_run (by decide +kernel)

private def box12184_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram24_right.bind (run row12184Orientation.signs 2 0x53105120))).map Grid.toRows)
private def box12184_4_gram26_run0 : Option (Grid 12) := box12184_4_gram26_run0Rows.map Grid.ofRows
private theorem box12184_4_gram26_run0_eq : (box12184_4_gram24_right.bind (run row12184Orientation.signs 2 0x53105120)) = box12184_4_gram26_run0 := by decide +kernel

private theorem box12184_4_gram26_run : box12184_4_gram24_right.bind (run row12184Orientation.signs 2 0x53105120) = box12184_4_gram26_run0 :=
  box12184_4_gram26_run0_eq

private def box12184_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram26_run0 0 0 0 7 (136958655073413) false).map Grid.toRows)
private def box12184_4_gram26_left : Option (Grid 12) := box12184_4_gram26_leftRows.map Grid.ofRows
private theorem box12184_4_gram26_left_eq : splitChild? row12184Orientation.signs box12184_4_gram26_run0 0 0 0 7 (136958655073413) false = box12184_4_gram26_left := by decide +kernel

private def box12184_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram26_run0 0 0 0 7 (136958655073413) true).map Grid.toRows)
private def box12184_4_gram26_right : Option (Grid 12) := box12184_4_gram26_rightRows.map Grid.ofRows
private theorem box12184_4_gram26_right_eq : splitChild? row12184Orientation.signs box12184_4_gram26_run0 0 0 0 7 (136958655073413) true = box12184_4_gram26_right := by decide +kernel

private def box12184_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram26_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_4_gram27_run0 : Option (Grid 12) := box12184_4_gram27_run0Rows.map Grid.ofRows
private theorem box12184_4_gram27_run0_eq : (box12184_4_gram26_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_4_gram27_run0 := by decide +kernel

private theorem box12184_4_gram27_run : box12184_4_gram26_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_4_gram27_run0 :=
  box12184_4_gram27_run0_eq

def box12184_4_gram27 : Tree 12 := .close 2 0x70535370
private theorem box12184_4_gram27_checked : box12184_4_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram27_run (by decide +kernel)

private def box12184_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram26_right.bind (run row12184Orientation.signs 3 0x735070535370))).map Grid.toRows)
private def box12184_4_gram28_run0 : Option (Grid 12) := box12184_4_gram28_run0Rows.map Grid.ofRows
private theorem box12184_4_gram28_run0_eq : (box12184_4_gram26_right.bind (run row12184Orientation.signs 3 0x735070535370)) = box12184_4_gram28_run0 := by decide +kernel

private theorem box12184_4_gram28_run : box12184_4_gram26_right.bind (run row12184Orientation.signs 3 0x735070535370) = box12184_4_gram28_run0 :=
  box12184_4_gram28_run0_eq

def box12184_4_gram28 : Tree 12 := .close 3 0x735070535370
private theorem box12184_4_gram28_checked : box12184_4_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box12184_4_gram28_run (by decide +kernel)

def box12184_4_gram26 : Tree 12 := .split 2 0x53105120 0 7 (136958655073413) box12184_4_gram27 box12184_4_gram28
private theorem box12184_4_gram26_checked : box12184_4_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box12184_4_gram26_run box12184_4_gram26_left_eq box12184_4_gram26_right_eq box12184_4_gram27_checked box12184_4_gram28_checked

def box12184_4_gram24 : Tree 12 := .split 0 0x0 0 5 (135236266643701) box12184_4_gram25 box12184_4_gram26
private theorem box12184_4_gram24_checked : box12184_4_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box12184_4_gram24_run box12184_4_gram24_left_eq box12184_4_gram24_right_eq box12184_4_gram25_checked box12184_4_gram26_checked

private theorem box12184_4_gram29_run : box12184_4_gram23_right.bind (run row12184Orientation.signs 0 0x0) = box12184_4_gram23_right :=
  run_from_zero row12184Orientation.signs 0 box12184_4_gram23_right

private def box12184_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram23_right 0 0 0 5 (135236266643701) false).map Grid.toRows)
private def box12184_4_gram29_left : Option (Grid 12) := box12184_4_gram29_leftRows.map Grid.ofRows
private theorem box12184_4_gram29_left_eq : splitChild? row12184Orientation.signs box12184_4_gram23_right 0 0 0 5 (135236266643701) false = box12184_4_gram29_left := by decide +kernel

private def box12184_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram23_right 0 0 0 5 (135236266643701) true).map Grid.toRows)
private def box12184_4_gram29_right : Option (Grid 12) := box12184_4_gram29_rightRows.map Grid.ofRows
private theorem box12184_4_gram29_right_eq : splitChild? row12184Orientation.signs box12184_4_gram23_right 0 0 0 5 (135236266643701) true = box12184_4_gram29_right := by decide +kernel

private def box12184_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram29_left.bind (run row12184Orientation.signs 32 0xb196b98686b5b675b175617561b491a485a3a98393626532a13264b1a8b032a071305320512086b993b892b8a3b7b6a7b98686b5b2a5b675a675b375637585a382a380a3b073a253a0537053a6326532b2a032a021305320a3b7b3756375b175b173b073a253a053653232a0637053206120321086b9a3b7b375a253a05370536132603232a02150513021305320a3b7b375a253a05332a051a0532053b7b3a5a253a0533250531032a051a0a250a130a075))).map Grid.toRows)
private def box12184_4_gram30_run0 : Option (Grid 12) := box12184_4_gram30_run0Rows.map Grid.ofRows
private theorem box12184_4_gram30_run0_eq : (box12184_4_gram29_left.bind (run row12184Orientation.signs 32 0xb196b98686b5b675b175617561b491a485a3a98393626532a13264b1a8b032a071305320512086b993b892b8a3b7b6a7b98686b5b2a5b675a675b375637585a382a380a3b073a253a0537053a6326532b2a032a021305320a3b7b3756375b175b173b073a253a053653232a0637053206120321086b9a3b7b375a253a05370536132603232a02150513021305320a3b7b375a253a05332a051a0532053b7b3a5a253a0533250531032a051a0a250a130a075)) = box12184_4_gram30_run0 := by decide +kernel

private def box12184_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram30_run0.bind (run row12184Orientation.signs 32 0xb196b98686b5b675b175617561b491a485a3a98393626532a13264b1a8b032a071305320512086b993b892b8a3b7b6a7b98686b5b2a5b675a675b375637585a382a380a3b073a253a0537053a6326532b2a032a021305320a3b7b3756375b175b173b073a253a053653232a0637053206120))).map Grid.toRows)
private def box12184_4_gram30_run32 : Option (Grid 12) := box12184_4_gram30_run32Rows.map Grid.ofRows
private theorem box12184_4_gram30_run32_eq : (box12184_4_gram30_run0.bind (run row12184Orientation.signs 32 0xb196b98686b5b675b175617561b491a485a3a98393626532a13264b1a8b032a071305320512086b993b892b8a3b7b6a7b98686b5b2a5b675a675b375637585a382a380a3b073a253a0537053a6326532b2a032a021305320a3b7b3756375b175b173b073a253a053653232a0637053206120)) = box12184_4_gram30_run32 := by decide +kernel

private def box12184_4_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram30_run32.bind (run row12184Orientation.signs 25 0xb196b98686b5b675b175617561b491a485a3a98393626532a13264b1a8b032a071305320512086b993b892b8a3b7b6a7b986))).map Grid.toRows)
private def box12184_4_gram30_run64 : Option (Grid 12) := box12184_4_gram30_run64Rows.map Grid.ofRows
private theorem box12184_4_gram30_run64_eq : (box12184_4_gram30_run32.bind (run row12184Orientation.signs 25 0xb196b98686b5b675b175617561b491a485a3a98393626532a13264b1a8b032a071305320512086b993b892b8a3b7b6a7b986)) = box12184_4_gram30_run64 := by decide +kernel

private theorem box12184_4_gram30_run : box12184_4_gram29_left.bind (run row12184Orientation.signs 89 0xb196b98686b5b675b175617561b491a485a3a98393626532a13264b1a8b032a071305320512086b993b892b8a3b7b6a7b98686b5b2a5b675a675b375637585a382a380a3b073a253a0537053a6326532b2a032a021305320a3b7b3756375b175b173b073a253a053653232a0637053206120321086b9a3b7b375a253a05370536132603232a02150513021305320a3b7b375a253a05332a051a0532053b7b3a5a253a0533250531032a051a0a250a130a075) = box12184_4_gram30_run64 :=
  run_from_eq row12184Orientation.signs 32 57 0xb196b98686b5b675b175617561b491a485a3a98393626532a13264b1a8b032a071305320512086b993b892b8a3b7b6a7b98686b5b2a5b675a675b375637585a382a380a3b073a253a0537053a6326532b2a032a021305320a3b7b3756375b175b173b073a253a053653232a0637053206120321086b9a3b7b375a253a05370536132603232a02150513021305320a3b7b375a253a05332a051a0532053b7b3a5a253a0533250531032a051a0a250a130a075 box12184_4_gram30_run0_eq (run_from_eq row12184Orientation.signs 32 25 0xb196b98686b5b675b175617561b491a485a3a98393626532a13264b1a8b032a071305320512086b993b892b8a3b7b6a7b98686b5b2a5b675a675b375637585a382a380a3b073a253a0537053a6326532b2a032a021305320a3b7b3756375b175b173b073a253a053653232a0637053206120 box12184_4_gram30_run32_eq (box12184_4_gram30_run64_eq))

def box12184_4_gram30 : Tree 12 := .close 89 0xb196b98686b5b675b175617561b491a485a3a98393626532a13264b1a8b032a071305320512086b993b892b8a3b7b6a7b98686b5b2a5b675a675b375637585a382a380a3b073a253a0537053a6326532b2a032a021305320a3b7b3756375b175b173b073a253a053653232a0637053206120321086b9a3b7b375a253a05370536132603232a02150513021305320a3b7b375a253a05332a051a0532053b7b3a5a253a0533250531032a051a0a250a130a075
private theorem box12184_4_gram30_checked : box12184_4_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram30_run (by decide +kernel)

private def box12184_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram29_right.bind (run row12184Orientation.signs 32 0x6375653263756532a6b56375a253653232a06375a253653232a0a3b753b7b3756375a253b3a265325310b2a5a25332a051a06370a250a1305310b0a5a0756075a05260525120))).map Grid.toRows)
private def box12184_4_gram31_run0 : Option (Grid 12) := box12184_4_gram31_run0Rows.map Grid.ofRows
private theorem box12184_4_gram31_run0_eq : (box12184_4_gram29_right.bind (run row12184Orientation.signs 32 0x6375653263756532a6b56375a253653232a06375a253653232a0a3b753b7b3756375a253b3a265325310b2a5a25332a051a06370a250a1305310b0a5a0756075a05260525120)) = box12184_4_gram31_run0 := by decide +kernel

private def box12184_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram31_run0.bind (run row12184Orientation.signs 3 0x637565326375))).map Grid.toRows)
private def box12184_4_gram31_run32 : Option (Grid 12) := box12184_4_gram31_run32Rows.map Grid.ofRows
private theorem box12184_4_gram31_run32_eq : (box12184_4_gram31_run0.bind (run row12184Orientation.signs 3 0x637565326375)) = box12184_4_gram31_run32 := by decide +kernel

private theorem box12184_4_gram31_run : box12184_4_gram29_right.bind (run row12184Orientation.signs 35 0x6375653263756532a6b56375a253653232a06375a253653232a0a3b753b7b3756375a253b3a265325310b2a5a25332a051a06370a250a1305310b0a5a0756075a05260525120) = box12184_4_gram31_run32 :=
  run_from_eq row12184Orientation.signs 32 3 0x6375653263756532a6b56375a253653232a06375a253653232a0a3b753b7b3756375a253b3a265325310b2a5a25332a051a06370a250a1305310b0a5a0756075a05260525120 box12184_4_gram31_run0_eq (box12184_4_gram31_run32_eq)

private def box12184_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram31_run32 0 0 0 7 (182742926806589) false).map Grid.toRows)
private def box12184_4_gram31_left : Option (Grid 12) := box12184_4_gram31_leftRows.map Grid.ofRows
private theorem box12184_4_gram31_left_eq : splitChild? row12184Orientation.signs box12184_4_gram31_run32 0 0 0 7 (182742926806589) false = box12184_4_gram31_left := by decide +kernel

private def box12184_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram31_run32 0 0 0 7 (182742926806589) true).map Grid.toRows)
private def box12184_4_gram31_right : Option (Grid 12) := box12184_4_gram31_rightRows.map Grid.ofRows
private theorem box12184_4_gram31_right_eq : splitChild? row12184Orientation.signs box12184_4_gram31_run32 0 0 0 7 (182742926806589) true = box12184_4_gram31_right := by decide +kernel

private def box12184_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram31_left.bind (run row12184Orientation.signs 11 0xb0736073b37563756532531086b96375653251707130))).map Grid.toRows)
private def box12184_4_gram32_run0 : Option (Grid 12) := box12184_4_gram32_run0Rows.map Grid.ofRows
private theorem box12184_4_gram32_run0_eq : (box12184_4_gram31_left.bind (run row12184Orientation.signs 11 0xb0736073b37563756532531086b96375653251707130)) = box12184_4_gram32_run0 := by decide +kernel

private theorem box12184_4_gram32_run : box12184_4_gram31_left.bind (run row12184Orientation.signs 11 0xb0736073b37563756532531086b96375653251707130) = box12184_4_gram32_run0 :=
  box12184_4_gram32_run0_eq

private def box12184_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram32_run0 0 0 0 5 (146969399315280) false).map Grid.toRows)
private def box12184_4_gram32_left : Option (Grid 12) := box12184_4_gram32_leftRows.map Grid.ofRows
private theorem box12184_4_gram32_left_eq : splitChild? row12184Orientation.signs box12184_4_gram32_run0 0 0 0 5 (146969399315280) false = box12184_4_gram32_left := by decide +kernel

private def box12184_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_4_gram32_run0 0 0 0 5 (146969399315280) true).map Grid.toRows)
private def box12184_4_gram32_right : Option (Grid 12) := box12184_4_gram32_rightRows.map Grid.ofRows
private theorem box12184_4_gram32_right_eq : splitChild? row12184Orientation.signs box12184_4_gram32_run0 0 0 0 5 (146969399315280) true = box12184_4_gram32_right := by decide +kernel

private def box12184_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram32_left.bind (run row12184Orientation.signs 2 0x73505370))).map Grid.toRows)
private def box12184_4_gram33_run0 : Option (Grid 12) := box12184_4_gram33_run0Rows.map Grid.ofRows
private theorem box12184_4_gram33_run0_eq : (box12184_4_gram32_left.bind (run row12184Orientation.signs 2 0x73505370)) = box12184_4_gram33_run0 := by decide +kernel

private theorem box12184_4_gram33_run : box12184_4_gram32_left.bind (run row12184Orientation.signs 2 0x73505370) = box12184_4_gram33_run0 :=
  box12184_4_gram33_run0_eq

def box12184_4_gram33 : Tree 12 := .close 2 0x73505370
private theorem box12184_4_gram33_checked : box12184_4_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box12184_4_gram33_run (by decide +kernel)

private def box12184_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram32_right.bind (run row12184Orientation.signs 32 0x809690a480a3605340b14031a8b086b0a98086b9b6a790b6b986b675a6756375b175b07580a3b173b073605390626532a8b086b032a0513086b992b8a3b7b6a7b986b2a5b0a5a675b3756375a07582a3a2536053a0526052653286b053705310))).map Grid.toRows)
private def box12184_4_gram34_run0 : Option (Grid 12) := box12184_4_gram34_run0Rows.map Grid.ofRows
private theorem box12184_4_gram34_run0_eq : (box12184_4_gram32_right.bind (run row12184Orientation.signs 32 0x809690a480a3605340b14031a8b086b0a98086b9b6a790b6b986b675a6756375b175b07580a3b173b073605390626532a8b086b032a0513086b992b8a3b7b6a7b986b2a5b0a5a675b3756375a07582a3a2536053a0526052653286b053705310)) = box12184_4_gram34_run0 := by decide +kernel

private def box12184_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram34_run0.bind (run row12184Orientation.signs 16 0x809690a480a3605340b14031a8b086b0a98086b9b6a790b6b986b675a6756375))).map Grid.toRows)
private def box12184_4_gram34_run32 : Option (Grid 12) := box12184_4_gram34_run32Rows.map Grid.ofRows
private theorem box12184_4_gram34_run32_eq : (box12184_4_gram34_run0.bind (run row12184Orientation.signs 16 0x809690a480a3605340b14031a8b086b0a98086b9b6a790b6b986b675a6756375)) = box12184_4_gram34_run32 := by decide +kernel

private theorem box12184_4_gram34_run : box12184_4_gram32_right.bind (run row12184Orientation.signs 48 0x809690a480a3605340b14031a8b086b0a98086b9b6a790b6b986b675a6756375b175b07580a3b173b073605390626532a8b086b032a0513086b992b8a3b7b6a7b986b2a5b0a5a675b3756375a07582a3a2536053a0526052653286b053705310) = box12184_4_gram34_run32 :=
  run_from_eq row12184Orientation.signs 32 16 0x809690a480a3605340b14031a8b086b0a98086b9b6a790b6b986b675a6756375b175b07580a3b173b073605390626532a8b086b032a0513086b992b8a3b7b6a7b986b2a5b0a5a675b3756375a07582a3a2536053a0526052653286b053705310 box12184_4_gram34_run0_eq (box12184_4_gram34_run32_eq)

def box12184_4_gram34 : Tree 12 := .close 48 0x809690a480a3605340b14031a8b086b0a98086b9b6a790b6b986b675a6756375b175b07580a3b173b073605390626532a8b086b032a0513086b992b8a3b7b6a7b986b2a5b0a5a675b3756375a07582a3a2536053a0526052653286b053705310
private theorem box12184_4_gram34_checked : box12184_4_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box12184_4_gram34_run (by decide +kernel)

def box12184_4_gram32 : Tree 12 := .split 11 0xb0736073b37563756532531086b96375653251707130 0 5 (146969399315280) box12184_4_gram33 box12184_4_gram34
private theorem box12184_4_gram32_checked : box12184_4_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box12184_4_gram32_run box12184_4_gram32_left_eq box12184_4_gram32_right_eq box12184_4_gram33_checked box12184_4_gram34_checked

private def box12184_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram31_right.bind (run row12184Orientation.signs 32 0xb196b17561b491a4b173b3a264b132a0b980a9806130a3b7b6a7b986b2a5a675b375637580a3b173b073a253b3a2b0a2536290626532904132a092b8a3b7b6a7b986b2a5a675b3756375b17591a482a3b263a2535362653240a186b053a032a06370a130513086b9b0a56375b075a0756075653251707130))).map Grid.toRows)
private def box12184_4_gram35_run0 : Option (Grid 12) := box12184_4_gram35_run0Rows.map Grid.ofRows
private theorem box12184_4_gram35_run0_eq : (box12184_4_gram31_right.bind (run row12184Orientation.signs 32 0xb196b17561b491a4b173b3a264b132a0b980a9806130a3b7b6a7b986b2a5a675b375637580a3b173b073a253b3a2b0a2536290626532904132a092b8a3b7b6a7b986b2a5a675b3756375b17591a482a3b263a2535362653240a186b053a032a06370a130513086b9b0a56375b075a0756075653251707130)) = box12184_4_gram35_run0 := by decide +kernel

private def box12184_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_4_gram35_run0.bind (run row12184Orientation.signs 28 0xb196b17561b491a4b173b3a264b132a0b980a9806130a3b7b6a7b986b2a5a675b375637580a3b173b073a253b3a2b0a25362906265329041))).map Grid.toRows)
private def box12184_4_gram35_run32 : Option (Grid 12) := box12184_4_gram35_run32Rows.map Grid.ofRows
private theorem box12184_4_gram35_run32_eq : (box12184_4_gram35_run0.bind (run row12184Orientation.signs 28 0xb196b17561b491a4b173b3a264b132a0b980a9806130a3b7b6a7b986b2a5a675b375637580a3b173b073a253b3a2b0a25362906265329041)) = box12184_4_gram35_run32 := by decide +kernel

private theorem box12184_4_gram35_run : box12184_4_gram31_right.bind (run row12184Orientation.signs 60 0xb196b17561b491a4b173b3a264b132a0b980a9806130a3b7b6a7b986b2a5a675b375637580a3b173b073a253b3a2b0a2536290626532904132a092b8a3b7b6a7b986b2a5a675b3756375b17591a482a3b263a2535362653240a186b053a032a06370a130513086b9b0a56375b075a0756075653251707130) = box12184_4_gram35_run32 :=
  run_from_eq row12184Orientation.signs 32 28 0xb196b17561b491a4b173b3a264b132a0b980a9806130a3b7b6a7b986b2a5a675b375637580a3b173b073a253b3a2b0a2536290626532904132a092b8a3b7b6a7b986b2a5a675b3756375b17591a482a3b263a2535362653240a186b053a032a06370a130513086b9b0a56375b075a0756075653251707130 box12184_4_gram35_run0_eq (box12184_4_gram35_run32_eq)

def box12184_4_gram35 : Tree 12 := .close 60 0xb196b17561b491a4b173b3a264b132a0b980a9806130a3b7b6a7b986b2a5a675b375637580a3b173b073a253b3a2b0a2536290626532904132a092b8a3b7b6a7b986b2a5a675b3756375b17591a482a3b263a2535362653240a186b053a032a06370a130513086b9b0a56375b075a0756075653251707130
private theorem box12184_4_gram35_checked : box12184_4_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box12184_4_gram35_run (by decide +kernel)

def box12184_4_gram31 : Tree 12 := .split 35 0x6375653263756532a6b56375a253653232a06375a253653232a0a3b753b7b3756375a253b3a265325310b2a5a25332a051a06370a250a1305310b0a5a0756075a05260525120 0 7 (182742926806589) box12184_4_gram32 box12184_4_gram35
private theorem box12184_4_gram31_checked : box12184_4_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box12184_4_gram31_run box12184_4_gram31_left_eq box12184_4_gram31_right_eq box12184_4_gram32_checked box12184_4_gram35_checked

def box12184_4_gram29 : Tree 12 := .split 0 0x0 0 5 (135236266643701) box12184_4_gram30 box12184_4_gram31
private theorem box12184_4_gram29_checked : box12184_4_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box12184_4_gram29_run box12184_4_gram29_left_eq box12184_4_gram29_right_eq box12184_4_gram30_checked box12184_4_gram31_checked

def box12184_4_gram23 : Tree 12 := .split 0 0x0 0 7 (159850790940001) box12184_4_gram24 box12184_4_gram29
theorem box12184_4_gram23_checked : box12184_4_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box12184_4_gram23_run box12184_4_gram23_left_eq box12184_4_gram23_right_eq box12184_4_gram24_checked box12184_4_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
