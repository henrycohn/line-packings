module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box05.Bounds

/-! # Gram checks for row 12184 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_5_gram25_run : box12184_5_gram24_left.bind (run row12184Orientation.signs 0 0x0) = box12184_5_gram24_left :=
  run_from_zero row12184Orientation.signs 0 box12184_5_gram24_left

private def box12184_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram24_left 0 0 0 7 (160380393783412) false).map Grid.toRows)
private def box12184_5_gram25_left : Option (Grid 12) := box12184_5_gram25_leftRows.map Grid.ofRows
private theorem box12184_5_gram25_left_eq : splitChild? row12184Orientation.signs box12184_5_gram24_left 0 0 0 7 (160380393783412) false = box12184_5_gram25_left := by decide +kernel

private def box12184_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram24_left 0 0 0 7 (160380393783412) true).map Grid.toRows)
private def box12184_5_gram25_right : Option (Grid 12) := box12184_5_gram25_rightRows.map Grid.ofRows
private theorem box12184_5_gram25_right_eq : splitChild? row12184Orientation.signs box12184_5_gram24_left 0 0 0 7 (160380393783412) true = box12184_5_gram25_right := by decide +kernel

private theorem box12184_5_gram26_run : box12184_5_gram25_left.bind (run row12184Orientation.signs 0 0x0) = box12184_5_gram25_left :=
  run_from_zero row12184Orientation.signs 0 box12184_5_gram25_left

private def box12184_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram25_left 0 0 0 5 (135871644451701) false).map Grid.toRows)
private def box12184_5_gram26_left : Option (Grid 12) := box12184_5_gram26_leftRows.map Grid.ofRows
private theorem box12184_5_gram26_left_eq : splitChild? row12184Orientation.signs box12184_5_gram25_left 0 0 0 5 (135871644451701) false = box12184_5_gram26_left := by decide +kernel

private def box12184_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram25_left 0 0 0 5 (135871644451701) true).map Grid.toRows)
private def box12184_5_gram26_right : Option (Grid 12) := box12184_5_gram26_rightRows.map Grid.ofRows
private theorem box12184_5_gram26_right_eq : splitChild? row12184Orientation.signs box12184_5_gram25_left 0 0 0 5 (135871644451701) true = box12184_5_gram26_right := by decide +kernel

private def box12184_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram26_left.bind (run row12184Orientation.signs 4 0x7053537070535310))).map Grid.toRows)
private def box12184_5_gram27_run0 : Option (Grid 12) := box12184_5_gram27_run0Rows.map Grid.ofRows
private theorem box12184_5_gram27_run0_eq : (box12184_5_gram26_left.bind (run row12184Orientation.signs 4 0x7053537070535310)) = box12184_5_gram27_run0 := by decide +kernel

private theorem box12184_5_gram27_run : box12184_5_gram26_left.bind (run row12184Orientation.signs 4 0x7053537070535310) = box12184_5_gram27_run0 :=
  box12184_5_gram27_run0_eq

def box12184_5_gram27 : Tree 12 := .close 4 0x7053537070535310
private theorem box12184_5_gram27_checked : box12184_5_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram27_run (by decide +kernel)

private def box12184_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram26_right.bind (run row12184Orientation.signs 2 0x53105120))).map Grid.toRows)
private def box12184_5_gram28_run0 : Option (Grid 12) := box12184_5_gram28_run0Rows.map Grid.ofRows
private theorem box12184_5_gram28_run0_eq : (box12184_5_gram26_right.bind (run row12184Orientation.signs 2 0x53105120)) = box12184_5_gram28_run0 := by decide +kernel

private theorem box12184_5_gram28_run : box12184_5_gram26_right.bind (run row12184Orientation.signs 2 0x53105120) = box12184_5_gram28_run0 :=
  box12184_5_gram28_run0_eq

private def box12184_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram28_run0 0 0 0 7 (137568341385063) false).map Grid.toRows)
private def box12184_5_gram28_left : Option (Grid 12) := box12184_5_gram28_leftRows.map Grid.ofRows
private theorem box12184_5_gram28_left_eq : splitChild? row12184Orientation.signs box12184_5_gram28_run0 0 0 0 7 (137568341385063) false = box12184_5_gram28_left := by decide +kernel

private def box12184_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram28_run0 0 0 0 7 (137568341385063) true).map Grid.toRows)
private def box12184_5_gram28_right : Option (Grid 12) := box12184_5_gram28_rightRows.map Grid.ofRows
private theorem box12184_5_gram28_right_eq : splitChild? row12184Orientation.signs box12184_5_gram28_run0 0 0 0 7 (137568341385063) true = box12184_5_gram28_right := by decide +kernel

private def box12184_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram28_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_5_gram29_run0 : Option (Grid 12) := box12184_5_gram29_run0Rows.map Grid.ofRows
private theorem box12184_5_gram29_run0_eq : (box12184_5_gram28_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_5_gram29_run0 := by decide +kernel

private theorem box12184_5_gram29_run : box12184_5_gram28_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_5_gram29_run0 :=
  box12184_5_gram29_run0_eq

def box12184_5_gram29 : Tree 12 := .close 2 0x70535370
private theorem box12184_5_gram29_checked : box12184_5_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram29_run (by decide +kernel)

private def box12184_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram28_right.bind (run row12184Orientation.signs 3 0x735050735370))).map Grid.toRows)
private def box12184_5_gram30_run0 : Option (Grid 12) := box12184_5_gram30_run0Rows.map Grid.ofRows
private theorem box12184_5_gram30_run0_eq : (box12184_5_gram28_right.bind (run row12184Orientation.signs 3 0x735050735370)) = box12184_5_gram30_run0 := by decide +kernel

private theorem box12184_5_gram30_run : box12184_5_gram28_right.bind (run row12184Orientation.signs 3 0x735050735370) = box12184_5_gram30_run0 :=
  box12184_5_gram30_run0_eq

def box12184_5_gram30 : Tree 12 := .close 3 0x735050735370
private theorem box12184_5_gram30_checked : box12184_5_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box12184_5_gram30_run (by decide +kernel)

def box12184_5_gram28 : Tree 12 := .split 2 0x53105120 0 7 (137568341385063) box12184_5_gram29 box12184_5_gram30
private theorem box12184_5_gram28_checked : box12184_5_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box12184_5_gram28_run box12184_5_gram28_left_eq box12184_5_gram28_right_eq box12184_5_gram29_checked box12184_5_gram30_checked

def box12184_5_gram26 : Tree 12 := .split 0 0x0 0 5 (135871644451701) box12184_5_gram27 box12184_5_gram28
private theorem box12184_5_gram26_checked : box12184_5_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box12184_5_gram26_run box12184_5_gram26_left_eq box12184_5_gram26_right_eq box12184_5_gram27_checked box12184_5_gram28_checked

private theorem box12184_5_gram31_run : box12184_5_gram25_right.bind (run row12184Orientation.signs 0 0x0) = box12184_5_gram25_right :=
  run_from_zero row12184Orientation.signs 0 box12184_5_gram25_right

private def box12184_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram25_right 0 0 0 5 (135871644451701) false).map Grid.toRows)
private def box12184_5_gram31_left : Option (Grid 12) := box12184_5_gram31_leftRows.map Grid.ofRows
private theorem box12184_5_gram31_left_eq : splitChild? row12184Orientation.signs box12184_5_gram25_right 0 0 0 5 (135871644451701) false = box12184_5_gram31_left := by decide +kernel

private def box12184_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram25_right 0 0 0 5 (135871644451701) true).map Grid.toRows)
private def box12184_5_gram31_right : Option (Grid 12) := box12184_5_gram31_rightRows.map Grid.ofRows
private theorem box12184_5_gram31_right_eq : splitChild? row12184Orientation.signs box12184_5_gram25_right 0 0 0 5 (135871644451701) true = box12184_5_gram31_right := by decide +kernel

private def box12184_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram31_left.bind (run row12184Orientation.signs 32 0xb1966175b16561b491a4b983a98393626532a13264b1a8b032a021305320512093b892b8a3b7b6a7b98686b5b2a5b675a675b3756375b17585a382a380a3b073b263a253a053b0a26532613232a07130213053206120512086b9a3b7b6a7b2a5a675b3756375a253a0537053a632653232a021305320a3b7b3756375b173b073a253a053653232a0632053203210a3b7b375a253a0532150513021305320a3b7b37532a051a0a130532053b7b3a5a253a0533250531032a051a0a250a130a075))).map Grid.toRows)
private def box12184_5_gram32_run0 : Option (Grid 12) := box12184_5_gram32_run0Rows.map Grid.ofRows
private theorem box12184_5_gram32_run0_eq : (box12184_5_gram31_left.bind (run row12184Orientation.signs 32 0xb1966175b16561b491a4b983a98393626532a13264b1a8b032a021305320512093b892b8a3b7b6a7b98686b5b2a5b675a675b3756375b17585a382a380a3b073b263a253a053b0a26532613232a07130213053206120512086b9a3b7b6a7b2a5a675b3756375a253a0537053a632653232a021305320a3b7b3756375b173b073a253a053653232a0632053203210a3b7b375a253a0532150513021305320a3b7b37532a051a0a130532053b7b3a5a253a0533250531032a051a0a250a130a075)) = box12184_5_gram32_run0 := by decide +kernel

private def box12184_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram32_run0.bind (run row12184Orientation.signs 32 0xb1966175b16561b491a4b983a98393626532a13264b1a8b032a021305320512093b892b8a3b7b6a7b98686b5b2a5b675a675b3756375b17585a382a380a3b073b263a253a053b0a26532613232a07130213053206120512086b9a3b7b6a7b2a5a675b3756375a253a0537053a632653232a021305320a3b7b3756375b173b073))).map Grid.toRows)
private def box12184_5_gram32_run32 : Option (Grid 12) := box12184_5_gram32_run32Rows.map Grid.ofRows
private theorem box12184_5_gram32_run32_eq : (box12184_5_gram32_run0.bind (run row12184Orientation.signs 32 0xb1966175b16561b491a4b983a98393626532a13264b1a8b032a021305320512093b892b8a3b7b6a7b98686b5b2a5b675a675b3756375b17585a382a380a3b073b263a253a053b0a26532613232a07130213053206120512086b9a3b7b6a7b2a5a675b3756375a253a0537053a632653232a021305320a3b7b3756375b173b073)) = box12184_5_gram32_run32 := by decide +kernel

private def box12184_5_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram32_run32.bind (run row12184Orientation.signs 32 0xb1966175b16561b491a4b983a98393626532a13264b1a8b032a021305320512093b892b8a3b7b6a7b98686b5b2a5b675a675b3756375b17585a382a380a3b073))).map Grid.toRows)
private def box12184_5_gram32_run64 : Option (Grid 12) := box12184_5_gram32_run64Rows.map Grid.ofRows
private theorem box12184_5_gram32_run64_eq : (box12184_5_gram32_run32.bind (run row12184Orientation.signs 32 0xb1966175b16561b491a4b983a98393626532a13264b1a8b032a021305320512093b892b8a3b7b6a7b98686b5b2a5b675a675b3756375b17585a382a380a3b073)) = box12184_5_gram32_run64 := by decide +kernel

private theorem box12184_5_gram32_run : box12184_5_gram31_left.bind (run row12184Orientation.signs 96 0xb1966175b16561b491a4b983a98393626532a13264b1a8b032a021305320512093b892b8a3b7b6a7b98686b5b2a5b675a675b3756375b17585a382a380a3b073b263a253a053b0a26532613232a07130213053206120512086b9a3b7b6a7b2a5a675b3756375a253a0537053a632653232a021305320a3b7b3756375b173b073a253a053653232a0632053203210a3b7b375a253a0532150513021305320a3b7b37532a051a0a130532053b7b3a5a253a0533250531032a051a0a250a130a075) = box12184_5_gram32_run64 :=
  run_from_eq row12184Orientation.signs 32 64 0xb1966175b16561b491a4b983a98393626532a13264b1a8b032a021305320512093b892b8a3b7b6a7b98686b5b2a5b675a675b3756375b17585a382a380a3b073b263a253a053b0a26532613232a07130213053206120512086b9a3b7b6a7b2a5a675b3756375a253a0537053a632653232a021305320a3b7b3756375b173b073a253a053653232a0632053203210a3b7b375a253a0532150513021305320a3b7b37532a051a0a130532053b7b3a5a253a0533250531032a051a0a250a130a075 box12184_5_gram32_run0_eq (run_from_eq row12184Orientation.signs 32 32 0xb1966175b16561b491a4b983a98393626532a13264b1a8b032a021305320512093b892b8a3b7b6a7b98686b5b2a5b675a675b3756375b17585a382a380a3b073b263a253a053b0a26532613232a07130213053206120512086b9a3b7b6a7b2a5a675b3756375a253a0537053a632653232a021305320a3b7b3756375b173b073 box12184_5_gram32_run32_eq (box12184_5_gram32_run64_eq))

def box12184_5_gram32 : Tree 12 := .close 96 0xb1966175b16561b491a4b983a98393626532a13264b1a8b032a021305320512093b892b8a3b7b6a7b98686b5b2a5b675a675b3756375b17585a382a380a3b073b263a253a053b0a26532613232a07130213053206120512086b9a3b7b6a7b2a5a675b3756375a253a0537053a632653232a021305320a3b7b3756375b173b073a253a053653232a0632053203210a3b7b375a253a0532150513021305320a3b7b37532a051a0a130532053b7b3a5a253a0533250531032a051a0a250a130a075
private theorem box12184_5_gram32_checked : box12184_5_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram32_run (by decide +kernel)

private def box12184_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram31_right.bind (run row12184Orientation.signs 32 0x86b932a0b6a7a6756375a253653232a0a6b56375653263756532637580a3b073a253653232a063756532a3b753b7b3756375a253b3a2653290415310b2a5a25340a132a051a06370a250a1305310b0a5a0756075a05260525120))).map Grid.toRows)
private def box12184_5_gram33_run0 : Option (Grid 12) := box12184_5_gram33_run0Rows.map Grid.ofRows
private theorem box12184_5_gram33_run0_eq : (box12184_5_gram31_right.bind (run row12184Orientation.signs 32 0x86b932a0b6a7a6756375a253653232a0a6b56375653263756532637580a3b073a253653232a063756532a3b753b7b3756375a253b3a2653290415310b2a5a25340a132a051a06370a250a1305310b0a5a0756075a05260525120)) = box12184_5_gram33_run0 := by decide +kernel

private def box12184_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram33_run0.bind (run row12184Orientation.signs 13 0x86b932a0b6a7a6756375a253653232a0a6b56375653263756532))).map Grid.toRows)
private def box12184_5_gram33_run32 : Option (Grid 12) := box12184_5_gram33_run32Rows.map Grid.ofRows
private theorem box12184_5_gram33_run32_eq : (box12184_5_gram33_run0.bind (run row12184Orientation.signs 13 0x86b932a0b6a7a6756375a253653232a0a6b56375653263756532)) = box12184_5_gram33_run32 := by decide +kernel

private theorem box12184_5_gram33_run : box12184_5_gram31_right.bind (run row12184Orientation.signs 45 0x86b932a0b6a7a6756375a253653232a0a6b56375653263756532637580a3b073a253653232a063756532a3b753b7b3756375a253b3a2653290415310b2a5a25340a132a051a06370a250a1305310b0a5a0756075a05260525120) = box12184_5_gram33_run32 :=
  run_from_eq row12184Orientation.signs 32 13 0x86b932a0b6a7a6756375a253653232a0a6b56375653263756532637580a3b073a253653232a063756532a3b753b7b3756375a253b3a2653290415310b2a5a25340a132a051a06370a250a1305310b0a5a0756075a05260525120 box12184_5_gram33_run0_eq (box12184_5_gram33_run32_eq)

private def box12184_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram33_run32 0 0 0 7 (183192446181761) false).map Grid.toRows)
private def box12184_5_gram33_left : Option (Grid 12) := box12184_5_gram33_leftRows.map Grid.ofRows
private theorem box12184_5_gram33_left_eq : splitChild? row12184Orientation.signs box12184_5_gram33_run32 0 0 0 7 (183192446181761) false = box12184_5_gram33_left := by decide +kernel

private def box12184_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram33_run32 0 0 0 7 (183192446181761) true).map Grid.toRows)
private def box12184_5_gram33_right : Option (Grid 12) := box12184_5_gram33_rightRows.map Grid.ofRows
private theorem box12184_5_gram33_right_eq : splitChild? row12184Orientation.signs box12184_5_gram33_run32 0 0 0 7 (183192446181761) true = box12184_5_gram33_right := by decide +kernel

private def box12184_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram33_left.bind (run row12184Orientation.signs 5 0xb986b07386b051707130))).map Grid.toRows)
private def box12184_5_gram34_run0 : Option (Grid 12) := box12184_5_gram34_run0Rows.map Grid.ofRows
private theorem box12184_5_gram34_run0_eq : (box12184_5_gram33_left.bind (run row12184Orientation.signs 5 0xb986b07386b051707130)) = box12184_5_gram34_run0 := by decide +kernel

private theorem box12184_5_gram34_run : box12184_5_gram33_left.bind (run row12184Orientation.signs 5 0xb986b07386b051707130) = box12184_5_gram34_run0 :=
  box12184_5_gram34_run0_eq

private def box12184_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram34_run0 0 0 0 5 (147560453473102) false).map Grid.toRows)
private def box12184_5_gram34_left : Option (Grid 12) := box12184_5_gram34_leftRows.map Grid.ofRows
private theorem box12184_5_gram34_left_eq : splitChild? row12184Orientation.signs box12184_5_gram34_run0 0 0 0 5 (147560453473102) false = box12184_5_gram34_left := by decide +kernel

private def box12184_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram34_run0 0 0 0 5 (147560453473102) true).map Grid.toRows)
private def box12184_5_gram34_right : Option (Grid 12) := box12184_5_gram34_rightRows.map Grid.ofRows
private theorem box12184_5_gram34_right_eq : splitChild? row12184Orientation.signs box12184_5_gram34_run0 0 0 0 5 (147560453473102) true = box12184_5_gram34_right := by decide +kernel

private def box12184_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram34_left.bind (run row12184Orientation.signs 2 0x73505370))).map Grid.toRows)
private def box12184_5_gram35_run0 : Option (Grid 12) := box12184_5_gram35_run0Rows.map Grid.ofRows
private theorem box12184_5_gram35_run0_eq : (box12184_5_gram34_left.bind (run row12184Orientation.signs 2 0x73505370)) = box12184_5_gram35_run0 := by decide +kernel

private theorem box12184_5_gram35_run : box12184_5_gram34_left.bind (run row12184Orientation.signs 2 0x73505370) = box12184_5_gram35_run0 :=
  box12184_5_gram35_run0_eq

def box12184_5_gram35 : Tree 12 := .close 2 0x73505370
private theorem box12184_5_gram35_checked : box12184_5_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram35_run (by decide +kernel)

private def box12184_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram34_right.bind (run row12184Orientation.signs 32 0x403143a04310409890b640b68496b98690a480a340b1a8b086b064b084a0a980b13086b9a3b7b6a7b986a675b375b175b07580a3b07360539062653240a1a8b086b032a0637053705360a250a130513092b8a3b7b2a5b0a5b375a075607582a3a253a052605251705310))).map Grid.toRows)
private def box12184_5_gram36_run0 : Option (Grid 12) := box12184_5_gram36_run0Rows.map Grid.ofRows
private theorem box12184_5_gram36_run0_eq : (box12184_5_gram34_right.bind (run row12184Orientation.signs 32 0x403143a04310409890b640b68496b98690a480a340b1a8b086b064b084a0a980b13086b9a3b7b6a7b986a675b375b175b07580a3b07360539062653240a1a8b086b032a0637053705360a250a130513092b8a3b7b2a5b0a5b375a075607582a3a253a052605251705310)) = box12184_5_gram36_run0 := by decide +kernel

private def box12184_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram36_run0.bind (run row12184Orientation.signs 21 0x403143a04310409890b640b68496b98690a480a340b1a8b086b064b084a0a980b13086b9a3b7b6a7b986))).map Grid.toRows)
private def box12184_5_gram36_run32 : Option (Grid 12) := box12184_5_gram36_run32Rows.map Grid.ofRows
private theorem box12184_5_gram36_run32_eq : (box12184_5_gram36_run0.bind (run row12184Orientation.signs 21 0x403143a04310409890b640b68496b98690a480a340b1a8b086b064b084a0a980b13086b9a3b7b6a7b986)) = box12184_5_gram36_run32 := by decide +kernel

private theorem box12184_5_gram36_run : box12184_5_gram34_right.bind (run row12184Orientation.signs 53 0x403143a04310409890b640b68496b98690a480a340b1a8b086b064b084a0a980b13086b9a3b7b6a7b986a675b375b175b07580a3b07360539062653240a1a8b086b032a0637053705360a250a130513092b8a3b7b2a5b0a5b375a075607582a3a253a052605251705310) = box12184_5_gram36_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0x403143a04310409890b640b68496b98690a480a340b1a8b086b064b084a0a980b13086b9a3b7b6a7b986a675b375b175b07580a3b07360539062653240a1a8b086b032a0637053705360a250a130513092b8a3b7b2a5b0a5b375a075607582a3a253a052605251705310 box12184_5_gram36_run0_eq (box12184_5_gram36_run32_eq)

def box12184_5_gram36 : Tree 12 := .close 53 0x403143a04310409890b640b68496b98690a480a340b1a8b086b064b084a0a980b13086b9a3b7b6a7b986a675b375b175b07580a3b07360539062653240a1a8b086b032a0637053705360a250a130513092b8a3b7b2a5b0a5b375a075607582a3a253a052605251705310
private theorem box12184_5_gram36_checked : box12184_5_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box12184_5_gram36_run (by decide +kernel)

def box12184_5_gram34 : Tree 12 := .split 5 0xb986b07386b051707130 0 5 (147560453473102) box12184_5_gram35 box12184_5_gram36
private theorem box12184_5_gram34_checked : box12184_5_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box12184_5_gram34_run box12184_5_gram34_left_eq box12184_5_gram34_right_eq box12184_5_gram35_checked box12184_5_gram36_checked

private def box12184_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram33_right.bind (run row12184Orientation.signs 32 0xb19661b491a4b173b3a264b132a0b980a980a1306130a3b7b6a7b2a5a675b375637580a39083b173b073a253b3a2b0a2536290626532b13232a021a0213093b892b8a3b7b986b2a5b375637582a380a3b263a2535362653286b053a032a0637086b9b6a7b986b0a5a6756375b175b075a075607580a3a073653286b051707130))).map Grid.toRows)
private def box12184_5_gram37_run0 : Option (Grid 12) := box12184_5_gram37_run0Rows.map Grid.ofRows
private theorem box12184_5_gram37_run0_eq : (box12184_5_gram33_right.bind (run row12184Orientation.signs 32 0xb19661b491a4b173b3a264b132a0b980a980a1306130a3b7b6a7b2a5a675b375637580a39083b173b073a253b3a2b0a2536290626532b13232a021a0213093b892b8a3b7b986b2a5b375637582a380a3b263a2535362653286b053a032a0637086b9b6a7b986b0a5a6756375b175b075a075607580a3a073653286b051707130)) = box12184_5_gram37_run0 := by decide +kernel

private def box12184_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram37_run0.bind (run row12184Orientation.signs 32 0xb19661b491a4b173b3a264b132a0b980a980a1306130a3b7b6a7b2a5a675b375637580a39083b173b073a253b3a2b0a2536290626532b13232a021a0213093b8))).map Grid.toRows)
private def box12184_5_gram37_run32 : Option (Grid 12) := box12184_5_gram37_run32Rows.map Grid.ofRows
private theorem box12184_5_gram37_run32_eq : (box12184_5_gram37_run0.bind (run row12184Orientation.signs 32 0xb19661b491a4b173b3a264b132a0b980a980a1306130a3b7b6a7b2a5a675b375637580a39083b173b073a253b3a2b0a2536290626532b13232a021a0213093b8)) = box12184_5_gram37_run32 := by decide +kernel

private theorem box12184_5_gram37_run : box12184_5_gram33_right.bind (run row12184Orientation.signs 64 0xb19661b491a4b173b3a264b132a0b980a980a1306130a3b7b6a7b2a5a675b375637580a39083b173b073a253b3a2b0a2536290626532b13232a021a0213093b892b8a3b7b986b2a5b375637582a380a3b263a2535362653286b053a032a0637086b9b6a7b986b0a5a6756375b175b075a075607580a3a073653286b051707130) = box12184_5_gram37_run32 :=
  run_from_eq row12184Orientation.signs 32 32 0xb19661b491a4b173b3a264b132a0b980a980a1306130a3b7b6a7b2a5a675b375637580a39083b173b073a253b3a2b0a2536290626532b13232a021a0213093b892b8a3b7b986b2a5b375637582a380a3b263a2535362653286b053a032a0637086b9b6a7b986b0a5a6756375b175b075a075607580a3a073653286b051707130 box12184_5_gram37_run0_eq (box12184_5_gram37_run32_eq)

def box12184_5_gram37 : Tree 12 := .close 64 0xb19661b491a4b173b3a264b132a0b980a980a1306130a3b7b6a7b2a5a675b375637580a39083b173b073a253b3a2b0a2536290626532b13232a021a0213093b892b8a3b7b986b2a5b375637582a380a3b263a2535362653286b053a032a0637086b9b6a7b986b0a5a6756375b175b075a075607580a3a073653286b051707130
private theorem box12184_5_gram37_checked : box12184_5_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box12184_5_gram37_run (by decide +kernel)

def box12184_5_gram33 : Tree 12 := .split 45 0x86b932a0b6a7a6756375a253653232a0a6b56375653263756532637580a3b073a253653232a063756532a3b753b7b3756375a253b3a2653290415310b2a5a25340a132a051a06370a250a1305310b0a5a0756075a05260525120 0 7 (183192446181761) box12184_5_gram34 box12184_5_gram37
private theorem box12184_5_gram33_checked : box12184_5_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box12184_5_gram33_run box12184_5_gram33_left_eq box12184_5_gram33_right_eq box12184_5_gram34_checked box12184_5_gram37_checked

def box12184_5_gram31 : Tree 12 := .split 0 0x0 0 5 (135871644451701) box12184_5_gram32 box12184_5_gram33
private theorem box12184_5_gram31_checked : box12184_5_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box12184_5_gram31_run box12184_5_gram31_left_eq box12184_5_gram31_right_eq box12184_5_gram32_checked box12184_5_gram33_checked

def box12184_5_gram25 : Tree 12 := .split 0 0x0 0 7 (160380393783412) box12184_5_gram26 box12184_5_gram31
theorem box12184_5_gram25_checked : box12184_5_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box12184_5_gram25_run box12184_5_gram25_left_eq box12184_5_gram25_right_eq box12184_5_gram26_checked box12184_5_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
