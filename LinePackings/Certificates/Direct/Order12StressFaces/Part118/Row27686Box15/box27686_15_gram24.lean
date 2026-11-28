module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram24_run : box27686_15_gram23_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram23_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram23_left

private def box27686_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram23_left 0 0 1 7 (-160479671668762) false).map Grid.toRows)
private def box27686_15_gram24_left : Option (Grid 12) := box27686_15_gram24_leftRows.map Grid.ofRows
private theorem box27686_15_gram24_left_eq : splitChild? row27686Orientation.signs box27686_15_gram23_left 0 0 1 7 (-160479671668762) false = box27686_15_gram24_left := by decide +kernel

private def box27686_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram23_left 0 0 1 7 (-160479671668762) true).map Grid.toRows)
private def box27686_15_gram24_right : Option (Grid 12) := box27686_15_gram24_rightRows.map Grid.ofRows
private theorem box27686_15_gram24_right_eq : splitChild? row27686Orientation.signs box27686_15_gram23_left 0 0 1 7 (-160479671668762) true = box27686_15_gram24_right := by decide +kernel

private def box27686_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram24_left.bind (run row27686Orientation.signs 8 0x43919541917454712170974075a17041))).map Grid.toRows)
private def box27686_15_gram25_run0 : Option (Grid 12) := box27686_15_gram25_run0Rows.map Grid.ofRows
private theorem box27686_15_gram25_run0_eq : (box27686_15_gram24_left.bind (run row27686Orientation.signs 8 0x43919541917454712170974075a17041)) = box27686_15_gram25_run0 := by decide +kernel

private theorem box27686_15_gram25_run : box27686_15_gram24_left.bind (run row27686Orientation.signs 8 0x43919541917454712170974075a17041) = box27686_15_gram25_run0 :=
  box27686_15_gram25_run0_eq

private def box27686_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram25_run0 0 0 1 10 (67952274218334) false).map Grid.toRows)
private def box27686_15_gram25_left : Option (Grid 12) := box27686_15_gram25_leftRows.map Grid.ofRows
private theorem box27686_15_gram25_left_eq : splitChild? row27686Orientation.signs box27686_15_gram25_run0 0 0 1 10 (67952274218334) false = box27686_15_gram25_left := by decide +kernel

private def box27686_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram25_run0 0 0 1 10 (67952274218334) true).map Grid.toRows)
private def box27686_15_gram25_right : Option (Grid 12) := box27686_15_gram25_rightRows.map Grid.ofRows
private theorem box27686_15_gram25_right_eq : splitChild? row27686Orientation.signs box27686_15_gram25_run0 0 0 1 10 (67952274218334) true = box27686_15_gram25_right := by decide +kernel

private def box27686_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram25_left.bind (run row27686Orientation.signs 32 0x917497839182718298528732853282a1a271a2517341923185215321437097409540321082a752a721a7437571a495739273a15275a154a1a471a271a251734175215321702150219740321052a721a771a4a1524391a471a271a25152a721a79173a152a271a251703121a792b671a4a471a25152a721a771a4a174a2519670974021a7a471a271a25121a771a4a174a471a25121a771a4a1747652a471a25152a721a771a4a17475a1a471a271a251703121a771a4a174a451a251))).map Grid.toRows)
private def box27686_15_gram26_run0 : Option (Grid 12) := box27686_15_gram26_run0Rows.map Grid.ofRows
private theorem box27686_15_gram26_run0_eq : (box27686_15_gram25_left.bind (run row27686Orientation.signs 32 0x917497839182718298528732853282a1a271a2517341923185215321437097409540321082a752a721a7437571a495739273a15275a154a1a471a271a251734175215321702150219740321052a721a771a4a1524391a471a271a25152a721a79173a152a271a251703121a792b671a4a471a25152a721a771a4a174a2519670974021a7a471a271a25121a771a4a174a471a25121a771a4a1747652a471a25152a721a771a4a17475a1a471a271a251703121a771a4a174a451a251)) = box27686_15_gram26_run0 := by decide +kernel

private def box27686_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram26_run0.bind (run row27686Orientation.signs 32 0x917497839182718298528732853282a1a271a2517341923185215321437097409540321082a752a721a7437571a495739273a15275a154a1a471a271a251734175215321702150219740321052a721a771a4a1524391a471a271a25152a721a79173a152a271a251703121a792b671a4a471a25152a721a771a4a174))).map Grid.toRows)
private def box27686_15_gram26_run32 : Option (Grid 12) := box27686_15_gram26_run32Rows.map Grid.ofRows
private theorem box27686_15_gram26_run32_eq : (box27686_15_gram26_run0.bind (run row27686Orientation.signs 32 0x917497839182718298528732853282a1a271a2517341923185215321437097409540321082a752a721a7437571a495739273a15275a154a1a471a271a251734175215321702150219740321052a721a771a4a1524391a471a271a25152a721a79173a152a271a251703121a792b671a4a471a25152a721a771a4a174)) = box27686_15_gram26_run32 := by decide +kernel

private def box27686_15_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram26_run32.bind (run row27686Orientation.signs 30 0x917497839182718298528732853282a1a271a2517341923185215321437097409540321082a752a721a7437571a495739273a15275a154a1a471a271))).map Grid.toRows)
private def box27686_15_gram26_run64 : Option (Grid 12) := box27686_15_gram26_run64Rows.map Grid.ofRows
private theorem box27686_15_gram26_run64_eq : (box27686_15_gram26_run32.bind (run row27686Orientation.signs 30 0x917497839182718298528732853282a1a271a2517341923185215321437097409540321082a752a721a7437571a495739273a15275a154a1a471a271)) = box27686_15_gram26_run64 := by decide +kernel

private theorem box27686_15_gram26_run : box27686_15_gram25_left.bind (run row27686Orientation.signs 94 0x917497839182718298528732853282a1a271a2517341923185215321437097409540321082a752a721a7437571a495739273a15275a154a1a471a271a251734175215321702150219740321052a721a771a4a1524391a471a271a25152a721a79173a152a271a251703121a792b671a4a471a25152a721a771a4a174a2519670974021a7a471a271a25121a771a4a174a471a25121a771a4a1747652a471a25152a721a771a4a17475a1a471a271a251703121a771a4a174a451a251) = box27686_15_gram26_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x917497839182718298528732853282a1a271a2517341923185215321437097409540321082a752a721a7437571a495739273a15275a154a1a471a271a251734175215321702150219740321052a721a771a4a1524391a471a271a25152a721a79173a152a271a251703121a792b671a4a471a25152a721a771a4a174a2519670974021a7a471a271a25121a771a4a174a471a25121a771a4a1747652a471a25152a721a771a4a17475a1a471a271a251703121a771a4a174a451a251 box27686_15_gram26_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x917497839182718298528732853282a1a271a2517341923185215321437097409540321082a752a721a7437571a495739273a15275a154a1a471a271a251734175215321702150219740321052a721a771a4a1524391a471a271a25152a721a79173a152a271a251703121a792b671a4a471a25152a721a771a4a174 box27686_15_gram26_run32_eq (box27686_15_gram26_run64_eq))

def box27686_15_gram26 : Tree 12 := .close 94 0x917497839182718298528732853282a1a271a2517341923185215321437097409540321082a752a721a7437571a495739273a15275a154a1a471a271a251734175215321702150219740321052a721a771a4a1524391a471a271a25152a721a79173a152a271a251703121a792b671a4a471a25152a721a771a4a174a2519670974021a7a471a271a25121a771a4a174a471a25121a771a4a1747652a471a25152a721a771a4a17475a1a471a271a251703121a771a4a174a451a251
private theorem box27686_15_gram26_checked : box27686_15_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram26_run (by decide +kernel)

private def box27686_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram25_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_15_gram27_run0 : Option (Grid 12) := box27686_15_gram27_run0Rows.map Grid.ofRows
private theorem box27686_15_gram27_run0_eq : (box27686_15_gram25_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_15_gram27_run0 := by decide +kernel

private theorem box27686_15_gram27_run : box27686_15_gram25_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_15_gram27_run0 :=
  box27686_15_gram27_run0_eq

private def box27686_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram27_run0 0 0 3 7 (-56193265633395) false).map Grid.toRows)
private def box27686_15_gram27_left : Option (Grid 12) := box27686_15_gram27_leftRows.map Grid.ofRows
private theorem box27686_15_gram27_left_eq : splitChild? row27686Orientation.signs box27686_15_gram27_run0 0 0 3 7 (-56193265633395) false = box27686_15_gram27_left := by decide +kernel

private def box27686_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram27_run0 0 0 3 7 (-56193265633395) true).map Grid.toRows)
private def box27686_15_gram27_right : Option (Grid 12) := box27686_15_gram27_rightRows.map Grid.ofRows
private theorem box27686_15_gram27_right_eq : splitChild? row27686Orientation.signs box27686_15_gram27_run0 0 0 3 7 (-56193265633395) true = box27686_15_gram27_right := by decide +kernel

private def box27686_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram27_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983191734391a47197407130917370317130))).map Grid.toRows)
private def box27686_15_gram28_run0 : Option (Grid 12) := box27686_15_gram28_run0Rows.map Grid.ofRows
private theorem box27686_15_gram28_run0_eq : (box27686_15_gram27_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983191734391a47197407130917370317130)) = box27686_15_gram28_run0 := by decide +kernel

private theorem box27686_15_gram28_run : box27686_15_gram27_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983191734391a47197407130917370317130) = box27686_15_gram28_run0 :=
  box27686_15_gram28_run0_eq

def box27686_15_gram28 : Tree 12 := .close 13 0x73a88793a3417341983191734391a47197407130917370317130
private theorem box27686_15_gram28_checked : box27686_15_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram28_run (by decide +kernel)

private def box27686_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram27_right.bind (run row27686Orientation.signs 10 0x4031974071309073437170317130703143707130))).map Grid.toRows)
private def box27686_15_gram29_run0 : Option (Grid 12) := box27686_15_gram29_run0Rows.map Grid.ofRows
private theorem box27686_15_gram29_run0_eq : (box27686_15_gram27_right.bind (run row27686Orientation.signs 10 0x4031974071309073437170317130703143707130)) = box27686_15_gram29_run0 := by decide +kernel

private theorem box27686_15_gram29_run : box27686_15_gram27_right.bind (run row27686Orientation.signs 10 0x4031974071309073437170317130703143707130) = box27686_15_gram29_run0 :=
  box27686_15_gram29_run0_eq

private def box27686_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram29_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram29_left : Option (Grid 12) := box27686_15_gram29_leftRows.map Grid.ofRows
private theorem box27686_15_gram29_left_eq : splitChild? row27686Orientation.signs box27686_15_gram29_run0 0 0 1 10 (91084123580941) false = box27686_15_gram29_left := by decide +kernel

private def box27686_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram29_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram29_right : Option (Grid 12) := box27686_15_gram29_rightRows.map Grid.ofRows
private theorem box27686_15_gram29_right_eq : splitChild? row27686Orientation.signs box27686_15_gram29_run0 0 0 1 10 (91084123580941) true = box27686_15_gram29_right := by decide +kernel

private def box27686_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram29_left.bind (run row27686Orientation.signs 10 0xa097a983a970987087a380a3a341a041a471a071))).map Grid.toRows)
private def box27686_15_gram30_run0 : Option (Grid 12) := box27686_15_gram30_run0Rows.map Grid.ofRows
private theorem box27686_15_gram30_run0_eq : (box27686_15_gram29_left.bind (run row27686Orientation.signs 10 0xa097a983a970987087a380a3a341a041a471a071)) = box27686_15_gram30_run0 := by decide +kernel

private theorem box27686_15_gram30_run : box27686_15_gram29_left.bind (run row27686Orientation.signs 10 0xa097a983a970987087a380a3a341a041a471a071) = box27686_15_gram30_run0 :=
  box27686_15_gram30_run0_eq

def box27686_15_gram30 : Tree 12 := .close 10 0xa097a983a970987087a380a3a341a041a471a071
private theorem box27686_15_gram30_checked : box27686_15_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram30_run (by decide +kernel)

private def box27686_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram29_right.bind (run row27686Orientation.signs 13 0xa097a094a983a970987087a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_15_gram31_run0 : Option (Grid 12) := box27686_15_gram31_run0Rows.map Grid.ofRows
private theorem box27686_15_gram31_run0_eq : (box27686_15_gram29_right.bind (run row27686Orientation.signs 13 0xa097a094a983a970987087a380a3a051a341a041504154a1a471)) = box27686_15_gram31_run0 := by decide +kernel

private theorem box27686_15_gram31_run : box27686_15_gram29_right.bind (run row27686Orientation.signs 13 0xa097a094a983a970987087a380a3a051a341a041504154a1a471) = box27686_15_gram31_run0 :=
  box27686_15_gram31_run0_eq

def box27686_15_gram31 : Tree 12 := .close 13 0xa097a094a983a970987087a380a3a051a341a041504154a1a471
private theorem box27686_15_gram31_checked : box27686_15_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram31_run (by decide +kernel)

def box27686_15_gram29 : Tree 12 := .split 10 0x4031974071309073437170317130703143707130 1 10 (91084123580941) box27686_15_gram30 box27686_15_gram31
private theorem box27686_15_gram29_checked : box27686_15_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram29_run box27686_15_gram29_left_eq box27686_15_gram29_right_eq box27686_15_gram30_checked box27686_15_gram31_checked

def box27686_15_gram27 : Tree 12 := .split 1 0xa974 3 7 (-56193265633395) box27686_15_gram28 box27686_15_gram29
private theorem box27686_15_gram27_checked : box27686_15_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram27_run box27686_15_gram27_left_eq box27686_15_gram27_right_eq box27686_15_gram28_checked box27686_15_gram29_checked

def box27686_15_gram25 : Tree 12 := .split 8 0x43919541917454712170974075a17041 1 10 (67952274218334) box27686_15_gram26 box27686_15_gram27
private theorem box27686_15_gram25_checked : box27686_15_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram25_run box27686_15_gram25_left_eq box27686_15_gram25_right_eq box27686_15_gram26_checked box27686_15_gram27_checked

private theorem box27686_15_gram32_run : box27686_15_gram24_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram24_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram24_right

private def box27686_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram24_right 0 0 1 10 (67952274218334) false).map Grid.toRows)
private def box27686_15_gram32_left : Option (Grid 12) := box27686_15_gram32_leftRows.map Grid.ofRows
private theorem box27686_15_gram32_left_eq : splitChild? row27686Orientation.signs box27686_15_gram24_right 0 0 1 10 (67952274218334) false = box27686_15_gram32_left := by decide +kernel

private def box27686_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram24_right 0 0 1 10 (67952274218334) true).map Grid.toRows)
private def box27686_15_gram32_right : Option (Grid 12) := box27686_15_gram32_rightRows.map Grid.ofRows
private theorem box27686_15_gram32_right_eq : splitChild? row27686Orientation.signs box27686_15_gram24_right 0 0 1 10 (67952274218334) true = box27686_15_gram32_right := by decide +kernel

private theorem box27686_15_gram33_run : box27686_15_gram32_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram32_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram32_left

private def box27686_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram32_left 0 0 3 7 (-56193265633395) false).map Grid.toRows)
private def box27686_15_gram33_left : Option (Grid 12) := box27686_15_gram33_leftRows.map Grid.ofRows
private theorem box27686_15_gram33_left_eq : splitChild? row27686Orientation.signs box27686_15_gram32_left 0 0 3 7 (-56193265633395) false = box27686_15_gram33_left := by decide +kernel

private def box27686_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram32_left 0 0 3 7 (-56193265633395) true).map Grid.toRows)
private def box27686_15_gram33_right : Option (Grid 12) := box27686_15_gram33_rightRows.map Grid.ofRows
private theorem box27686_15_gram33_right_eq : splitChild? row27686Orientation.signs box27686_15_gram32_left 0 0 3 7 (-56193265633395) true = box27686_15_gram33_right := by decide +kernel

private def box27686_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram33_left.bind (run row27686Orientation.signs 13 0x7341714343919173974097419173974191739741917497317031))).map Grid.toRows)
private def box27686_15_gram34_run0 : Option (Grid 12) := box27686_15_gram34_run0Rows.map Grid.ofRows
private theorem box27686_15_gram34_run0_eq : (box27686_15_gram33_left.bind (run row27686Orientation.signs 13 0x7341714343919173974097419173974191739741917497317031)) = box27686_15_gram34_run0 := by decide +kernel

private theorem box27686_15_gram34_run : box27686_15_gram33_left.bind (run row27686Orientation.signs 13 0x7341714343919173974097419173974191739741917497317031) = box27686_15_gram34_run0 :=
  box27686_15_gram34_run0_eq

def box27686_15_gram34 : Tree 12 := .close 13 0x7341714343919173974097419173974191739741917497317031
private theorem box27686_15_gram34_checked : box27686_15_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram34_run (by decide +kernel)

private theorem box27686_15_gram35_run : box27686_15_gram33_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram33_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram33_right

private def box27686_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram33_right 0 0 1 7 (-137347822306155) false).map Grid.toRows)
private def box27686_15_gram35_left : Option (Grid 12) := box27686_15_gram35_leftRows.map Grid.ofRows
private theorem box27686_15_gram35_left_eq : splitChild? row27686Orientation.signs box27686_15_gram33_right 0 0 1 7 (-137347822306155) false = box27686_15_gram35_left := by decide +kernel

private def box27686_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram33_right 0 0 1 7 (-137347822306155) true).map Grid.toRows)
private def box27686_15_gram35_right : Option (Grid 12) := box27686_15_gram35_rightRows.map Grid.ofRows
private theorem box27686_15_gram35_right_eq : splitChild? row27686Orientation.signs box27686_15_gram33_right 0 0 1 7 (-137347822306155) true = box27686_15_gram35_right := by decide +kernel

private def box27686_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram35_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_15_gram36_run0 : Option (Grid 12) := box27686_15_gram36_run0Rows.map Grid.ofRows
private theorem box27686_15_gram36_run0_eq : (box27686_15_gram35_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_15_gram36_run0 := by decide +kernel

private theorem box27686_15_gram36_run : box27686_15_gram35_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_15_gram36_run0 :=
  box27686_15_gram36_run0_eq

def box27686_15_gram36 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_15_gram36_checked : box27686_15_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram36_run (by decide +kernel)

private def box27686_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram35_right.bind (run row27686Orientation.signs 6 0x41737341437143a7a471a371))).map Grid.toRows)
private def box27686_15_gram37_run0 : Option (Grid 12) := box27686_15_gram37_run0Rows.map Grid.ofRows
private theorem box27686_15_gram37_run0_eq : (box27686_15_gram35_right.bind (run row27686Orientation.signs 6 0x41737341437143a7a471a371)) = box27686_15_gram37_run0 := by decide +kernel

private theorem box27686_15_gram37_run : box27686_15_gram35_right.bind (run row27686Orientation.signs 6 0x41737341437143a7a471a371) = box27686_15_gram37_run0 :=
  box27686_15_gram37_run0_eq

def box27686_15_gram37 : Tree 12 := .close 6 0x41737341437143a7a471a371
private theorem box27686_15_gram37_checked : box27686_15_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram37_run (by decide +kernel)

def box27686_15_gram35 : Tree 12 := .split 0 0x0 1 7 (-137347822306155) box27686_15_gram36 box27686_15_gram37
private theorem box27686_15_gram35_checked : box27686_15_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram35_run box27686_15_gram35_left_eq box27686_15_gram35_right_eq box27686_15_gram36_checked box27686_15_gram37_checked

def box27686_15_gram33 : Tree 12 := .split 0 0x0 3 7 (-56193265633395) box27686_15_gram34 box27686_15_gram35
private theorem box27686_15_gram33_checked : box27686_15_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram33_run box27686_15_gram33_left_eq box27686_15_gram33_right_eq box27686_15_gram34_checked box27686_15_gram35_checked

private theorem box27686_15_gram38_run : box27686_15_gram32_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram32_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram32_right

private def box27686_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram32_right 0 0 3 7 (-56193265633395) false).map Grid.toRows)
private def box27686_15_gram38_left : Option (Grid 12) := box27686_15_gram38_leftRows.map Grid.ofRows
private theorem box27686_15_gram38_left_eq : splitChild? row27686Orientation.signs box27686_15_gram32_right 0 0 3 7 (-56193265633395) false = box27686_15_gram38_left := by decide +kernel

private def box27686_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram32_right 0 0 3 7 (-56193265633395) true).map Grid.toRows)
private def box27686_15_gram38_right : Option (Grid 12) := box27686_15_gram38_rightRows.map Grid.ofRows
private theorem box27686_15_gram38_right_eq : splitChild? row27686Orientation.signs box27686_15_gram32_right 0 0 3 7 (-56193265633395) true = box27686_15_gram38_right := by decide +kernel

private def box27686_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram38_left.bind (run row27686Orientation.signs 13 0x7341714343919173974097419173974191739741917497317031))).map Grid.toRows)
private def box27686_15_gram39_run0 : Option (Grid 12) := box27686_15_gram39_run0Rows.map Grid.ofRows
private theorem box27686_15_gram39_run0_eq : (box27686_15_gram38_left.bind (run row27686Orientation.signs 13 0x7341714343919173974097419173974191739741917497317031)) = box27686_15_gram39_run0 := by decide +kernel

private theorem box27686_15_gram39_run : box27686_15_gram38_left.bind (run row27686Orientation.signs 13 0x7341714343919173974097419173974191739741917497317031) = box27686_15_gram39_run0 :=
  box27686_15_gram39_run0_eq

def box27686_15_gram39 : Tree 12 := .close 13 0x7341714343919173974097419173974191739741917497317031
private theorem box27686_15_gram39_checked : box27686_15_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram39_run (by decide +kernel)

private theorem box27686_15_gram40_run : box27686_15_gram38_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram38_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram38_right

private def box27686_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram38_right 0 0 1 7 (-137347822306155) false).map Grid.toRows)
private def box27686_15_gram40_left : Option (Grid 12) := box27686_15_gram40_leftRows.map Grid.ofRows
private theorem box27686_15_gram40_left_eq : splitChild? row27686Orientation.signs box27686_15_gram38_right 0 0 1 7 (-137347822306155) false = box27686_15_gram40_left := by decide +kernel

private def box27686_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram38_right 0 0 1 7 (-137347822306155) true).map Grid.toRows)
private def box27686_15_gram40_right : Option (Grid 12) := box27686_15_gram40_rightRows.map Grid.ofRows
private theorem box27686_15_gram40_right_eq : splitChild? row27686Orientation.signs box27686_15_gram38_right 0 0 1 7 (-137347822306155) true = box27686_15_gram40_right := by decide +kernel

private def box27686_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram40_left.bind (run row27686Orientation.signs 12 0x73a88793a3419831917343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_15_gram41_run0 : Option (Grid 12) := box27686_15_gram41_run0Rows.map Grid.ofRows
private theorem box27686_15_gram41_run0_eq : (box27686_15_gram40_left.bind (run row27686Orientation.signs 12 0x73a88793a3419831917343714351974054a1a47197417031)) = box27686_15_gram41_run0 := by decide +kernel

private theorem box27686_15_gram41_run : box27686_15_gram40_left.bind (run row27686Orientation.signs 12 0x73a88793a3419831917343714351974054a1a47197417031) = box27686_15_gram41_run0 :=
  box27686_15_gram41_run0_eq

def box27686_15_gram41 : Tree 12 := .close 12 0x73a88793a3419831917343714351974054a1a47197417031
private theorem box27686_15_gram41_checked : box27686_15_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram41_run (by decide +kernel)

private def box27686_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram40_right.bind (run row27686Orientation.signs 7 0x417343717341437575a154a1a471))).map Grid.toRows)
private def box27686_15_gram42_run0 : Option (Grid 12) := box27686_15_gram42_run0Rows.map Grid.ofRows
private theorem box27686_15_gram42_run0_eq : (box27686_15_gram40_right.bind (run row27686Orientation.signs 7 0x417343717341437575a154a1a471)) = box27686_15_gram42_run0 := by decide +kernel

private theorem box27686_15_gram42_run : box27686_15_gram40_right.bind (run row27686Orientation.signs 7 0x417343717341437575a154a1a471) = box27686_15_gram42_run0 :=
  box27686_15_gram42_run0_eq

def box27686_15_gram42 : Tree 12 := .close 7 0x417343717341437575a154a1a471
private theorem box27686_15_gram42_checked : box27686_15_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram42_run (by decide +kernel)

def box27686_15_gram40 : Tree 12 := .split 0 0x0 1 7 (-137347822306155) box27686_15_gram41 box27686_15_gram42
private theorem box27686_15_gram40_checked : box27686_15_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram40_run box27686_15_gram40_left_eq box27686_15_gram40_right_eq box27686_15_gram41_checked box27686_15_gram42_checked

def box27686_15_gram38 : Tree 12 := .split 0 0x0 3 7 (-56193265633395) box27686_15_gram39 box27686_15_gram40
private theorem box27686_15_gram38_checked : box27686_15_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram38_run box27686_15_gram38_left_eq box27686_15_gram38_right_eq box27686_15_gram39_checked box27686_15_gram40_checked

def box27686_15_gram32 : Tree 12 := .split 0 0x0 1 10 (67952274218334) box27686_15_gram33 box27686_15_gram38
private theorem box27686_15_gram32_checked : box27686_15_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram32_run box27686_15_gram32_left_eq box27686_15_gram32_right_eq box27686_15_gram33_checked box27686_15_gram38_checked

def box27686_15_gram24 : Tree 12 := .split 0 0x0 1 7 (-160479671668762) box27686_15_gram25 box27686_15_gram32
theorem box27686_15_gram24_checked : box27686_15_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram24_run box27686_15_gram24_left_eq box27686_15_gram24_right_eq box27686_15_gram25_checked box27686_15_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
