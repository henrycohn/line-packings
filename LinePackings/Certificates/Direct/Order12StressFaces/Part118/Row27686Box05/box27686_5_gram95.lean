module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram94_left.bind (run row27686Orientation.signs 4 0x9541547197417531))).map Grid.toRows)
private def box27686_5_gram95_run0 : Option (Grid 12) := box27686_5_gram95_run0Rows.map Grid.ofRows
private theorem box27686_5_gram95_run0_eq : (box27686_5_gram94_left.bind (run row27686Orientation.signs 4 0x9541547197417531)) = box27686_5_gram95_run0 := by decide +kernel

private theorem box27686_5_gram95_run : box27686_5_gram94_left.bind (run row27686Orientation.signs 4 0x9541547197417531) = box27686_5_gram95_run0 :=
  box27686_5_gram95_run0_eq

private def box27686_5_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram95_run0 0 0 1 10 (157744806918971) false).map Grid.toRows)
private def box27686_5_gram95_left : Option (Grid 12) := box27686_5_gram95_leftRows.map Grid.ofRows
private theorem box27686_5_gram95_left_eq : splitChild? row27686Orientation.signs box27686_5_gram95_run0 0 0 1 10 (157744806918971) false = box27686_5_gram95_left := by decide +kernel

private def box27686_5_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram95_run0 0 0 1 10 (157744806918971) true).map Grid.toRows)
private def box27686_5_gram95_right : Option (Grid 12) := box27686_5_gram95_rightRows.map Grid.ofRows
private theorem box27686_5_gram95_right_eq : splitChild? row27686Orientation.signs box27686_5_gram95_run0 0 0 1 10 (157744806918971) true = box27686_5_gram95_right := by decide +kernel

private def box27686_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram95_left.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_5_gram96_run0 : Option (Grid 12) := box27686_5_gram96_run0Rows.map Grid.ofRows
private theorem box27686_5_gram96_run0_eq : (box27686_5_gram95_left.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_5_gram96_run0 := by decide +kernel

private theorem box27686_5_gram96_run : box27686_5_gram95_left.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_5_gram96_run0 :=
  box27686_5_gram96_run0_eq

private def box27686_5_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram96_run0 0 0 3 7 (-12724333488769) false).map Grid.toRows)
private def box27686_5_gram96_left : Option (Grid 12) := box27686_5_gram96_leftRows.map Grid.ofRows
private theorem box27686_5_gram96_left_eq : splitChild? row27686Orientation.signs box27686_5_gram96_run0 0 0 3 7 (-12724333488769) false = box27686_5_gram96_left := by decide +kernel

private def box27686_5_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram96_run0 0 0 3 7 (-12724333488769) true).map Grid.toRows)
private def box27686_5_gram96_right : Option (Grid 12) := box27686_5_gram96_rightRows.map Grid.ofRows
private theorem box27686_5_gram96_right_eq : splitChild? row27686Orientation.signs box27686_5_gram96_run0 0 0 3 7 (-12724333488769) true = box27686_5_gram96_right := by decide +kernel

private def box27686_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram96_left.bind (run row27686Orientation.signs 19 0x97409073a47150417031437097407130907354a1a47170319740713090737031974071307031))).map Grid.toRows)
private def box27686_5_gram97_run0 : Option (Grid 12) := box27686_5_gram97_run0Rows.map Grid.ofRows
private theorem box27686_5_gram97_run0_eq : (box27686_5_gram96_left.bind (run row27686Orientation.signs 19 0x97409073a47150417031437097407130907354a1a47170319740713090737031974071307031)) = box27686_5_gram97_run0 := by decide +kernel

private theorem box27686_5_gram97_run : box27686_5_gram96_left.bind (run row27686Orientation.signs 19 0x97409073a47150417031437097407130907354a1a47170319740713090737031974071307031) = box27686_5_gram97_run0 :=
  box27686_5_gram97_run0_eq

private def box27686_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram97_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram97_left : Option (Grid 12) := box27686_5_gram97_leftRows.map Grid.ofRows
private theorem box27686_5_gram97_left_eq : splitChild? row27686Orientation.signs box27686_5_gram97_run0 0 0 1 10 (134169114948800) false = box27686_5_gram97_left := by decide +kernel

private def box27686_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram97_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram97_right : Option (Grid 12) := box27686_5_gram97_rightRows.map Grid.ofRows
private theorem box27686_5_gram97_right_eq : splitChild? row27686Orientation.signs box27686_5_gram97_run0 0 0 1 10 (134169114948800) true = box27686_5_gram97_right := by decide +kernel

private def box27686_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram97_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_5_gram98_run0 : Option (Grid 12) := box27686_5_gram98_run0Rows.map Grid.ofRows
private theorem box27686_5_gram98_run0_eq : (box27686_5_gram97_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_5_gram98_run0 := by decide +kernel

private theorem box27686_5_gram98_run : box27686_5_gram97_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_5_gram98_run0 :=
  box27686_5_gram98_run0_eq

private def box27686_5_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram98_run0 0 0 1 7 (-178312543368857) false).map Grid.toRows)
private def box27686_5_gram98_left : Option (Grid 12) := box27686_5_gram98_leftRows.map Grid.ofRows
private theorem box27686_5_gram98_left_eq : splitChild? row27686Orientation.signs box27686_5_gram98_run0 0 0 1 7 (-178312543368857) false = box27686_5_gram98_left := by decide +kernel

private def box27686_5_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram98_run0 0 0 1 7 (-178312543368857) true).map Grid.toRows)
private def box27686_5_gram98_right : Option (Grid 12) := box27686_5_gram98_rightRows.map Grid.ofRows
private theorem box27686_5_gram98_right_eq : splitChild? row27686Orientation.signs box27686_5_gram98_run0 0 0 1 7 (-178312543368857) true = box27686_5_gram98_right := by decide +kernel

private def box27686_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram98_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_5_gram99_run0 : Option (Grid 12) := box27686_5_gram99_run0Rows.map Grid.ofRows
private theorem box27686_5_gram99_run0_eq : (box27686_5_gram98_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_5_gram99_run0 := by decide +kernel

private theorem box27686_5_gram99_run : box27686_5_gram98_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_5_gram99_run0 :=
  box27686_5_gram99_run0_eq

def box27686_5_gram99 : Tree 12 := .close 1 0x3071
private theorem box27686_5_gram99_checked : box27686_5_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram98_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram99_run (by decide +kernel)

private def box27686_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram98_right.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94087a380a3a983a341a04198319173a4714371))).map Grid.toRows)
private def box27686_5_gram100_run0 : Option (Grid 12) := box27686_5_gram100_run0Rows.map Grid.ofRows
private theorem box27686_5_gram100_run0_eq : (box27686_5_gram98_right.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94087a380a3a983a341a04198319173a4714371)) = box27686_5_gram100_run0 := by decide +kernel

private theorem box27686_5_gram100_run : box27686_5_gram98_right.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94087a380a3a983a341a04198319173a4714371) = box27686_5_gram100_run0 :=
  box27686_5_gram100_run0_eq

def box27686_5_gram100 : Tree 12 := .close 14 0xa983a341a4909870a94087a380a3a983a341a04198319173a4714371
private theorem box27686_5_gram100_checked : box27686_5_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram100_run (by decide +kernel)

def box27686_5_gram98 : Tree 12 := .split 1 0xa051 1 7 (-178312543368857) box27686_5_gram99 box27686_5_gram100
private theorem box27686_5_gram98_checked : box27686_5_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram97_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram98_run box27686_5_gram98_left_eq box27686_5_gram98_right_eq box27686_5_gram99_checked box27686_5_gram100_checked

private def box27686_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram97_right.bind (run row27686Orientation.signs 32 0x73a88793a370974073a8879370319740713073a88793907370319740713073a88793907370319740713073a8879390737031987073a880a78793987080a787a380a38793a051a341a04150419870a47087a380a354a1a451a351a051a041))).map Grid.toRows)
private def box27686_5_gram101_run0 : Option (Grid 12) := box27686_5_gram101_run0Rows.map Grid.ofRows
private theorem box27686_5_gram101_run0_eq : (box27686_5_gram97_right.bind (run row27686Orientation.signs 32 0x73a88793a370974073a8879370319740713073a88793907370319740713073a88793907370319740713073a8879390737031987073a880a78793987080a787a380a38793a051a341a04150419870a47087a380a354a1a451a351a051a041)) = box27686_5_gram101_run0 := by decide +kernel

private def box27686_5_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram101_run0.bind (run row27686Orientation.signs 15 0x73a88793a370974073a8879370319740713073a887939073703197407130))).map Grid.toRows)
private def box27686_5_gram101_run32 : Option (Grid 12) := box27686_5_gram101_run32Rows.map Grid.ofRows
private theorem box27686_5_gram101_run32_eq : (box27686_5_gram101_run0.bind (run row27686Orientation.signs 15 0x73a88793a370974073a8879370319740713073a887939073703197407130)) = box27686_5_gram101_run32 := by decide +kernel

private theorem box27686_5_gram101_run : box27686_5_gram97_right.bind (run row27686Orientation.signs 47 0x73a88793a370974073a8879370319740713073a88793907370319740713073a88793907370319740713073a8879390737031987073a880a78793987080a787a380a38793a051a341a04150419870a47087a380a354a1a451a351a051a041) = box27686_5_gram101_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x73a88793a370974073a8879370319740713073a88793907370319740713073a88793907370319740713073a8879390737031987073a880a78793987080a787a380a38793a051a341a04150419870a47087a380a354a1a451a351a051a041 box27686_5_gram101_run0_eq (box27686_5_gram101_run32_eq)

def box27686_5_gram101 : Tree 12 := .close 47 0x73a88793a370974073a8879370319740713073a88793907370319740713073a88793907370319740713073a8879390737031987073a880a78793987080a787a380a38793a051a341a04150419870a47087a380a354a1a451a351a051a041
private theorem box27686_5_gram101_checked : box27686_5_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram97_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram101_run (by decide +kernel)

def box27686_5_gram97 : Tree 12 := .split 19 0x97409073a47150417031437097407130907354a1a47170319740713090737031974071307031 1 10 (134169114948800) box27686_5_gram98 box27686_5_gram101
private theorem box27686_5_gram97_checked : box27686_5_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram96_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram97_run box27686_5_gram97_left_eq box27686_5_gram97_right_eq box27686_5_gram98_checked box27686_5_gram101_checked

private def box27686_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram96_right.bind (run row27686Orientation.signs 9 0x9073507375a1a47170319740713075317031))).map Grid.toRows)
private def box27686_5_gram102_run0 : Option (Grid 12) := box27686_5_gram102_run0Rows.map Grid.ofRows
private theorem box27686_5_gram102_run0_eq : (box27686_5_gram96_right.bind (run row27686Orientation.signs 9 0x9073507375a1a47170319740713075317031)) = box27686_5_gram102_run0 := by decide +kernel

private theorem box27686_5_gram102_run : box27686_5_gram96_right.bind (run row27686Orientation.signs 9 0x9073507375a1a47170319740713075317031) = box27686_5_gram102_run0 :=
  box27686_5_gram102_run0_eq

private def box27686_5_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram102_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram102_left : Option (Grid 12) := box27686_5_gram102_leftRows.map Grid.ofRows
private theorem box27686_5_gram102_left_eq : splitChild? row27686Orientation.signs box27686_5_gram102_run0 0 0 1 10 (134169114948800) false = box27686_5_gram102_left := by decide +kernel

private def box27686_5_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram102_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram102_right : Option (Grid 12) := box27686_5_gram102_rightRows.map Grid.ofRows
private theorem box27686_5_gram102_right_eq : splitChild? row27686Orientation.signs box27686_5_gram102_run0 0 0 1 10 (134169114948800) true = box27686_5_gram102_right := by decide +kernel

private def box27686_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram102_left.bind (run row27686Orientation.signs 18 0xa983a341a490987080a987a380a3a9839853a041a970a3709573a07375a1a471a051a341))).map Grid.toRows)
private def box27686_5_gram103_run0 : Option (Grid 12) := box27686_5_gram103_run0Rows.map Grid.ofRows
private theorem box27686_5_gram103_run0_eq : (box27686_5_gram102_left.bind (run row27686Orientation.signs 18 0xa983a341a490987080a987a380a3a9839853a041a970a3709573a07375a1a471a051a341)) = box27686_5_gram103_run0 := by decide +kernel

private theorem box27686_5_gram103_run : box27686_5_gram102_left.bind (run row27686Orientation.signs 18 0xa983a341a490987080a987a380a3a9839853a041a970a3709573a07375a1a471a051a341) = box27686_5_gram103_run0 :=
  box27686_5_gram103_run0_eq

def box27686_5_gram103 : Tree 12 := .close 18 0xa983a341a490987080a987a380a3a9839853a041a970a3709573a07375a1a471a051a341
private theorem box27686_5_gram103_checked : box27686_5_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram102_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram103_run (by decide +kernel)

private def box27686_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram102_right.bind (run row27686Orientation.signs 12 0xa983a341a9709870a37587a380a375a1a451a351a051a041))).map Grid.toRows)
private def box27686_5_gram104_run0 : Option (Grid 12) := box27686_5_gram104_run0Rows.map Grid.ofRows
private theorem box27686_5_gram104_run0_eq : (box27686_5_gram102_right.bind (run row27686Orientation.signs 12 0xa983a341a9709870a37587a380a375a1a451a351a051a041)) = box27686_5_gram104_run0 := by decide +kernel

private theorem box27686_5_gram104_run : box27686_5_gram102_right.bind (run row27686Orientation.signs 12 0xa983a341a9709870a37587a380a375a1a451a351a051a041) = box27686_5_gram104_run0 :=
  box27686_5_gram104_run0_eq

def box27686_5_gram104 : Tree 12 := .close 12 0xa983a341a9709870a37587a380a375a1a451a351a051a041
private theorem box27686_5_gram104_checked : box27686_5_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram102_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram104_run (by decide +kernel)

def box27686_5_gram102 : Tree 12 := .split 9 0x9073507375a1a47170319740713075317031 1 10 (134169114948800) box27686_5_gram103 box27686_5_gram104
private theorem box27686_5_gram102_checked : box27686_5_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram96_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram102_run box27686_5_gram102_left_eq box27686_5_gram102_right_eq box27686_5_gram103_checked box27686_5_gram104_checked

def box27686_5_gram96 : Tree 12 := .split 2 0xa974a471 3 7 (-12724333488769) box27686_5_gram97 box27686_5_gram102
private theorem box27686_5_gram96_checked : box27686_5_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram95_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram96_run box27686_5_gram96_left_eq box27686_5_gram96_right_eq box27686_5_gram97_checked box27686_5_gram102_checked

private def box27686_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram95_right.bind (run row27686Orientation.signs 10 0x9870974080a35073a041704187a375a1a471a351))).map Grid.toRows)
private def box27686_5_gram105_run0 : Option (Grid 12) := box27686_5_gram105_run0Rows.map Grid.ofRows
private theorem box27686_5_gram105_run0_eq : (box27686_5_gram95_right.bind (run row27686Orientation.signs 10 0x9870974080a35073a041704187a375a1a471a351)) = box27686_5_gram105_run0 := by decide +kernel

private theorem box27686_5_gram105_run : box27686_5_gram95_right.bind (run row27686Orientation.signs 10 0x9870974080a35073a041704187a375a1a471a351) = box27686_5_gram105_run0 :=
  box27686_5_gram105_run0_eq

private def box27686_5_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram105_run0 0 0 1 10 (181320498889141) false).map Grid.toRows)
private def box27686_5_gram105_left : Option (Grid 12) := box27686_5_gram105_leftRows.map Grid.ofRows
private theorem box27686_5_gram105_left_eq : splitChild? row27686Orientation.signs box27686_5_gram105_run0 0 0 1 10 (181320498889141) false = box27686_5_gram105_left := by decide +kernel

private def box27686_5_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram105_run0 0 0 1 10 (181320498889141) true).map Grid.toRows)
private def box27686_5_gram105_right : Option (Grid 12) := box27686_5_gram105_rightRows.map Grid.ofRows
private theorem box27686_5_gram105_right_eq : splitChild? row27686Orientation.signs box27686_5_gram105_run0 0 0 1 10 (181320498889141) true = box27686_5_gram105_right := by decide +kernel

private def box27686_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram105_left.bind (run row27686Orientation.signs 23 0x4031879384939840974084a7437587a375a380a3879384937351a341a04170414031437575a354a1a471a451a051))).map Grid.toRows)
private def box27686_5_gram106_run0 : Option (Grid 12) := box27686_5_gram106_run0Rows.map Grid.ofRows
private theorem box27686_5_gram106_run0_eq : (box27686_5_gram105_left.bind (run row27686Orientation.signs 23 0x4031879384939840974084a7437587a375a380a3879384937351a341a04170414031437575a354a1a471a451a051)) = box27686_5_gram106_run0 := by decide +kernel

private theorem box27686_5_gram106_run : box27686_5_gram105_left.bind (run row27686Orientation.signs 23 0x4031879384939840974084a7437587a375a380a3879384937351a341a04170414031437575a354a1a471a451a051) = box27686_5_gram106_run0 :=
  box27686_5_gram106_run0_eq

private def box27686_5_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram106_run0 0 0 1 7 (-179281176611547) false).map Grid.toRows)
private def box27686_5_gram106_left : Option (Grid 12) := box27686_5_gram106_leftRows.map Grid.ofRows
private theorem box27686_5_gram106_left_eq : splitChild? row27686Orientation.signs box27686_5_gram106_run0 0 0 1 7 (-179281176611547) false = box27686_5_gram106_left := by decide +kernel

private def box27686_5_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram106_run0 0 0 1 7 (-179281176611547) true).map Grid.toRows)
private def box27686_5_gram106_right : Option (Grid 12) := box27686_5_gram106_rightRows.map Grid.ofRows
private theorem box27686_5_gram106_right_eq : splitChild? row27686Orientation.signs box27686_5_gram106_run0 0 0 1 7 (-179281176611547) true = box27686_5_gram106_right := by decide +kernel

private def box27686_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram106_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_5_gram107_run0 : Option (Grid 12) := box27686_5_gram107_run0Rows.map Grid.ofRows
private theorem box27686_5_gram107_run0_eq : (box27686_5_gram106_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_5_gram107_run0 := by decide +kernel

private theorem box27686_5_gram107_run : box27686_5_gram106_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_5_gram107_run0 :=
  box27686_5_gram107_run0_eq

def box27686_5_gram107 : Tree 12 := .close 1 0x3071
private theorem box27686_5_gram107_checked : box27686_5_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram106_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram107_run (by decide +kernel)

private def box27686_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram106_right.bind (run row27686Orientation.signs 32 0xb39885a780a750a487a375a380a387938493a9839873a351703140319740437587a353717351a0414031437575a3a3515471537175a3a35170315371735175a3a351537175a3a351537175a3a351984084a780a79073a471537175417031))).map Grid.toRows)
private def box27686_5_gram108_run0 : Option (Grid 12) := box27686_5_gram108_run0Rows.map Grid.ofRows
private theorem box27686_5_gram108_run0_eq : (box27686_5_gram106_right.bind (run row27686Orientation.signs 32 0xb39885a780a750a487a375a380a387938493a9839873a351703140319740437587a353717351a0414031437575a3a3515471537175a3a35170315371735175a3a351537175a3a351537175a3a351984084a780a79073a471537175417031)) = box27686_5_gram108_run0 := by decide +kernel

private def box27686_5_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram108_run0.bind (run row27686Orientation.signs 15 0xb39885a780a750a487a375a380a387938493a9839873a351703140319740))).map Grid.toRows)
private def box27686_5_gram108_run32 : Option (Grid 12) := box27686_5_gram108_run32Rows.map Grid.ofRows
private theorem box27686_5_gram108_run32_eq : (box27686_5_gram108_run0.bind (run row27686Orientation.signs 15 0xb39885a780a750a487a375a380a387938493a9839873a351703140319740)) = box27686_5_gram108_run32 := by decide +kernel

private theorem box27686_5_gram108_run : box27686_5_gram106_right.bind (run row27686Orientation.signs 47 0xb39885a780a750a487a375a380a387938493a9839873a351703140319740437587a353717351a0414031437575a3a3515471537175a3a35170315371735175a3a351537175a3a351537175a3a351984084a780a79073a471537175417031) = box27686_5_gram108_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb39885a780a750a487a375a380a387938493a9839873a351703140319740437587a353717351a0414031437575a3a3515471537175a3a35170315371735175a3a351537175a3a351537175a3a351984084a780a79073a471537175417031 box27686_5_gram108_run0_eq (box27686_5_gram108_run32_eq)

private def box27686_5_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram108_run32 0 0 3 7 (-19770840959050) false).map Grid.toRows)
private def box27686_5_gram108_left : Option (Grid 12) := box27686_5_gram108_leftRows.map Grid.ofRows
private theorem box27686_5_gram108_left_eq : splitChild? row27686Orientation.signs box27686_5_gram108_run32 0 0 3 7 (-19770840959050) false = box27686_5_gram108_left := by decide +kernel

private def box27686_5_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram108_run32 0 0 3 7 (-19770840959050) true).map Grid.toRows)
private def box27686_5_gram108_right : Option (Grid 12) := box27686_5_gram108_rightRows.map Grid.ofRows
private theorem box27686_5_gram108_right_eq : splitChild? row27686Orientation.signs box27686_5_gram108_run32 0 0 3 7 (-19770840959050) true = box27686_5_gram108_right := by decide +kernel

private def box27686_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram108_left.bind (run row27686Orientation.signs 28 0xb795b78587a375a38793b783b57395738573537175319740b3a995b8b7a873a8b39885a7a38787a38793b783a97398737031a94097408540))).map Grid.toRows)
private def box27686_5_gram109_run0 : Option (Grid 12) := box27686_5_gram109_run0Rows.map Grid.ofRows
private theorem box27686_5_gram109_run0_eq : (box27686_5_gram108_left.bind (run row27686Orientation.signs 28 0xb795b78587a375a38793b783b57395738573537175319740b3a995b8b7a873a8b39885a7a38787a38793b783a97398737031a94097408540)) = box27686_5_gram109_run0 := by decide +kernel

private theorem box27686_5_gram109_run : box27686_5_gram108_left.bind (run row27686Orientation.signs 28 0xb795b78587a375a38793b783b57395738573537175319740b3a995b8b7a873a8b39885a7a38787a38793b783a97398737031a94097408540) = box27686_5_gram109_run0 :=
  box27686_5_gram109_run0_eq

def box27686_5_gram109 : Tree 12 := .close 28 0xb795b78587a375a38793b783b57395738573537175319740b3a995b8b7a873a8b39885a7a38787a38793b783a97398737031a94097408540
private theorem box27686_5_gram109_checked : box27686_5_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram108_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram109_run (by decide +kernel)

private def box27686_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram108_right.bind (run row27686Orientation.signs 6 0x87a575a38793857375319740))).map Grid.toRows)
private def box27686_5_gram110_run0 : Option (Grid 12) := box27686_5_gram110_run0Rows.map Grid.ofRows
private theorem box27686_5_gram110_run0_eq : (box27686_5_gram108_right.bind (run row27686Orientation.signs 6 0x87a575a38793857375319740)) = box27686_5_gram110_run0 := by decide +kernel

private theorem box27686_5_gram110_run : box27686_5_gram108_right.bind (run row27686Orientation.signs 6 0x87a575a38793857375319740) = box27686_5_gram110_run0 :=
  box27686_5_gram110_run0_eq

def box27686_5_gram110 : Tree 12 := .close 6 0x87a575a38793857375319740
private theorem box27686_5_gram110_checked : box27686_5_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram108_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram110_run (by decide +kernel)

def box27686_5_gram108 : Tree 12 := .split 47 0xb39885a780a750a487a375a380a387938493a9839873a351703140319740437587a353717351a0414031437575a3a3515471537175a3a35170315371735175a3a351537175a3a351537175a3a351984084a780a79073a471537175417031 3 7 (-19770840959050) box27686_5_gram109 box27686_5_gram110
private theorem box27686_5_gram108_checked : box27686_5_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram106_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram108_run box27686_5_gram108_left_eq box27686_5_gram108_right_eq box27686_5_gram109_checked box27686_5_gram110_checked

def box27686_5_gram106 : Tree 12 := .split 23 0x4031879384939840974084a7437587a375a380a3879384937351a341a04170414031437575a354a1a471a451a051 1 7 (-179281176611547) box27686_5_gram107 box27686_5_gram108
private theorem box27686_5_gram106_checked : box27686_5_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram105_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram106_run box27686_5_gram106_left_eq box27686_5_gram106_right_eq box27686_5_gram107_checked box27686_5_gram108_checked

private def box27686_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram105_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_5_gram111_run0 : Option (Grid 12) := box27686_5_gram111_run0Rows.map Grid.ofRows
private theorem box27686_5_gram111_run0_eq : (box27686_5_gram105_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_5_gram111_run0 := by decide +kernel

private theorem box27686_5_gram111_run : box27686_5_gram105_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_5_gram111_run0 :=
  box27686_5_gram111_run0_eq

def box27686_5_gram111 : Tree 12 := .close 1 0xa031
private theorem box27686_5_gram111_checked : box27686_5_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram105_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram111_run (by decide +kernel)

def box27686_5_gram105 : Tree 12 := .split 10 0x9870974080a35073a041704187a375a1a471a351 1 10 (181320498889141) box27686_5_gram106 box27686_5_gram111
private theorem box27686_5_gram105_checked : box27686_5_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram95_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram105_run box27686_5_gram105_left_eq box27686_5_gram105_right_eq box27686_5_gram106_checked box27686_5_gram111_checked

def box27686_5_gram95 : Tree 12 := .split 4 0x9541547197417531 1 10 (157744806918971) box27686_5_gram96 box27686_5_gram105
theorem box27686_5_gram95_checked : box27686_5_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram94_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram95_run box27686_5_gram95_left_eq box27686_5_gram95_right_eq box27686_5_gram96_checked box27686_5_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
