module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram96_left.bind (run row27686Orientation.signs 2 0x97417041))).map Grid.toRows)
private def box27686_6_gram97_run0 : Option (Grid 12) := box27686_6_gram97_run0Rows.map Grid.ofRows
private theorem box27686_6_gram97_run0_eq : (box27686_6_gram96_left.bind (run row27686Orientation.signs 2 0x97417041)) = box27686_6_gram97_run0 := by decide +kernel

private theorem box27686_6_gram97_run : box27686_6_gram96_left.bind (run row27686Orientation.signs 2 0x97417041) = box27686_6_gram97_run0 :=
  box27686_6_gram97_run0_eq

private def box27686_6_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram97_run0 0 0 1 10 (158017747898744) false).map Grid.toRows)
private def box27686_6_gram97_left : Option (Grid 12) := box27686_6_gram97_leftRows.map Grid.ofRows
private theorem box27686_6_gram97_left_eq : splitChild? row27686Orientation.signs box27686_6_gram97_run0 0 0 1 10 (158017747898744) false = box27686_6_gram97_left := by decide +kernel

private def box27686_6_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram97_run0 0 0 1 10 (158017747898744) true).map Grid.toRows)
private def box27686_6_gram97_right : Option (Grid 12) := box27686_6_gram97_rightRows.map Grid.ofRows
private theorem box27686_6_gram97_right_eq : splitChild? row27686Orientation.signs box27686_6_gram97_run0 0 0 1 10 (158017747898744) true = box27686_6_gram97_right := by decide +kernel

private def box27686_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram97_left.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_6_gram98_run0 : Option (Grid 12) := box27686_6_gram98_run0Rows.map Grid.ofRows
private theorem box27686_6_gram98_run0_eq : (box27686_6_gram97_left.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_6_gram98_run0 := by decide +kernel

private theorem box27686_6_gram98_run : box27686_6_gram97_left.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_6_gram98_run0 :=
  box27686_6_gram98_run0_eq

private def box27686_6_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram98_run0 0 0 3 7 (-12295930791605) false).map Grid.toRows)
private def box27686_6_gram98_left : Option (Grid 12) := box27686_6_gram98_leftRows.map Grid.ofRows
private theorem box27686_6_gram98_left_eq : splitChild? row27686Orientation.signs box27686_6_gram98_run0 0 0 3 7 (-12295930791605) false = box27686_6_gram98_left := by decide +kernel

private def box27686_6_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram98_run0 0 0 3 7 (-12295930791605) true).map Grid.toRows)
private def box27686_6_gram98_right : Option (Grid 12) := box27686_6_gram98_rightRows.map Grid.ofRows
private theorem box27686_6_gram98_right_eq : splitChild? row27686Orientation.signs box27686_6_gram98_run0 0 0 3 7 (-12295930791605) true = box27686_6_gram98_right := by decide +kernel

private def box27686_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram98_left.bind (run row27686Orientation.signs 13 0x50419740907354a1a47170314370974071309073703197407130))).map Grid.toRows)
private def box27686_6_gram99_run0 : Option (Grid 12) := box27686_6_gram99_run0Rows.map Grid.ofRows
private theorem box27686_6_gram99_run0_eq : (box27686_6_gram98_left.bind (run row27686Orientation.signs 13 0x50419740907354a1a47170314370974071309073703197407130)) = box27686_6_gram99_run0 := by decide +kernel

private theorem box27686_6_gram99_run : box27686_6_gram98_left.bind (run row27686Orientation.signs 13 0x50419740907354a1a47170314370974071309073703197407130) = box27686_6_gram99_run0 :=
  box27686_6_gram99_run0_eq

private def box27686_6_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram99_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram99_left : Option (Grid 12) := box27686_6_gram99_leftRows.map Grid.ofRows
private theorem box27686_6_gram99_left_eq : splitChild? row27686Orientation.signs box27686_6_gram99_run0 0 0 1 10 (134486167441727) false = box27686_6_gram99_left := by decide +kernel

private def box27686_6_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram99_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram99_right : Option (Grid 12) := box27686_6_gram99_rightRows.map Grid.ofRows
private theorem box27686_6_gram99_right_eq : splitChild? row27686Orientation.signs box27686_6_gram99_run0 0 0 1 10 (134486167441727) true = box27686_6_gram99_right := by decide +kernel

private def box27686_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram99_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_6_gram100_run0 : Option (Grid 12) := box27686_6_gram100_run0Rows.map Grid.ofRows
private theorem box27686_6_gram100_run0_eq : (box27686_6_gram99_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_6_gram100_run0 := by decide +kernel

private theorem box27686_6_gram100_run : box27686_6_gram99_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_6_gram100_run0 :=
  box27686_6_gram100_run0_eq

private def box27686_6_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram100_run0 0 0 1 7 (-177897545804174) false).map Grid.toRows)
private def box27686_6_gram100_left : Option (Grid 12) := box27686_6_gram100_leftRows.map Grid.ofRows
private theorem box27686_6_gram100_left_eq : splitChild? row27686Orientation.signs box27686_6_gram100_run0 0 0 1 7 (-177897545804174) false = box27686_6_gram100_left := by decide +kernel

private def box27686_6_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram100_run0 0 0 1 7 (-177897545804174) true).map Grid.toRows)
private def box27686_6_gram100_right : Option (Grid 12) := box27686_6_gram100_rightRows.map Grid.ofRows
private theorem box27686_6_gram100_right_eq : splitChild? row27686Orientation.signs box27686_6_gram100_run0 0 0 1 7 (-177897545804174) true = box27686_6_gram100_right := by decide +kernel

private def box27686_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram100_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_6_gram101_run0 : Option (Grid 12) := box27686_6_gram101_run0Rows.map Grid.ofRows
private theorem box27686_6_gram101_run0_eq : (box27686_6_gram100_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_6_gram101_run0 := by decide +kernel

private theorem box27686_6_gram101_run : box27686_6_gram100_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_6_gram101_run0 :=
  box27686_6_gram101_run0_eq

def box27686_6_gram101 : Tree 12 := .close 1 0x3071
private theorem box27686_6_gram101_checked : box27686_6_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram100_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram101_run (by decide +kernel)

private def box27686_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram100_right.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94087a380a3a983a341a04198319173a4714371))).map Grid.toRows)
private def box27686_6_gram102_run0 : Option (Grid 12) := box27686_6_gram102_run0Rows.map Grid.ofRows
private theorem box27686_6_gram102_run0_eq : (box27686_6_gram100_right.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94087a380a3a983a341a04198319173a4714371)) = box27686_6_gram102_run0 := by decide +kernel

private theorem box27686_6_gram102_run : box27686_6_gram100_right.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94087a380a3a983a341a04198319173a4714371) = box27686_6_gram102_run0 :=
  box27686_6_gram102_run0_eq

def box27686_6_gram102 : Tree 12 := .close 14 0xa983a341a4909870a94087a380a3a983a341a04198319173a4714371
private theorem box27686_6_gram102_checked : box27686_6_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram100_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram102_run (by decide +kernel)

def box27686_6_gram100 : Tree 12 := .split 1 0xa051 1 7 (-177897545804174) box27686_6_gram101 box27686_6_gram102
private theorem box27686_6_gram100_checked : box27686_6_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram99_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram100_run box27686_6_gram100_left_eq box27686_6_gram100_right_eq box27686_6_gram101_checked box27686_6_gram102_checked

private def box27686_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram99_right.bind (run row27686Orientation.signs 32 0xa097a983a08390737031a3709740713073a880a7a38787a3879370319740713073a8879370319740713073a88793907370319740713073a88793907370319740713073a8879390737031713073a88793987080a787a380a38793a051a341a04150419870a47087a380a354a1a451a351a051a041))).map Grid.toRows)
private def box27686_6_gram103_run0 : Option (Grid 12) := box27686_6_gram103_run0Rows.map Grid.ofRows
private theorem box27686_6_gram103_run0_eq : (box27686_6_gram99_right.bind (run row27686Orientation.signs 32 0xa097a983a08390737031a3709740713073a880a7a38787a3879370319740713073a8879370319740713073a88793907370319740713073a88793907370319740713073a8879390737031713073a88793987080a787a380a38793a051a341a04150419870a47087a380a354a1a451a351a051a041)) = box27686_6_gram103_run0 := by decide +kernel

private def box27686_6_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram103_run0.bind (run row27686Orientation.signs 26 0xa097a983a08390737031a3709740713073a880a7a38787a3879370319740713073a8879370319740713073a88793907370319740))).map Grid.toRows)
private def box27686_6_gram103_run32 : Option (Grid 12) := box27686_6_gram103_run32Rows.map Grid.ofRows
private theorem box27686_6_gram103_run32_eq : (box27686_6_gram103_run0.bind (run row27686Orientation.signs 26 0xa097a983a08390737031a3709740713073a880a7a38787a3879370319740713073a8879370319740713073a88793907370319740)) = box27686_6_gram103_run32 := by decide +kernel

private theorem box27686_6_gram103_run : box27686_6_gram99_right.bind (run row27686Orientation.signs 58 0xa097a983a08390737031a3709740713073a880a7a38787a3879370319740713073a8879370319740713073a88793907370319740713073a88793907370319740713073a8879390737031713073a88793987080a787a380a38793a051a341a04150419870a47087a380a354a1a451a351a051a041) = box27686_6_gram103_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xa097a983a08390737031a3709740713073a880a7a38787a3879370319740713073a8879370319740713073a88793907370319740713073a88793907370319740713073a8879390737031713073a88793987080a787a380a38793a051a341a04150419870a47087a380a354a1a451a351a051a041 box27686_6_gram103_run0_eq (box27686_6_gram103_run32_eq)

def box27686_6_gram103 : Tree 12 := .close 58 0xa097a983a08390737031a3709740713073a880a7a38787a3879370319740713073a8879370319740713073a88793907370319740713073a88793907370319740713073a8879390737031713073a88793987080a787a380a38793a051a341a04150419870a47087a380a354a1a451a351a051a041
private theorem box27686_6_gram103_checked : box27686_6_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram99_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram103_run (by decide +kernel)

def box27686_6_gram99 : Tree 12 := .split 13 0x50419740907354a1a47170314370974071309073703197407130 1 10 (134486167441727) box27686_6_gram100 box27686_6_gram103
private theorem box27686_6_gram99_checked : box27686_6_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram98_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram99_run box27686_6_gram99_left_eq box27686_6_gram99_right_eq box27686_6_gram100_checked box27686_6_gram103_checked

private def box27686_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram98_right.bind (run row27686Orientation.signs 21 0x8093907387917031a370974071307031713091749073a0517031974071309173507375a1753170317130))).map Grid.toRows)
private def box27686_6_gram104_run0 : Option (Grid 12) := box27686_6_gram104_run0Rows.map Grid.ofRows
private theorem box27686_6_gram104_run0_eq : (box27686_6_gram98_right.bind (run row27686Orientation.signs 21 0x8093907387917031a370974071307031713091749073a0517031974071309173507375a1753170317130)) = box27686_6_gram104_run0 := by decide +kernel

private theorem box27686_6_gram104_run : box27686_6_gram98_right.bind (run row27686Orientation.signs 21 0x8093907387917031a370974071307031713091749073a0517031974071309173507375a1753170317130) = box27686_6_gram104_run0 :=
  box27686_6_gram104_run0_eq

private def box27686_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram104_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram104_left : Option (Grid 12) := box27686_6_gram104_leftRows.map Grid.ofRows
private theorem box27686_6_gram104_left_eq : splitChild? row27686Orientation.signs box27686_6_gram104_run0 0 0 1 10 (134486167441727) false = box27686_6_gram104_left := by decide +kernel

private def box27686_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram104_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram104_right : Option (Grid 12) := box27686_6_gram104_rightRows.map Grid.ofRows
private theorem box27686_6_gram104_right_eq : splitChild? row27686Orientation.signs box27686_6_gram104_run0 0 0 1 10 (134486167441727) true = box27686_6_gram104_right := by decide +kernel

private def box27686_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram104_left.bind (run row27686Orientation.signs 13 0xa083a31080a9a097a983a9709870a37087a380a3a073a051a341))).map Grid.toRows)
private def box27686_6_gram105_run0 : Option (Grid 12) := box27686_6_gram105_run0Rows.map Grid.ofRows
private theorem box27686_6_gram105_run0_eq : (box27686_6_gram104_left.bind (run row27686Orientation.signs 13 0xa083a31080a9a097a983a9709870a37087a380a3a073a051a341)) = box27686_6_gram105_run0 := by decide +kernel

private theorem box27686_6_gram105_run : box27686_6_gram104_left.bind (run row27686Orientation.signs 13 0xa083a31080a9a097a983a9709870a37087a380a3a073a051a341) = box27686_6_gram105_run0 :=
  box27686_6_gram105_run0_eq

def box27686_6_gram105 : Tree 12 := .close 13 0xa083a31080a9a097a983a9709870a37087a380a3a073a051a341
private theorem box27686_6_gram105_checked : box27686_6_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram104_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram105_run (by decide +kernel)

private def box27686_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram104_right.bind (run row27686Orientation.signs 9 0xa983a9709870a37587a380a375a1a351a051))).map Grid.toRows)
private def box27686_6_gram106_run0 : Option (Grid 12) := box27686_6_gram106_run0Rows.map Grid.ofRows
private theorem box27686_6_gram106_run0_eq : (box27686_6_gram104_right.bind (run row27686Orientation.signs 9 0xa983a9709870a37587a380a375a1a351a051)) = box27686_6_gram106_run0 := by decide +kernel

private theorem box27686_6_gram106_run : box27686_6_gram104_right.bind (run row27686Orientation.signs 9 0xa983a9709870a37587a380a375a1a351a051) = box27686_6_gram106_run0 :=
  box27686_6_gram106_run0_eq

def box27686_6_gram106 : Tree 12 := .close 9 0xa983a9709870a37587a380a375a1a351a051
private theorem box27686_6_gram106_checked : box27686_6_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram104_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram106_run (by decide +kernel)

def box27686_6_gram104 : Tree 12 := .split 21 0x8093907387917031a370974071307031713091749073a0517031974071309173507375a1753170317130 1 10 (134486167441727) box27686_6_gram105 box27686_6_gram106
private theorem box27686_6_gram104_checked : box27686_6_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram98_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram104_run box27686_6_gram104_left_eq box27686_6_gram104_right_eq box27686_6_gram105_checked box27686_6_gram106_checked

def box27686_6_gram98 : Tree 12 := .split 2 0xa974a471 3 7 (-12295930791605) box27686_6_gram99 box27686_6_gram104
private theorem box27686_6_gram98_checked : box27686_6_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram97_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram98_run box27686_6_gram98_left_eq box27686_6_gram98_right_eq box27686_6_gram99_checked box27686_6_gram104_checked

private def box27686_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram97_right.bind (run row27686Orientation.signs 8 0x98705073974087a380a3a07375a3a351))).map Grid.toRows)
private def box27686_6_gram107_run0 : Option (Grid 12) := box27686_6_gram107_run0Rows.map Grid.ofRows
private theorem box27686_6_gram107_run0_eq : (box27686_6_gram97_right.bind (run row27686Orientation.signs 8 0x98705073974087a380a3a07375a3a351)) = box27686_6_gram107_run0 := by decide +kernel

private theorem box27686_6_gram107_run : box27686_6_gram97_right.bind (run row27686Orientation.signs 8 0x98705073974087a380a3a07375a3a351) = box27686_6_gram107_run0 :=
  box27686_6_gram107_run0_eq

private def box27686_6_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram107_run0 0 0 1 10 (181549328355761) false).map Grid.toRows)
private def box27686_6_gram107_left : Option (Grid 12) := box27686_6_gram107_leftRows.map Grid.ofRows
private theorem box27686_6_gram107_left_eq : splitChild? row27686Orientation.signs box27686_6_gram107_run0 0 0 1 10 (181549328355761) false = box27686_6_gram107_left := by decide +kernel

private def box27686_6_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram107_run0 0 0 1 10 (181549328355761) true).map Grid.toRows)
private def box27686_6_gram107_right : Option (Grid 12) := box27686_6_gram107_rightRows.map Grid.ofRows
private theorem box27686_6_gram107_right_eq : splitChild? row27686Orientation.signs box27686_6_gram107_run0 0 0 1 10 (181549328355761) true = box27686_6_gram107_right := by decide +kernel

private def box27686_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram107_left.bind (run row27686Orientation.signs 29 0x984084a780a780a3879384939073a04170414031a470984084a7437587a375a380a3879384937351a341a04170414031437554a1a471a451a051))).map Grid.toRows)
private def box27686_6_gram108_run0 : Option (Grid 12) := box27686_6_gram108_run0Rows.map Grid.ofRows
private theorem box27686_6_gram108_run0_eq : (box27686_6_gram107_left.bind (run row27686Orientation.signs 29 0x984084a780a780a3879384939073a04170414031a470984084a7437587a375a380a3879384937351a341a04170414031437554a1a471a451a051)) = box27686_6_gram108_run0 := by decide +kernel

private theorem box27686_6_gram108_run : box27686_6_gram107_left.bind (run row27686Orientation.signs 29 0x984084a780a780a3879384939073a04170414031a470984084a7437587a375a380a3879384937351a341a04170414031437554a1a471a451a051) = box27686_6_gram108_run0 :=
  box27686_6_gram108_run0_eq

private def box27686_6_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram108_run0 0 0 1 7 (-178894487354761) false).map Grid.toRows)
private def box27686_6_gram108_left : Option (Grid 12) := box27686_6_gram108_leftRows.map Grid.ofRows
private theorem box27686_6_gram108_left_eq : splitChild? row27686Orientation.signs box27686_6_gram108_run0 0 0 1 7 (-178894487354761) false = box27686_6_gram108_left := by decide +kernel

private def box27686_6_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram108_run0 0 0 1 7 (-178894487354761) true).map Grid.toRows)
private def box27686_6_gram108_right : Option (Grid 12) := box27686_6_gram108_rightRows.map Grid.ofRows
private theorem box27686_6_gram108_right_eq : splitChild? row27686Orientation.signs box27686_6_gram108_run0 0 0 1 7 (-178894487354761) true = box27686_6_gram108_right := by decide +kernel

private def box27686_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram108_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_6_gram109_run0 : Option (Grid 12) := box27686_6_gram109_run0Rows.map Grid.ofRows
private theorem box27686_6_gram109_run0_eq : (box27686_6_gram108_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_6_gram109_run0 := by decide +kernel

private theorem box27686_6_gram109_run : box27686_6_gram108_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_6_gram109_run0 :=
  box27686_6_gram109_run0_eq

def box27686_6_gram109 : Tree 12 := .close 1 0x3071
private theorem box27686_6_gram109_checked : box27686_6_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram108_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram109_run (by decide +kernel)

private def box27686_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram108_right.bind (run row27686Orientation.signs 32 0xb39773b5b795b37575b3b793b5739573b3a995b8b7a885a7b375ba83b783b5738573b3a9b7a8b398a983b7839873a351a940974087a38793907353717351a0414031a4709740437575a3a35170315371735175a3a983a35153717541))).map Grid.toRows)
private def box27686_6_gram110_run0 : Option (Grid 12) := box27686_6_gram110_run0Rows.map Grid.ofRows
private theorem box27686_6_gram110_run0_eq : (box27686_6_gram108_right.bind (run row27686Orientation.signs 32 0xb39773b5b795b37575b3b793b5739573b3a995b8b7a885a7b375ba83b783b5738573b3a9b7a8b398a983b7839873a351a940974087a38793907353717351a0414031a4709740437575a3a35170315371735175a3a983a35153717541)) = box27686_6_gram110_run0 := by decide +kernel

private def box27686_6_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram110_run0.bind (run row27686Orientation.signs 14 0xb39773b5b795b37575b3b793b5739573b3a995b8b7a885a7b375ba83))).map Grid.toRows)
private def box27686_6_gram110_run32 : Option (Grid 12) := box27686_6_gram110_run32Rows.map Grid.ofRows
private theorem box27686_6_gram110_run32_eq : (box27686_6_gram110_run0.bind (run row27686Orientation.signs 14 0xb39773b5b795b37575b3b793b5739573b3a995b8b7a885a7b375ba83)) = box27686_6_gram110_run32 := by decide +kernel

private theorem box27686_6_gram110_run : box27686_6_gram108_right.bind (run row27686Orientation.signs 46 0xb39773b5b795b37575b3b793b5739573b3a995b8b7a885a7b375ba83b783b5738573b3a9b7a8b398a983b7839873a351a940974087a38793907353717351a0414031a4709740437575a3a35170315371735175a3a983a35153717541) = box27686_6_gram110_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb39773b5b795b37575b3b793b5739573b3a995b8b7a885a7b375ba83b783b5738573b3a9b7a8b398a983b7839873a351a940974087a38793907353717351a0414031a4709740437575a3a35170315371735175a3a983a35153717541 box27686_6_gram110_run0_eq (box27686_6_gram110_run32_eq)

def box27686_6_gram110 : Tree 12 := .close 46 0xb39773b5b795b37575b3b793b5739573b3a995b8b7a885a7b375ba83b783b5738573b3a9b7a8b398a983b7839873a351a940974087a38793907353717351a0414031a4709740437575a3a35170315371735175a3a983a35153717541
private theorem box27686_6_gram110_checked : box27686_6_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram108_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram110_run (by decide +kernel)

def box27686_6_gram108 : Tree 12 := .split 29 0x984084a780a780a3879384939073a04170414031a470984084a7437587a375a380a3879384937351a341a04170414031437554a1a471a451a051 1 7 (-178894487354761) box27686_6_gram109 box27686_6_gram110
private theorem box27686_6_gram108_checked : box27686_6_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram107_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram108_run box27686_6_gram108_left_eq box27686_6_gram108_right_eq box27686_6_gram109_checked box27686_6_gram110_checked

private def box27686_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram107_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_6_gram111_run0 : Option (Grid 12) := box27686_6_gram111_run0Rows.map Grid.ofRows
private theorem box27686_6_gram111_run0_eq : (box27686_6_gram107_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_6_gram111_run0 := by decide +kernel

private theorem box27686_6_gram111_run : box27686_6_gram107_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_6_gram111_run0 :=
  box27686_6_gram111_run0_eq

def box27686_6_gram111 : Tree 12 := .close 1 0xa031
private theorem box27686_6_gram111_checked : box27686_6_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram107_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram111_run (by decide +kernel)

def box27686_6_gram107 : Tree 12 := .split 8 0x98705073974087a380a3a07375a3a351 1 10 (181549328355761) box27686_6_gram108 box27686_6_gram111
private theorem box27686_6_gram107_checked : box27686_6_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram97_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram107_run box27686_6_gram107_left_eq box27686_6_gram107_right_eq box27686_6_gram108_checked box27686_6_gram111_checked

def box27686_6_gram97 : Tree 12 := .split 2 0x97417041 1 10 (158017747898744) box27686_6_gram98 box27686_6_gram107
theorem box27686_6_gram97_checked : box27686_6_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram96_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram97_run box27686_6_gram97_left_eq box27686_6_gram97_right_eq box27686_6_gram98_checked box27686_6_gram107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
