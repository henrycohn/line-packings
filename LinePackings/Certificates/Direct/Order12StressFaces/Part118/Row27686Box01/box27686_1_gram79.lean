module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram78_left.bind (run row27686Orientation.signs 5 0x95745471974175417041))).map Grid.toRows)
private def box27686_1_gram79_run0 : Option (Grid 12) := box27686_1_gram79_run0Rows.map Grid.ofRows
private theorem box27686_1_gram79_run0_eq : (box27686_1_gram78_left.bind (run row27686Orientation.signs 5 0x95745471974175417041)) = box27686_1_gram79_run0 := by decide +kernel

private theorem box27686_1_gram79_run : box27686_1_gram78_left.bind (run row27686Orientation.signs 5 0x95745471974175417041) = box27686_1_gram79_run0 :=
  box27686_1_gram79_run0_eq

private def box27686_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram79_run0 0 0 1 10 (156654255211450) false).map Grid.toRows)
private def box27686_1_gram79_left : Option (Grid 12) := box27686_1_gram79_leftRows.map Grid.ofRows
private theorem box27686_1_gram79_left_eq : splitChild? row27686Orientation.signs box27686_1_gram79_run0 0 0 1 10 (156654255211450) false = box27686_1_gram79_left := by decide +kernel

private def box27686_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram79_run0 0 0 1 10 (156654255211450) true).map Grid.toRows)
private def box27686_1_gram79_right : Option (Grid 12) := box27686_1_gram79_rightRows.map Grid.ofRows
private theorem box27686_1_gram79_right_eq : splitChild? row27686Orientation.signs box27686_1_gram79_run0 0 0 1 10 (156654255211450) true = box27686_1_gram79_right := by decide +kernel

private def box27686_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram79_left.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_1_gram80_run0 : Option (Grid 12) := box27686_1_gram80_run0Rows.map Grid.ofRows
private theorem box27686_1_gram80_run0_eq : (box27686_1_gram79_left.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_1_gram80_run0 := by decide +kernel

private theorem box27686_1_gram80_run : box27686_1_gram79_left.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_1_gram80_run0 :=
  box27686_1_gram80_run0_eq

private def box27686_1_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram80_run0 0 0 3 7 (-14426060611487) false).map Grid.toRows)
private def box27686_1_gram80_left : Option (Grid 12) := box27686_1_gram80_leftRows.map Grid.ofRows
private theorem box27686_1_gram80_left_eq : splitChild? row27686Orientation.signs box27686_1_gram80_run0 0 0 3 7 (-14426060611487) false = box27686_1_gram80_left := by decide +kernel

private def box27686_1_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram80_run0 0 0 3 7 (-14426060611487) true).map Grid.toRows)
private def box27686_1_gram80_right : Option (Grid 12) := box27686_1_gram80_rightRows.map Grid.ofRows
private theorem box27686_1_gram80_right_eq : splitChild? row27686Orientation.signs box27686_1_gram80_run0 0 0 3 7 (-14426060611487) true = box27686_1_gram80_right := by decide +kernel

private def box27686_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram80_left.bind (run row27686Orientation.signs 8 0x9740907354a170314370974071307031))).map Grid.toRows)
private def box27686_1_gram81_run0 : Option (Grid 12) := box27686_1_gram81_run0Rows.map Grid.ofRows
private theorem box27686_1_gram81_run0_eq : (box27686_1_gram80_left.bind (run row27686Orientation.signs 8 0x9740907354a170314370974071307031)) = box27686_1_gram81_run0 := by decide +kernel

private theorem box27686_1_gram81_run : box27686_1_gram80_left.bind (run row27686Orientation.signs 8 0x9740907354a170314370974071307031) = box27686_1_gram81_run0 :=
  box27686_1_gram81_run0_eq

private def box27686_1_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram81_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram81_left : Option (Grid 12) := box27686_1_gram81_leftRows.map Grid.ofRows
private theorem box27686_1_gram81_left_eq : splitChild? row27686Orientation.signs box27686_1_gram81_run0 0 0 1 10 (132902723294452) false = box27686_1_gram81_left := by decide +kernel

private def box27686_1_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram81_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram81_right : Option (Grid 12) := box27686_1_gram81_rightRows.map Grid.ofRows
private theorem box27686_1_gram81_right_eq : splitChild? row27686Orientation.signs box27686_1_gram81_run0 0 0 1 10 (132902723294452) true = box27686_1_gram81_right := by decide +kernel

private def box27686_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram81_left.bind (run row27686Orientation.signs 3 0xa051504154a1))).map Grid.toRows)
private def box27686_1_gram82_run0 : Option (Grid 12) := box27686_1_gram82_run0Rows.map Grid.ofRows
private theorem box27686_1_gram82_run0_eq : (box27686_1_gram81_left.bind (run row27686Orientation.signs 3 0xa051504154a1)) = box27686_1_gram82_run0 := by decide +kernel

private theorem box27686_1_gram82_run : box27686_1_gram81_left.bind (run row27686Orientation.signs 3 0xa051504154a1) = box27686_1_gram82_run0 :=
  box27686_1_gram82_run0_eq

private def box27686_1_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram82_run0 0 0 1 7 (-179938365855158) false).map Grid.toRows)
private def box27686_1_gram82_left : Option (Grid 12) := box27686_1_gram82_leftRows.map Grid.ofRows
private theorem box27686_1_gram82_left_eq : splitChild? row27686Orientation.signs box27686_1_gram82_run0 0 0 1 7 (-179938365855158) false = box27686_1_gram82_left := by decide +kernel

private def box27686_1_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram82_run0 0 0 1 7 (-179938365855158) true).map Grid.toRows)
private def box27686_1_gram82_right : Option (Grid 12) := box27686_1_gram82_rightRows.map Grid.ofRows
private theorem box27686_1_gram82_right_eq : splitChild? row27686Orientation.signs box27686_1_gram82_run0 0 0 1 7 (-179938365855158) true = box27686_1_gram82_right := by decide +kernel

private def box27686_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram82_left.bind (run row27686Orientation.signs 3 0x321021a73271))).map Grid.toRows)
private def box27686_1_gram83_run0 : Option (Grid 12) := box27686_1_gram83_run0Rows.map Grid.ofRows
private theorem box27686_1_gram83_run0_eq : (box27686_1_gram82_left.bind (run row27686Orientation.signs 3 0x321021a73271)) = box27686_1_gram83_run0 := by decide +kernel

private theorem box27686_1_gram83_run : box27686_1_gram82_left.bind (run row27686Orientation.signs 3 0x321021a73271) = box27686_1_gram83_run0 :=
  box27686_1_gram83_run0_eq

def box27686_1_gram83 : Tree 12 := .close 3 0x321021a73271
private theorem box27686_1_gram83_checked : box27686_1_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram83_run (by decide +kernel)

private def box27686_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram82_right.bind (run row27686Orientation.signs 12 0xa097a094a983a341a0419831403197409173a47143717031))).map Grid.toRows)
private def box27686_1_gram84_run0 : Option (Grid 12) := box27686_1_gram84_run0Rows.map Grid.ofRows
private theorem box27686_1_gram84_run0_eq : (box27686_1_gram82_right.bind (run row27686Orientation.signs 12 0xa097a094a983a341a0419831403197409173a47143717031)) = box27686_1_gram84_run0 := by decide +kernel

private theorem box27686_1_gram84_run : box27686_1_gram82_right.bind (run row27686Orientation.signs 12 0xa097a094a983a341a0419831403197409173a47143717031) = box27686_1_gram84_run0 :=
  box27686_1_gram84_run0_eq

def box27686_1_gram84 : Tree 12 := .close 12 0xa097a094a983a341a0419831403197409173a47143717031
private theorem box27686_1_gram84_checked : box27686_1_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram82_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram84_run (by decide +kernel)

def box27686_1_gram82 : Tree 12 := .split 3 0xa051504154a1 1 7 (-179938365855158) box27686_1_gram83 box27686_1_gram84
private theorem box27686_1_gram82_checked : box27686_1_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram81_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram82_run box27686_1_gram82_left_eq box27686_1_gram82_right_eq box27686_1_gram83_checked box27686_1_gram84_checked

private def box27686_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram81_right.bind (run row27686Orientation.signs 32 0xa097a983a08390737031a3709740713073a880a7a38787a38793907370319740713073a88793907370319870713073a880a78793987080a780a38793a0419870a47080a787a380a38793a051a341a0419870a47087a380a3507375a1a451a351a051a0415041))).map Grid.toRows)
private def box27686_1_gram85_run0 : Option (Grid 12) := box27686_1_gram85_run0Rows.map Grid.ofRows
private theorem box27686_1_gram85_run0_eq : (box27686_1_gram81_right.bind (run row27686Orientation.signs 32 0xa097a983a08390737031a3709740713073a880a7a38787a38793907370319740713073a88793907370319870713073a880a78793987080a780a38793a0419870a47080a787a380a38793a051a341a0419870a47087a380a3507375a1a451a351a051a0415041)) = box27686_1_gram85_run0 := by decide +kernel

private def box27686_1_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram85_run0.bind (run row27686Orientation.signs 19 0xa097a983a08390737031a3709740713073a880a7a38787a38793907370319740713073a88793))).map Grid.toRows)
private def box27686_1_gram85_run32 : Option (Grid 12) := box27686_1_gram85_run32Rows.map Grid.ofRows
private theorem box27686_1_gram85_run32_eq : (box27686_1_gram85_run0.bind (run row27686Orientation.signs 19 0xa097a983a08390737031a3709740713073a880a7a38787a38793907370319740713073a88793)) = box27686_1_gram85_run32 := by decide +kernel

private theorem box27686_1_gram85_run : box27686_1_gram81_right.bind (run row27686Orientation.signs 51 0xa097a983a08390737031a3709740713073a880a7a38787a38793907370319740713073a88793907370319870713073a880a78793987080a780a38793a0419870a47080a787a380a38793a051a341a0419870a47087a380a3507375a1a451a351a051a0415041) = box27686_1_gram85_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa097a983a08390737031a3709740713073a880a7a38787a38793907370319740713073a88793907370319870713073a880a78793987080a780a38793a0419870a47080a787a380a38793a051a341a0419870a47087a380a3507375a1a451a351a051a0415041 box27686_1_gram85_run0_eq (box27686_1_gram85_run32_eq)

def box27686_1_gram85 : Tree 12 := .close 51 0xa097a983a08390737031a3709740713073a880a7a38787a38793907370319740713073a88793907370319870713073a880a78793987080a780a38793a0419870a47080a787a380a38793a051a341a0419870a47087a380a3507375a1a451a351a051a0415041
private theorem box27686_1_gram85_checked : box27686_1_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram81_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram85_run (by decide +kernel)

def box27686_1_gram81 : Tree 12 := .split 8 0x9740907354a170314370974071307031 1 10 (132902723294452) box27686_1_gram82 box27686_1_gram85
private theorem box27686_1_gram81_checked : box27686_1_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram80_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram81_run box27686_1_gram81_left_eq box27686_1_gram81_right_eq box27686_1_gram82_checked box27686_1_gram85_checked

private def box27686_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram80_right.bind (run row27686Orientation.signs 12 0x97409073a470a370a051703197407130507375a170317130))).map Grid.toRows)
private def box27686_1_gram86_run0 : Option (Grid 12) := box27686_1_gram86_run0Rows.map Grid.ofRows
private theorem box27686_1_gram86_run0_eq : (box27686_1_gram80_right.bind (run row27686Orientation.signs 12 0x97409073a470a370a051703197407130507375a170317130)) = box27686_1_gram86_run0 := by decide +kernel

private theorem box27686_1_gram86_run : box27686_1_gram80_right.bind (run row27686Orientation.signs 12 0x97409073a470a370a051703197407130507375a170317130) = box27686_1_gram86_run0 :=
  box27686_1_gram86_run0_eq

private def box27686_1_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram86_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram86_left : Option (Grid 12) := box27686_1_gram86_leftRows.map Grid.ofRows
private theorem box27686_1_gram86_left_eq : splitChild? row27686Orientation.signs box27686_1_gram86_run0 0 0 1 10 (132902723294452) false = box27686_1_gram86_left := by decide +kernel

private def box27686_1_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram86_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram86_right : Option (Grid 12) := box27686_1_gram86_rightRows.map Grid.ofRows
private theorem box27686_1_gram86_right_eq : splitChild? row27686Orientation.signs box27686_1_gram86_run0 0 0 1 10 (132902723294452) true = box27686_1_gram86_right := by decide +kernel

private def box27686_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram86_left.bind (run row27686Orientation.signs 18 0xa983a341a490987080a987a380a3a9839853a041a970a470a3709573a07375a1a051a341))).map Grid.toRows)
private def box27686_1_gram87_run0 : Option (Grid 12) := box27686_1_gram87_run0Rows.map Grid.ofRows
private theorem box27686_1_gram87_run0_eq : (box27686_1_gram86_left.bind (run row27686Orientation.signs 18 0xa983a341a490987080a987a380a3a9839853a041a970a470a3709573a07375a1a051a341)) = box27686_1_gram87_run0 := by decide +kernel

private theorem box27686_1_gram87_run : box27686_1_gram86_left.bind (run row27686Orientation.signs 18 0xa983a341a490987080a987a380a3a9839853a041a970a470a3709573a07375a1a051a341) = box27686_1_gram87_run0 :=
  box27686_1_gram87_run0_eq

def box27686_1_gram87 : Tree 12 := .close 18 0xa983a341a490987080a987a380a3a9839853a041a970a470a3709573a07375a1a051a341
private theorem box27686_1_gram87_checked : box27686_1_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram86_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram87_run (by decide +kernel)

private def box27686_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram86_right.bind (run row27686Orientation.signs 12 0xa983a341a9709870a470a37087a380a3a451a351a051a041))).map Grid.toRows)
private def box27686_1_gram88_run0 : Option (Grid 12) := box27686_1_gram88_run0Rows.map Grid.ofRows
private theorem box27686_1_gram88_run0_eq : (box27686_1_gram86_right.bind (run row27686Orientation.signs 12 0xa983a341a9709870a470a37087a380a3a451a351a051a041)) = box27686_1_gram88_run0 := by decide +kernel

private theorem box27686_1_gram88_run : box27686_1_gram86_right.bind (run row27686Orientation.signs 12 0xa983a341a9709870a470a37087a380a3a451a351a051a041) = box27686_1_gram88_run0 :=
  box27686_1_gram88_run0_eq

def box27686_1_gram88 : Tree 12 := .close 12 0xa983a341a9709870a470a37087a380a3a451a351a051a041
private theorem box27686_1_gram88_checked : box27686_1_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram86_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram88_run (by decide +kernel)

def box27686_1_gram86 : Tree 12 := .split 12 0x97409073a470a370a051703197407130507375a170317130 1 10 (132902723294452) box27686_1_gram87 box27686_1_gram88
private theorem box27686_1_gram86_checked : box27686_1_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram80_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram86_run box27686_1_gram86_left_eq box27686_1_gram86_right_eq box27686_1_gram87_checked box27686_1_gram88_checked

def box27686_1_gram80 : Tree 12 := .split 2 0xa974a471 3 7 (-14426060611487) box27686_1_gram81 box27686_1_gram86
private theorem box27686_1_gram80_checked : box27686_1_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram79_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram80_run box27686_1_gram80_left_eq box27686_1_gram80_right_eq box27686_1_gram81_checked box27686_1_gram86_checked

private def box27686_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram79_right.bind (run row27686Orientation.signs 7 0x9870974087a375a380a3a073a351))).map Grid.toRows)
private def box27686_1_gram89_run0 : Option (Grid 12) := box27686_1_gram89_run0Rows.map Grid.ofRows
private theorem box27686_1_gram89_run0_eq : (box27686_1_gram79_right.bind (run row27686Orientation.signs 7 0x9870974087a375a380a3a073a351)) = box27686_1_gram89_run0 := by decide +kernel

private theorem box27686_1_gram89_run : box27686_1_gram79_right.bind (run row27686Orientation.signs 7 0x9870974087a375a380a3a073a351) = box27686_1_gram89_run0 :=
  box27686_1_gram89_run0_eq

private def box27686_1_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram89_run0 0 0 1 7 (-180405787128448) false).map Grid.toRows)
private def box27686_1_gram89_left : Option (Grid 12) := box27686_1_gram89_leftRows.map Grid.ofRows
private theorem box27686_1_gram89_left_eq : splitChild? row27686Orientation.signs box27686_1_gram89_run0 0 0 1 7 (-180405787128448) false = box27686_1_gram89_left := by decide +kernel

private def box27686_1_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram89_run0 0 0 1 7 (-180405787128448) true).map Grid.toRows)
private def box27686_1_gram89_right : Option (Grid 12) := box27686_1_gram89_rightRows.map Grid.ofRows
private theorem box27686_1_gram89_right_eq : splitChild? row27686Orientation.signs box27686_1_gram89_run0 0 0 1 7 (-180405787128448) true = box27686_1_gram89_right := by decide +kernel

private def box27686_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram89_left.bind (run row27686Orientation.signs 5 0xa1757153537173517531))).map Grid.toRows)
private def box27686_1_gram90_run0 : Option (Grid 12) := box27686_1_gram90_run0Rows.map Grid.ofRows
private theorem box27686_1_gram90_run0_eq : (box27686_1_gram89_left.bind (run row27686Orientation.signs 5 0xa1757153537173517531)) = box27686_1_gram90_run0 := by decide +kernel

private theorem box27686_1_gram90_run : box27686_1_gram89_left.bind (run row27686Orientation.signs 5 0xa1757153537173517531) = box27686_1_gram90_run0 :=
  box27686_1_gram90_run0_eq

def box27686_1_gram90 : Tree 12 := .close 5 0xa1757153537173517531
private theorem box27686_1_gram90_checked : box27686_1_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram89_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram90_run (by decide +kernel)

private def box27686_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram89_right.bind (run row27686Orientation.signs 2 0x50737541))).map Grid.toRows)
private def box27686_1_gram91_run0 : Option (Grid 12) := box27686_1_gram91_run0Rows.map Grid.ofRows
private theorem box27686_1_gram91_run0_eq : (box27686_1_gram89_right.bind (run row27686Orientation.signs 2 0x50737541)) = box27686_1_gram91_run0 := by decide +kernel

private theorem box27686_1_gram91_run : box27686_1_gram89_right.bind (run row27686Orientation.signs 2 0x50737541) = box27686_1_gram91_run0 :=
  box27686_1_gram91_run0_eq

private def box27686_1_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram91_run0 0 0 1 10 (180069983049195) false).map Grid.toRows)
private def box27686_1_gram91_left : Option (Grid 12) := box27686_1_gram91_leftRows.map Grid.ofRows
private theorem box27686_1_gram91_left_eq : splitChild? row27686Orientation.signs box27686_1_gram91_run0 0 0 1 10 (180069983049195) false = box27686_1_gram91_left := by decide +kernel

private def box27686_1_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram91_run0 0 0 1 10 (180069983049195) true).map Grid.toRows)
private def box27686_1_gram91_right : Option (Grid 12) := box27686_1_gram91_rightRows.map Grid.ofRows
private theorem box27686_1_gram91_right_eq : splitChild? row27686Orientation.signs box27686_1_gram91_run0 0 0 1 10 (180069983049195) true = box27686_1_gram91_right := by decide +kernel

private def box27686_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram91_left.bind (run row27686Orientation.signs 31 0xb398984097409073974085a784a780a787a387938493735170314031984084a7437575a380a3879384937351a341a0414375a97375a154a1a471a451a051))).map Grid.toRows)
private def box27686_1_gram92_run0 : Option (Grid 12) := box27686_1_gram92_run0Rows.map Grid.ofRows
private theorem box27686_1_gram92_run0_eq : (box27686_1_gram91_left.bind (run row27686Orientation.signs 31 0xb398984097409073974085a784a780a787a387938493735170314031984084a7437575a380a3879384937351a341a0414375a97375a154a1a471a451a051)) = box27686_1_gram92_run0 := by decide +kernel

private theorem box27686_1_gram92_run : box27686_1_gram91_left.bind (run row27686Orientation.signs 31 0xb398984097409073974085a784a780a787a387938493735170314031984084a7437575a380a3879384937351a341a0414375a97375a154a1a471a451a051) = box27686_1_gram92_run0 :=
  box27686_1_gram92_run0_eq

private def box27686_1_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram92_run0 0 0 3 7 (-17709993605275) false).map Grid.toRows)
private def box27686_1_gram92_left : Option (Grid 12) := box27686_1_gram92_leftRows.map Grid.ofRows
private theorem box27686_1_gram92_left_eq : splitChild? row27686Orientation.signs box27686_1_gram92_run0 0 0 3 7 (-17709993605275) false = box27686_1_gram92_left := by decide +kernel

private def box27686_1_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram92_run0 0 0 3 7 (-17709993605275) true).map Grid.toRows)
private def box27686_1_gram92_right : Option (Grid 12) := box27686_1_gram92_rightRows.map Grid.ofRows
private theorem box27686_1_gram92_right_eq : splitChild? row27686Orientation.signs box27686_1_gram92_run0 0 0 3 7 (-17709993605275) true = box27686_1_gram92_right := by decide +kernel

private def box27686_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram92_left.bind (run row27686Orientation.signs 17 0xb1a8ba98b1989174b1939783987391738173a970a940974073a887a3879390737031))).map Grid.toRows)
private def box27686_1_gram93_run0 : Option (Grid 12) := box27686_1_gram93_run0Rows.map Grid.ofRows
private theorem box27686_1_gram93_run0_eq : (box27686_1_gram92_left.bind (run row27686Orientation.signs 17 0xb1a8ba98b1989174b1939783987391738173a970a940974073a887a3879390737031)) = box27686_1_gram93_run0 := by decide +kernel

private theorem box27686_1_gram93_run : box27686_1_gram92_left.bind (run row27686Orientation.signs 17 0xb1a8ba98b1989174b1939783987391738173a970a940974073a887a3879390737031) = box27686_1_gram93_run0 :=
  box27686_1_gram93_run0_eq

def box27686_1_gram93 : Tree 12 := .close 17 0xb1a8ba98b1989174b1939783987391738173a970a940974073a887a3879390737031
private theorem box27686_1_gram93_checked : box27686_1_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram92_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram93_run (by decide +kernel)

private def box27686_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram92_right.bind (run row27686Orientation.signs 7 0xa38787a5a37575a3879385737531))).map Grid.toRows)
private def box27686_1_gram94_run0 : Option (Grid 12) := box27686_1_gram94_run0Rows.map Grid.ofRows
private theorem box27686_1_gram94_run0_eq : (box27686_1_gram92_right.bind (run row27686Orientation.signs 7 0xa38787a5a37575a3879385737531)) = box27686_1_gram94_run0 := by decide +kernel

private theorem box27686_1_gram94_run : box27686_1_gram92_right.bind (run row27686Orientation.signs 7 0xa38787a5a37575a3879385737531) = box27686_1_gram94_run0 :=
  box27686_1_gram94_run0_eq

def box27686_1_gram94 : Tree 12 := .close 7 0xa38787a5a37575a3879385737531
private theorem box27686_1_gram94_checked : box27686_1_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram92_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram94_run (by decide +kernel)

def box27686_1_gram92 : Tree 12 := .split 31 0xb398984097409073974085a784a780a787a387938493735170314031984084a7437575a380a3879384937351a341a0414375a97375a154a1a471a451a051 3 7 (-17709993605275) box27686_1_gram93 box27686_1_gram94
private theorem box27686_1_gram92_checked : box27686_1_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram91_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram92_run box27686_1_gram92_left_eq box27686_1_gram92_right_eq box27686_1_gram93_checked box27686_1_gram94_checked

private def box27686_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram91_right.bind (run row27686Orientation.signs 6 0xa175a17475a3a471a451a351))).map Grid.toRows)
private def box27686_1_gram95_run0 : Option (Grid 12) := box27686_1_gram95_run0Rows.map Grid.ofRows
private theorem box27686_1_gram95_run0_eq : (box27686_1_gram91_right.bind (run row27686Orientation.signs 6 0xa175a17475a3a471a451a351)) = box27686_1_gram95_run0 := by decide +kernel

private theorem box27686_1_gram95_run : box27686_1_gram91_right.bind (run row27686Orientation.signs 6 0xa175a17475a3a471a451a351) = box27686_1_gram95_run0 :=
  box27686_1_gram95_run0_eq

def box27686_1_gram95 : Tree 12 := .close 6 0xa175a17475a3a471a451a351
private theorem box27686_1_gram95_checked : box27686_1_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram91_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram95_run (by decide +kernel)

def box27686_1_gram91 : Tree 12 := .split 2 0x50737541 1 10 (180069983049195) box27686_1_gram92 box27686_1_gram95
private theorem box27686_1_gram91_checked : box27686_1_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram89_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram91_run box27686_1_gram91_left_eq box27686_1_gram91_right_eq box27686_1_gram92_checked box27686_1_gram95_checked

def box27686_1_gram89 : Tree 12 := .split 7 0x9870974087a375a380a3a073a351 1 7 (-180405787128448) box27686_1_gram90 box27686_1_gram91
private theorem box27686_1_gram89_checked : box27686_1_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram79_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram89_run box27686_1_gram89_left_eq box27686_1_gram89_right_eq box27686_1_gram90_checked box27686_1_gram91_checked

def box27686_1_gram79 : Tree 12 := .split 5 0x95745471974175417041 1 10 (156654255211450) box27686_1_gram80 box27686_1_gram89
theorem box27686_1_gram79_checked : box27686_1_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram78_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram79_run box27686_1_gram79_left_eq box27686_1_gram79_right_eq box27686_1_gram80_checked box27686_1_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
