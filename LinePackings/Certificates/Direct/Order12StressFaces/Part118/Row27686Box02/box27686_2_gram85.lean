module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram84_left.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_2_gram85_run0 : Option (Grid 12) := box27686_2_gram85_run0Rows.map Grid.ofRows
private theorem box27686_2_gram85_run0_eq : (box27686_2_gram84_left.bind (run row27686Orientation.signs 1 0x9741)) = box27686_2_gram85_run0 := by decide +kernel

private theorem box27686_2_gram85_run : box27686_2_gram84_left.bind (run row27686Orientation.signs 1 0x9741) = box27686_2_gram85_run0 :=
  box27686_2_gram85_run0_eq

private def box27686_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram85_run0 0 0 1 10 (156926711306594) false).map Grid.toRows)
private def box27686_2_gram85_left : Option (Grid 12) := box27686_2_gram85_leftRows.map Grid.ofRows
private theorem box27686_2_gram85_left_eq : splitChild? row27686Orientation.signs box27686_2_gram85_run0 0 0 1 10 (156926711306594) false = box27686_2_gram85_left := by decide +kernel

private def box27686_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram85_run0 0 0 1 10 (156926711306594) true).map Grid.toRows)
private def box27686_2_gram85_right : Option (Grid 12) := box27686_2_gram85_rightRows.map Grid.ofRows
private theorem box27686_2_gram85_right_eq : splitChild? row27686Orientation.signs box27686_2_gram85_run0 0 0 1 10 (156926711306594) true = box27686_2_gram85_right := by decide +kernel

private def box27686_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram85_left.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_2_gram86_run0 : Option (Grid 12) := box27686_2_gram86_run0Rows.map Grid.ofRows
private theorem box27686_2_gram86_run0_eq : (box27686_2_gram85_left.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_2_gram86_run0 := by decide +kernel

private theorem box27686_2_gram86_run : box27686_2_gram85_left.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_2_gram86_run0 :=
  box27686_2_gram86_run0_eq

private def box27686_2_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram86_run0 0 0 3 7 (-14002409233223) false).map Grid.toRows)
private def box27686_2_gram86_left : Option (Grid 12) := box27686_2_gram86_leftRows.map Grid.ofRows
private theorem box27686_2_gram86_left_eq : splitChild? row27686Orientation.signs box27686_2_gram86_run0 0 0 3 7 (-14002409233223) false = box27686_2_gram86_left := by decide +kernel

private def box27686_2_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram86_run0 0 0 3 7 (-14002409233223) true).map Grid.toRows)
private def box27686_2_gram86_right : Option (Grid 12) := box27686_2_gram86_rightRows.map Grid.ofRows
private theorem box27686_2_gram86_right_eq : splitChild? row27686Orientation.signs box27686_2_gram86_run0 0 0 3 7 (-14002409233223) true = box27686_2_gram86_right := by decide +kernel

private def box27686_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram86_left.bind (run row27686Orientation.signs 11 0x97409073703143709740713090737031974071307031))).map Grid.toRows)
private def box27686_2_gram87_run0 : Option (Grid 12) := box27686_2_gram87_run0Rows.map Grid.ofRows
private theorem box27686_2_gram87_run0_eq : (box27686_2_gram86_left.bind (run row27686Orientation.signs 11 0x97409073703143709740713090737031974071307031)) = box27686_2_gram87_run0 := by decide +kernel

private theorem box27686_2_gram87_run : box27686_2_gram86_left.bind (run row27686Orientation.signs 11 0x97409073703143709740713090737031974071307031) = box27686_2_gram87_run0 :=
  box27686_2_gram87_run0_eq

private def box27686_2_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram87_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram87_left : Option (Grid 12) := box27686_2_gram87_leftRows.map Grid.ofRows
private theorem box27686_2_gram87_left_eq : splitChild? row27686Orientation.signs box27686_2_gram87_run0 0 0 1 10 (133219048460435) false = box27686_2_gram87_left := by decide +kernel

private def box27686_2_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram87_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram87_right : Option (Grid 12) := box27686_2_gram87_rightRows.map Grid.ofRows
private theorem box27686_2_gram87_right_eq : splitChild? row27686Orientation.signs box27686_2_gram87_run0 0 0 1 10 (133219048460435) true = box27686_2_gram87_right := by decide +kernel

private def box27686_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram87_left.bind (run row27686Orientation.signs 4 0xa051504154a1a471))).map Grid.toRows)
private def box27686_2_gram88_run0 : Option (Grid 12) := box27686_2_gram88_run0Rows.map Grid.ofRows
private theorem box27686_2_gram88_run0_eq : (box27686_2_gram87_left.bind (run row27686Orientation.signs 4 0xa051504154a1a471)) = box27686_2_gram88_run0 := by decide +kernel

private theorem box27686_2_gram88_run : box27686_2_gram87_left.bind (run row27686Orientation.signs 4 0xa051504154a1a471) = box27686_2_gram88_run0 :=
  box27686_2_gram88_run0_eq

private def box27686_2_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram88_run0 0 0 1 7 (-179536962654352) false).map Grid.toRows)
private def box27686_2_gram88_left : Option (Grid 12) := box27686_2_gram88_leftRows.map Grid.ofRows
private theorem box27686_2_gram88_left_eq : splitChild? row27686Orientation.signs box27686_2_gram88_run0 0 0 1 7 (-179536962654352) false = box27686_2_gram88_left := by decide +kernel

private def box27686_2_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram88_run0 0 0 1 7 (-179536962654352) true).map Grid.toRows)
private def box27686_2_gram88_right : Option (Grid 12) := box27686_2_gram88_rightRows.map Grid.ofRows
private theorem box27686_2_gram88_right_eq : splitChild? row27686Orientation.signs box27686_2_gram88_run0 0 0 1 7 (-179536962654352) true = box27686_2_gram88_right := by decide +kernel

private def box27686_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram88_left.bind (run row27686Orientation.signs 3 0x321021a73271))).map Grid.toRows)
private def box27686_2_gram89_run0 : Option (Grid 12) := box27686_2_gram89_run0Rows.map Grid.ofRows
private theorem box27686_2_gram89_run0_eq : (box27686_2_gram88_left.bind (run row27686Orientation.signs 3 0x321021a73271)) = box27686_2_gram89_run0 := by decide +kernel

private theorem box27686_2_gram89_run : box27686_2_gram88_left.bind (run row27686Orientation.signs 3 0x321021a73271) = box27686_2_gram89_run0 :=
  box27686_2_gram89_run0_eq

def box27686_2_gram89 : Tree 12 := .close 3 0x321021a73271
private theorem box27686_2_gram89_checked : box27686_2_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram88_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram89_run (by decide +kernel)

private def box27686_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram88_right.bind (run row27686Orientation.signs 13 0xa097a094a9839073a341a0419831403197409173a47143717031))).map Grid.toRows)
private def box27686_2_gram90_run0 : Option (Grid 12) := box27686_2_gram90_run0Rows.map Grid.ofRows
private theorem box27686_2_gram90_run0_eq : (box27686_2_gram88_right.bind (run row27686Orientation.signs 13 0xa097a094a9839073a341a0419831403197409173a47143717031)) = box27686_2_gram90_run0 := by decide +kernel

private theorem box27686_2_gram90_run : box27686_2_gram88_right.bind (run row27686Orientation.signs 13 0xa097a094a9839073a341a0419831403197409173a47143717031) = box27686_2_gram90_run0 :=
  box27686_2_gram90_run0_eq

def box27686_2_gram90 : Tree 12 := .close 13 0xa097a094a9839073a341a0419831403197409173a47143717031
private theorem box27686_2_gram90_checked : box27686_2_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram88_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram90_run (by decide +kernel)

def box27686_2_gram88 : Tree 12 := .split 4 0xa051504154a1a471 1 7 (-179536962654352) box27686_2_gram89 box27686_2_gram90
private theorem box27686_2_gram88_checked : box27686_2_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram87_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram88_run box27686_2_gram88_left_eq box27686_2_gram88_right_eq box27686_2_gram89_checked box27686_2_gram90_checked

private def box27686_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram87_right.bind (run row27686Orientation.signs 32 0x53a7a397a9837531a970a370974073a8a38787a38793907370319740713073a8879390737031713073a88793987080a780a38793a0419870a47087a380a3a051a341a041504154a1a471a451))).map Grid.toRows)
private def box27686_2_gram91_run0 : Option (Grid 12) := box27686_2_gram91_run0Rows.map Grid.ofRows
private theorem box27686_2_gram91_run0_eq : (box27686_2_gram87_right.bind (run row27686Orientation.signs 32 0x53a7a397a9837531a970a370974073a8a38787a38793907370319740713073a8879390737031713073a88793987080a780a38793a0419870a47087a380a3a051a341a041504154a1a471a451)) = box27686_2_gram91_run0 := by decide +kernel

private def box27686_2_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram91_run0.bind (run row27686Orientation.signs 6 0x53a7a397a9837531a970a370))).map Grid.toRows)
private def box27686_2_gram91_run32 : Option (Grid 12) := box27686_2_gram91_run32Rows.map Grid.ofRows
private theorem box27686_2_gram91_run32_eq : (box27686_2_gram91_run0.bind (run row27686Orientation.signs 6 0x53a7a397a9837531a970a370)) = box27686_2_gram91_run32 := by decide +kernel

private theorem box27686_2_gram91_run : box27686_2_gram87_right.bind (run row27686Orientation.signs 38 0x53a7a397a9837531a970a370974073a8a38787a38793907370319740713073a8879390737031713073a88793987080a780a38793a0419870a47087a380a3a051a341a041504154a1a471a451) = box27686_2_gram91_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x53a7a397a9837531a970a370974073a8a38787a38793907370319740713073a8879390737031713073a88793987080a780a38793a0419870a47087a380a3a051a341a041504154a1a471a451 box27686_2_gram91_run0_eq (box27686_2_gram91_run32_eq)

def box27686_2_gram91 : Tree 12 := .close 38 0x53a7a397a9837531a970a370974073a8a38787a38793907370319740713073a8879390737031713073a88793987080a780a38793a0419870a47087a380a3a051a341a041504154a1a471a451
private theorem box27686_2_gram91_checked : box27686_2_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram87_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram91_run (by decide +kernel)

def box27686_2_gram87 : Tree 12 := .split 11 0x97409073703143709740713090737031974071307031 1 10 (133219048460435) box27686_2_gram88 box27686_2_gram91
private theorem box27686_2_gram87_checked : box27686_2_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram86_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram87_run box27686_2_gram87_left_eq box27686_2_gram87_right_eq box27686_2_gram88_checked box27686_2_gram91_checked

private def box27686_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram86_right.bind (run row27686Orientation.signs 19 0x97409073507375a198317031a470974071309174a0517031974071309173507375a175317031))).map Grid.toRows)
private def box27686_2_gram92_run0 : Option (Grid 12) := box27686_2_gram92_run0Rows.map Grid.ofRows
private theorem box27686_2_gram92_run0_eq : (box27686_2_gram86_right.bind (run row27686Orientation.signs 19 0x97409073507375a198317031a470974071309174a0517031974071309173507375a175317031)) = box27686_2_gram92_run0 := by decide +kernel

private theorem box27686_2_gram92_run : box27686_2_gram86_right.bind (run row27686Orientation.signs 19 0x97409073507375a198317031a470974071309174a0517031974071309173507375a175317031) = box27686_2_gram92_run0 :=
  box27686_2_gram92_run0_eq

private def box27686_2_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram92_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram92_left : Option (Grid 12) := box27686_2_gram92_leftRows.map Grid.ofRows
private theorem box27686_2_gram92_left_eq : splitChild? row27686Orientation.signs box27686_2_gram92_run0 0 0 1 10 (133219048460435) false = box27686_2_gram92_left := by decide +kernel

private def box27686_2_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram92_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram92_right : Option (Grid 12) := box27686_2_gram92_rightRows.map Grid.ofRows
private theorem box27686_2_gram92_right_eq : splitChild? row27686Orientation.signs box27686_2_gram92_run0 0 0 1 10 (133219048460435) true = box27686_2_gram92_right := by decide +kernel

private def box27686_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram92_left.bind (run row27686Orientation.signs 15 0xa983a341a490987080a987a380a3a983a041a970a470a370a073a051a341))).map Grid.toRows)
private def box27686_2_gram93_run0 : Option (Grid 12) := box27686_2_gram93_run0Rows.map Grid.ofRows
private theorem box27686_2_gram93_run0_eq : (box27686_2_gram92_left.bind (run row27686Orientation.signs 15 0xa983a341a490987080a987a380a3a983a041a970a470a370a073a051a341)) = box27686_2_gram93_run0 := by decide +kernel

private theorem box27686_2_gram93_run : box27686_2_gram92_left.bind (run row27686Orientation.signs 15 0xa983a341a490987080a987a380a3a983a041a970a470a370a073a051a341) = box27686_2_gram93_run0 :=
  box27686_2_gram93_run0_eq

def box27686_2_gram93 : Tree 12 := .close 15 0xa983a341a490987080a987a380a3a983a041a970a470a370a073a051a341
private theorem box27686_2_gram93_checked : box27686_2_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram92_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram93_run (by decide +kernel)

private def box27686_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram92_right.bind (run row27686Orientation.signs 12 0xa983a341a9709870a37587a380a375a1a451a351a051a041))).map Grid.toRows)
private def box27686_2_gram94_run0 : Option (Grid 12) := box27686_2_gram94_run0Rows.map Grid.ofRows
private theorem box27686_2_gram94_run0_eq : (box27686_2_gram92_right.bind (run row27686Orientation.signs 12 0xa983a341a9709870a37587a380a375a1a451a351a051a041)) = box27686_2_gram94_run0 := by decide +kernel

private theorem box27686_2_gram94_run : box27686_2_gram92_right.bind (run row27686Orientation.signs 12 0xa983a341a9709870a37587a380a375a1a451a351a051a041) = box27686_2_gram94_run0 :=
  box27686_2_gram94_run0_eq

def box27686_2_gram94 : Tree 12 := .close 12 0xa983a341a9709870a37587a380a375a1a451a351a051a041
private theorem box27686_2_gram94_checked : box27686_2_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram92_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram94_run (by decide +kernel)

def box27686_2_gram92 : Tree 12 := .split 19 0x97409073507375a198317031a470974071309174a0517031974071309173507375a175317031 1 10 (133219048460435) box27686_2_gram93 box27686_2_gram94
private theorem box27686_2_gram92_checked : box27686_2_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram86_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram92_run box27686_2_gram92_left_eq box27686_2_gram92_right_eq box27686_2_gram93_checked box27686_2_gram94_checked

def box27686_2_gram86 : Tree 12 := .split 2 0xa974a471 3 7 (-14002409233223) box27686_2_gram87 box27686_2_gram92
private theorem box27686_2_gram86_checked : box27686_2_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram85_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram86_run box27686_2_gram86_left_eq box27686_2_gram86_right_eq box27686_2_gram87_checked box27686_2_gram92_checked

private def box27686_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram85_right.bind (run row27686Orientation.signs 11 0x75419870974080a35073a041704187a375a3a471a351))).map Grid.toRows)
private def box27686_2_gram95_run0 : Option (Grid 12) := box27686_2_gram95_run0Rows.map Grid.ofRows
private theorem box27686_2_gram95_run0_eq : (box27686_2_gram85_right.bind (run row27686Orientation.signs 11 0x75419870974080a35073a041704187a375a3a471a351)) = box27686_2_gram95_run0 := by decide +kernel

private theorem box27686_2_gram95_run : box27686_2_gram85_right.bind (run row27686Orientation.signs 11 0x75419870974080a35073a041704187a375a3a471a351) = box27686_2_gram95_run0 :=
  box27686_2_gram95_run0_eq

private def box27686_2_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram95_run0 0 0 1 10 (180634374152753) false).map Grid.toRows)
private def box27686_2_gram95_left : Option (Grid 12) := box27686_2_gram95_leftRows.map Grid.ofRows
private theorem box27686_2_gram95_left_eq : splitChild? row27686Orientation.signs box27686_2_gram95_run0 0 0 1 10 (180634374152753) false = box27686_2_gram95_left := by decide +kernel

private def box27686_2_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram95_run0 0 0 1 10 (180634374152753) true).map Grid.toRows)
private def box27686_2_gram95_right : Option (Grid 12) := box27686_2_gram95_rightRows.map Grid.ofRows
private theorem box27686_2_gram95_right_eq : splitChild? row27686Orientation.signs box27686_2_gram95_run0 0 0 1 10 (180634374152753) true = box27686_2_gram95_right := by decide +kernel

private def box27686_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram95_left.bind (run row27686Orientation.signs 3 0xa973a451a051))).map Grid.toRows)
private def box27686_2_gram96_run0 : Option (Grid 12) := box27686_2_gram96_run0Rows.map Grid.ofRows
private theorem box27686_2_gram96_run0_eq : (box27686_2_gram95_left.bind (run row27686Orientation.signs 3 0xa973a451a051)) = box27686_2_gram96_run0 := by decide +kernel

private theorem box27686_2_gram96_run : box27686_2_gram95_left.bind (run row27686Orientation.signs 3 0xa973a451a051) = box27686_2_gram96_run0 :=
  box27686_2_gram96_run0_eq

private def box27686_2_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram96_run0 0 0 1 7 (-180392955255091) false).map Grid.toRows)
private def box27686_2_gram96_left : Option (Grid 12) := box27686_2_gram96_leftRows.map Grid.ofRows
private theorem box27686_2_gram96_left_eq : splitChild? row27686Orientation.signs box27686_2_gram96_run0 0 0 1 7 (-180392955255091) false = box27686_2_gram96_left := by decide +kernel

private def box27686_2_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram96_run0 0 0 1 7 (-180392955255091) true).map Grid.toRows)
private def box27686_2_gram96_right : Option (Grid 12) := box27686_2_gram96_rightRows.map Grid.ofRows
private theorem box27686_2_gram96_right_eq : splitChild? row27686Orientation.signs box27686_2_gram96_run0 0 0 1 7 (-180392955255091) true = box27686_2_gram96_right := by decide +kernel

private def box27686_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram96_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_2_gram97_run0 : Option (Grid 12) := box27686_2_gram97_run0Rows.map Grid.ofRows
private theorem box27686_2_gram97_run0_eq : (box27686_2_gram96_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_2_gram97_run0 := by decide +kernel

private theorem box27686_2_gram97_run : box27686_2_gram96_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_2_gram97_run0 :=
  box27686_2_gram97_run0_eq

def box27686_2_gram97 : Tree 12 := .close 1 0x3071
private theorem box27686_2_gram97_checked : box27686_2_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram96_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram97_run (by decide +kernel)

private def box27686_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram96_right.bind (run row27686Orientation.signs 27 0xb3989840974085a784a780a7879384939073703140319840974084a7437587a37351403175a380a387938493a341a0414375a4715471))).map Grid.toRows)
private def box27686_2_gram98_run0 : Option (Grid 12) := box27686_2_gram98_run0Rows.map Grid.ofRows
private theorem box27686_2_gram98_run0_eq : (box27686_2_gram96_right.bind (run row27686Orientation.signs 27 0xb3989840974085a784a780a7879384939073703140319840974084a7437587a37351403175a380a387938493a341a0414375a4715471)) = box27686_2_gram98_run0 := by decide +kernel

private theorem box27686_2_gram98_run : box27686_2_gram96_right.bind (run row27686Orientation.signs 27 0xb3989840974085a784a780a7879384939073703140319840974084a7437587a37351403175a380a387938493a341a0414375a4715471) = box27686_2_gram98_run0 :=
  box27686_2_gram98_run0_eq

private def box27686_2_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram98_run0 0 0 3 7 (-17781259181930) false).map Grid.toRows)
private def box27686_2_gram98_left : Option (Grid 12) := box27686_2_gram98_leftRows.map Grid.ofRows
private theorem box27686_2_gram98_left_eq : splitChild? row27686Orientation.signs box27686_2_gram98_run0 0 0 3 7 (-17781259181930) false = box27686_2_gram98_left := by decide +kernel

private def box27686_2_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram98_run0 0 0 3 7 (-17781259181930) true).map Grid.toRows)
private def box27686_2_gram98_right : Option (Grid 12) := box27686_2_gram98_rightRows.map Grid.ofRows
private theorem box27686_2_gram98_right_eq : splitChild? row27686Orientation.signs box27686_2_gram98_run0 0 0 3 7 (-17781259181930) true = box27686_2_gram98_right := by decide +kernel

private def box27686_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram98_left.bind (run row27686Orientation.signs 17 0xb1a8ba98b1989174b1939783987391738173a970a940974073a887a3879390737031))).map Grid.toRows)
private def box27686_2_gram99_run0 : Option (Grid 12) := box27686_2_gram99_run0Rows.map Grid.ofRows
private theorem box27686_2_gram99_run0_eq : (box27686_2_gram98_left.bind (run row27686Orientation.signs 17 0xb1a8ba98b1989174b1939783987391738173a970a940974073a887a3879390737031)) = box27686_2_gram99_run0 := by decide +kernel

private theorem box27686_2_gram99_run : box27686_2_gram98_left.bind (run row27686Orientation.signs 17 0xb1a8ba98b1989174b1939783987391738173a970a940974073a887a3879390737031) = box27686_2_gram99_run0 :=
  box27686_2_gram99_run0_eq

def box27686_2_gram99 : Tree 12 := .close 17 0xb1a8ba98b1989174b1939783987391738173a970a940974073a887a3879390737031
private theorem box27686_2_gram99_checked : box27686_2_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram98_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram99_run (by decide +kernel)

private def box27686_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram98_right.bind (run row27686Orientation.signs 7 0xa38787a5a37575a3879385737531))).map Grid.toRows)
private def box27686_2_gram100_run0 : Option (Grid 12) := box27686_2_gram100_run0Rows.map Grid.ofRows
private theorem box27686_2_gram100_run0_eq : (box27686_2_gram98_right.bind (run row27686Orientation.signs 7 0xa38787a5a37575a3879385737531)) = box27686_2_gram100_run0 := by decide +kernel

private theorem box27686_2_gram100_run : box27686_2_gram98_right.bind (run row27686Orientation.signs 7 0xa38787a5a37575a3879385737531) = box27686_2_gram100_run0 :=
  box27686_2_gram100_run0_eq

def box27686_2_gram100 : Tree 12 := .close 7 0xa38787a5a37575a3879385737531
private theorem box27686_2_gram100_checked : box27686_2_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram100_run (by decide +kernel)

def box27686_2_gram98 : Tree 12 := .split 27 0xb3989840974085a784a780a7879384939073703140319840974084a7437587a37351403175a380a387938493a341a0414375a4715471 3 7 (-17781259181930) box27686_2_gram99 box27686_2_gram100
private theorem box27686_2_gram98_checked : box27686_2_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram96_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram98_run box27686_2_gram98_left_eq box27686_2_gram98_right_eq box27686_2_gram99_checked box27686_2_gram100_checked

def box27686_2_gram96 : Tree 12 := .split 3 0xa973a451a051 1 7 (-180392955255091) box27686_2_gram97 box27686_2_gram98
private theorem box27686_2_gram96_checked : box27686_2_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram95_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram96_run box27686_2_gram96_left_eq box27686_2_gram96_right_eq box27686_2_gram97_checked box27686_2_gram98_checked

private def box27686_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram95_right.bind (run row27686Orientation.signs 8 0x41a771a5a175715475a354a1a451a351))).map Grid.toRows)
private def box27686_2_gram101_run0 : Option (Grid 12) := box27686_2_gram101_run0Rows.map Grid.ofRows
private theorem box27686_2_gram101_run0_eq : (box27686_2_gram95_right.bind (run row27686Orientation.signs 8 0x41a771a5a175715475a354a1a451a351)) = box27686_2_gram101_run0 := by decide +kernel

private theorem box27686_2_gram101_run : box27686_2_gram95_right.bind (run row27686Orientation.signs 8 0x41a771a5a175715475a354a1a451a351) = box27686_2_gram101_run0 :=
  box27686_2_gram101_run0_eq

def box27686_2_gram101 : Tree 12 := .close 8 0x41a771a5a175715475a354a1a451a351
private theorem box27686_2_gram101_checked : box27686_2_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram95_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram101_run (by decide +kernel)

def box27686_2_gram95 : Tree 12 := .split 11 0x75419870974080a35073a041704187a375a3a471a351 1 10 (180634374152753) box27686_2_gram96 box27686_2_gram101
private theorem box27686_2_gram95_checked : box27686_2_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram85_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram95_run box27686_2_gram95_left_eq box27686_2_gram95_right_eq box27686_2_gram96_checked box27686_2_gram101_checked

def box27686_2_gram85 : Tree 12 := .split 1 0x9741 1 10 (156926711306594) box27686_2_gram86 box27686_2_gram95
theorem box27686_2_gram85_checked : box27686_2_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram84_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram85_run box27686_2_gram85_left_eq box27686_2_gram85_right_eq box27686_2_gram86_checked box27686_2_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
