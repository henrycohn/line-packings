module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram128_run : box27686_13_gram127_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram127_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram127_left

private def box27686_13_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram127_left 0 0 1 7 (-136710626180801) false).map Grid.toRows)
private def box27686_13_gram128_left : Option (Grid 12) := box27686_13_gram128_leftRows.map Grid.ofRows
private theorem box27686_13_gram128_left_eq : splitChild? row27686Orientation.signs box27686_13_gram127_left 0 0 1 7 (-136710626180801) false = box27686_13_gram128_left := by decide +kernel

private def box27686_13_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram127_left 0 0 1 7 (-136710626180801) true).map Grid.toRows)
private def box27686_13_gram128_right : Option (Grid 12) := box27686_13_gram128_rightRows.map Grid.ofRows
private theorem box27686_13_gram128_right_eq : splitChild? row27686Orientation.signs box27686_13_gram127_left 0 0 1 7 (-136710626180801) true = box27686_13_gram128_right := by decide +kernel

private def box27686_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram128_left.bind (run row27686Orientation.signs 12 0x8091983191739740914090739740a9414031437197417031))).map Grid.toRows)
private def box27686_13_gram129_run0 : Option (Grid 12) := box27686_13_gram129_run0Rows.map Grid.ofRows
private theorem box27686_13_gram129_run0_eq : (box27686_13_gram128_left.bind (run row27686Orientation.signs 12 0x8091983191739740914090739740a9414031437197417031)) = box27686_13_gram129_run0 := by decide +kernel

private theorem box27686_13_gram129_run : box27686_13_gram128_left.bind (run row27686Orientation.signs 12 0x8091983191739740914090739740a9414031437197417031) = box27686_13_gram129_run0 :=
  box27686_13_gram129_run0_eq

private def box27686_13_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram129_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram129_left : Option (Grid 12) := box27686_13_gram129_leftRows.map Grid.ofRows
private theorem box27686_13_gram129_left_eq : splitChild? row27686Orientation.signs box27686_13_gram129_run0 0 0 1 10 (136710626180799) false = box27686_13_gram129_left := by decide +kernel

private def box27686_13_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram129_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram129_right : Option (Grid 12) := box27686_13_gram129_rightRows.map Grid.ofRows
private theorem box27686_13_gram129_right_eq : splitChild? row27686Orientation.signs box27686_13_gram129_run0 0 0 1 10 (136710626180799) true = box27686_13_gram129_right := by decide +kernel

private def box27686_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram129_left.bind (run row27686Orientation.signs 8 0x80a3a983a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_13_gram130_run0 : Option (Grid 12) := box27686_13_gram130_run0Rows.map Grid.ofRows
private theorem box27686_13_gram130_run0_eq : (box27686_13_gram129_left.bind (run row27686Orientation.signs 8 0x80a3a983a051a341a041507375a1a471)) = box27686_13_gram130_run0 := by decide +kernel

private theorem box27686_13_gram130_run : box27686_13_gram129_left.bind (run row27686Orientation.signs 8 0x80a3a983a051a341a041507375a1a471) = box27686_13_gram130_run0 :=
  box27686_13_gram130_run0_eq

private def box27686_13_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram130_run0 0 0 3 7 (-21243586937877) false).map Grid.toRows)
private def box27686_13_gram130_left : Option (Grid 12) := box27686_13_gram130_leftRows.map Grid.ofRows
private theorem box27686_13_gram130_left_eq : splitChild? row27686Orientation.signs box27686_13_gram130_run0 0 0 3 7 (-21243586937877) false = box27686_13_gram130_left := by decide +kernel

private def box27686_13_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram130_run0 0 0 3 7 (-21243586937877) true).map Grid.toRows)
private def box27686_13_gram130_right : Option (Grid 12) := box27686_13_gram130_rightRows.map Grid.ofRows
private theorem box27686_13_gram130_right_eq : splitChild? row27686Orientation.signs box27686_13_gram130_run0 0 0 3 7 (-21243586937877) true = box27686_13_gram130_right := by decide +kernel

private def box27686_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram130_left.bind (run row27686Orientation.signs 32 0xa097a094a9839073a3417031a490987073a887a380a38793a983a08390738091a341a4909870a940974087a380a3a98391738091a341a0419831403197409173907343717031))).map Grid.toRows)
private def box27686_13_gram131_run0 : Option (Grid 12) := box27686_13_gram131_run0Rows.map Grid.ofRows
private theorem box27686_13_gram131_run0_eq : (box27686_13_gram130_left.bind (run row27686Orientation.signs 32 0xa097a094a9839073a3417031a490987073a887a380a38793a983a08390738091a341a4909870a940974087a380a3a98391738091a341a0419831403197409173907343717031)) = box27686_13_gram131_run0 := by decide +kernel

private def box27686_13_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram131_run0.bind (run row27686Orientation.signs 3 0xa097a094a983))).map Grid.toRows)
private def box27686_13_gram131_run32 : Option (Grid 12) := box27686_13_gram131_run32Rows.map Grid.ofRows
private theorem box27686_13_gram131_run32_eq : (box27686_13_gram131_run0.bind (run row27686Orientation.signs 3 0xa097a094a983)) = box27686_13_gram131_run32 := by decide +kernel

private theorem box27686_13_gram131_run : box27686_13_gram130_left.bind (run row27686Orientation.signs 35 0xa097a094a9839073a3417031a490987073a887a380a38793a983a08390738091a341a4909870a940974087a380a3a98391738091a341a0419831403197409173907343717031) = box27686_13_gram131_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa097a094a9839073a3417031a490987073a887a380a38793a983a08390738091a341a4909870a940974087a380a3a98391738091a341a0419831403197409173907343717031 box27686_13_gram131_run0_eq (box27686_13_gram131_run32_eq)

def box27686_13_gram131 : Tree 12 := .close 35 0xa097a094a9839073a3417031a490987073a887a380a38793a983a08390738091a341a4909870a940974087a380a3a98391738091a341a0419831403197409173907343717031
private theorem box27686_13_gram131_checked : box27686_13_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram131_run (by decide +kernel)

private def box27686_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram130_right.bind (run row27686Orientation.signs 32 0xa08780a470a4a09487a38793a9838073a3417031a490984073a884a7a09787a380a387938493a983a341a490987087a380a38793a9838091a341a490987087a380a38793a983917390738091a341a4909870a940974087a3917390737031))).map Grid.toRows)
private def box27686_13_gram132_run0 : Option (Grid 12) := box27686_13_gram132_run0Rows.map Grid.ofRows
private theorem box27686_13_gram132_run0_eq : (box27686_13_gram130_right.bind (run row27686Orientation.signs 32 0xa08780a470a4a09487a38793a9838073a3417031a490984073a884a7a09787a380a387938493a983a341a490987087a380a38793a9838091a341a490987087a380a38793a983917390738091a341a4909870a940974087a3917390737031)) = box27686_13_gram132_run0 := by decide +kernel

private def box27686_13_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram132_run0.bind (run row27686Orientation.signs 15 0xa08780a470a4a09487a38793a9838073a3417031a490984073a884a7a097))).map Grid.toRows)
private def box27686_13_gram132_run32 : Option (Grid 12) := box27686_13_gram132_run32Rows.map Grid.ofRows
private theorem box27686_13_gram132_run32_eq : (box27686_13_gram132_run0.bind (run row27686Orientation.signs 15 0xa08780a470a4a09487a38793a9838073a3417031a490984073a884a7a097)) = box27686_13_gram132_run32 := by decide +kernel

private theorem box27686_13_gram132_run : box27686_13_gram130_right.bind (run row27686Orientation.signs 47 0xa08780a470a4a09487a38793a9838073a3417031a490984073a884a7a09787a380a387938493a983a341a490987087a380a38793a9838091a341a490987087a380a38793a983917390738091a341a4909870a940974087a3917390737031) = box27686_13_gram132_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa08780a470a4a09487a38793a9838073a3417031a490984073a884a7a09787a380a387938493a983a341a490987087a380a38793a9838091a341a490987087a380a38793a983917390738091a341a4909870a940974087a3917390737031 box27686_13_gram132_run0_eq (box27686_13_gram132_run32_eq)

def box27686_13_gram132 : Tree 12 := .close 47 0xa08780a470a4a09487a38793a9838073a3417031a490984073a884a7a09787a380a387938493a983a341a490987087a380a38793a9838091a341a490987087a380a38793a983917390738091a341a4909870a940974087a3917390737031
private theorem box27686_13_gram132_checked : box27686_13_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram130_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram132_run (by decide +kernel)

def box27686_13_gram130 : Tree 12 := .split 8 0x80a3a983a051a341a041507375a1a471 3 7 (-21243586937877) box27686_13_gram131 box27686_13_gram132
private theorem box27686_13_gram130_checked : box27686_13_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram129_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram130_run box27686_13_gram130_left_eq box27686_13_gram130_right_eq box27686_13_gram131_checked box27686_13_gram132_checked

private def box27686_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram129_right.bind (run row27686Orientation.signs 6 0x80a3a051a341a04175a1a471))).map Grid.toRows)
private def box27686_13_gram133_run0 : Option (Grid 12) := box27686_13_gram133_run0Rows.map Grid.ofRows
private theorem box27686_13_gram133_run0_eq : (box27686_13_gram129_right.bind (run row27686Orientation.signs 6 0x80a3a051a341a04175a1a471)) = box27686_13_gram133_run0 := by decide +kernel

private theorem box27686_13_gram133_run : box27686_13_gram129_right.bind (run row27686Orientation.signs 6 0x80a3a051a341a04175a1a471) = box27686_13_gram133_run0 :=
  box27686_13_gram133_run0_eq

private def box27686_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram133_run0 0 0 3 7 (-21243586937877) false).map Grid.toRows)
private def box27686_13_gram133_left : Option (Grid 12) := box27686_13_gram133_leftRows.map Grid.ofRows
private theorem box27686_13_gram133_left_eq : splitChild? row27686Orientation.signs box27686_13_gram133_run0 0 0 3 7 (-21243586937877) false = box27686_13_gram133_left := by decide +kernel

private def box27686_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram133_run0 0 0 3 7 (-21243586937877) true).map Grid.toRows)
private def box27686_13_gram133_right : Option (Grid 12) := box27686_13_gram133_rightRows.map Grid.ofRows
private theorem box27686_13_gram133_right_eq : splitChild? row27686Orientation.signs box27686_13_gram133_run0 0 0 3 7 (-21243586937877) true = box27686_13_gram133_right := by decide +kernel

private def box27686_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram133_left.bind (run row27686Orientation.signs 32 0x71a9a9b8ba81b198b19398738173b39887a398739870a38787a3a38787a3a38787939870a940974087a380a38793917390738091a341a041403197409810917343717031))).map Grid.toRows)
private def box27686_13_gram134_run0 : Option (Grid 12) := box27686_13_gram134_run0Rows.map Grid.ofRows
private theorem box27686_13_gram134_run0_eq : (box27686_13_gram133_left.bind (run row27686Orientation.signs 32 0x71a9a9b8ba81b198b19398738173b39887a398739870a38787a3a38787a3a38787939870a940974087a380a38793917390738091a341a041403197409810917343717031)) = box27686_13_gram134_run0 := by decide +kernel

private def box27686_13_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram134_run0.bind (run row27686Orientation.signs 2 0x71a9a9b8))).map Grid.toRows)
private def box27686_13_gram134_run32 : Option (Grid 12) := box27686_13_gram134_run32Rows.map Grid.ofRows
private theorem box27686_13_gram134_run32_eq : (box27686_13_gram134_run0.bind (run row27686Orientation.signs 2 0x71a9a9b8)) = box27686_13_gram134_run32 := by decide +kernel

private theorem box27686_13_gram134_run : box27686_13_gram133_left.bind (run row27686Orientation.signs 34 0x71a9a9b8ba81b198b19398738173b39887a398739870a38787a3a38787a3a38787939870a940974087a380a38793917390738091a341a041403197409810917343717031) = box27686_13_gram134_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x71a9a9b8ba81b198b19398738173b39887a398739870a38787a3a38787a3a38787939870a940974087a380a38793917390738091a341a041403197409810917343717031 box27686_13_gram134_run0_eq (box27686_13_gram134_run32_eq)

def box27686_13_gram134 : Tree 12 := .close 34 0x71a9a9b8ba81b198b19398738173b39887a398739870a38787a3a38787a3a38787939870a940974087a380a38793917390738091a341a041403197409810917343717031
private theorem box27686_13_gram134_checked : box27686_13_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram133_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram134_run (by decide +kernel)

private def box27686_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram133_right.bind (run row27686Orientation.signs 9 0x8793849390739870974087a3907350737031))).map Grid.toRows)
private def box27686_13_gram135_run0 : Option (Grid 12) := box27686_13_gram135_run0Rows.map Grid.ofRows
private theorem box27686_13_gram135_run0_eq : (box27686_13_gram133_right.bind (run row27686Orientation.signs 9 0x8793849390739870974087a3907350737031)) = box27686_13_gram135_run0 := by decide +kernel

private theorem box27686_13_gram135_run : box27686_13_gram133_right.bind (run row27686Orientation.signs 9 0x8793849390739870974087a3907350737031) = box27686_13_gram135_run0 :=
  box27686_13_gram135_run0_eq

private def box27686_13_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram135_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram135_left : Option (Grid 12) := box27686_13_gram135_leftRows.map Grid.ofRows
private theorem box27686_13_gram135_left_eq : splitChild? row27686Orientation.signs box27686_13_gram135_run0 0 0 1 10 (148321177565173) false = box27686_13_gram135_left := by decide +kernel

private def box27686_13_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram135_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram135_right : Option (Grid 12) := box27686_13_gram135_rightRows.map Grid.ofRows
private theorem box27686_13_gram135_right_eq : splitChild? row27686Orientation.signs box27686_13_gram135_run0 0 0 1 10 (148321177565173) true = box27686_13_gram135_right := by decide +kernel

private def box27686_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram135_left.bind (run row27686Orientation.signs 24 0x73a8a341a490a983a341a490a38787a38793a9839870a38787a380a38793a341a041987080a787a380a3a471a051a341))).map Grid.toRows)
private def box27686_13_gram136_run0 : Option (Grid 12) := box27686_13_gram136_run0Rows.map Grid.ofRows
private theorem box27686_13_gram136_run0_eq : (box27686_13_gram135_left.bind (run row27686Orientation.signs 24 0x73a8a341a490a983a341a490a38787a38793a9839870a38787a380a38793a341a041987080a787a380a3a471a051a341)) = box27686_13_gram136_run0 := by decide +kernel

private theorem box27686_13_gram136_run : box27686_13_gram135_left.bind (run row27686Orientation.signs 24 0x73a8a341a490a983a341a490a38787a38793a9839870a38787a380a38793a341a041987080a787a380a3a471a051a341) = box27686_13_gram136_run0 :=
  box27686_13_gram136_run0_eq

def box27686_13_gram136 : Tree 12 := .close 24 0x73a8a341a490a983a341a490a38787a38793a9839870a38787a380a38793a341a041987080a787a380a3a471a051a341
private theorem box27686_13_gram136_checked : box27686_13_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram135_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram136_run (by decide +kernel)

private def box27686_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram135_right.bind (run row27686Orientation.signs 23 0x40a9a9b89873ba81b19887a3b1939873b398a38787a387939873a341a041a940984084a787a3a471a451a351a051))).map Grid.toRows)
private def box27686_13_gram137_run0 : Option (Grid 12) := box27686_13_gram137_run0Rows.map Grid.ofRows
private theorem box27686_13_gram137_run0_eq : (box27686_13_gram135_right.bind (run row27686Orientation.signs 23 0x40a9a9b89873ba81b19887a3b1939873b398a38787a387939873a341a041a940984084a787a3a471a451a351a051)) = box27686_13_gram137_run0 := by decide +kernel

private theorem box27686_13_gram137_run : box27686_13_gram135_right.bind (run row27686Orientation.signs 23 0x40a9a9b89873ba81b19887a3b1939873b398a38787a387939873a341a041a940984084a787a3a471a451a351a051) = box27686_13_gram137_run0 :=
  box27686_13_gram137_run0_eq

def box27686_13_gram137 : Tree 12 := .close 23 0x40a9a9b89873ba81b19887a3b1939873b398a38787a387939873a341a041a940984084a787a3a471a451a351a051
private theorem box27686_13_gram137_checked : box27686_13_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram137_run (by decide +kernel)

def box27686_13_gram135 : Tree 12 := .split 9 0x8793849390739870974087a3907350737031 1 10 (148321177565173) box27686_13_gram136 box27686_13_gram137
private theorem box27686_13_gram135_checked : box27686_13_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram133_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram135_run box27686_13_gram135_left_eq box27686_13_gram135_right_eq box27686_13_gram136_checked box27686_13_gram137_checked

def box27686_13_gram133 : Tree 12 := .split 6 0x80a3a051a341a04175a1a471 3 7 (-21243586937877) box27686_13_gram134 box27686_13_gram135
private theorem box27686_13_gram133_checked : box27686_13_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram129_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram133_run box27686_13_gram133_left_eq box27686_13_gram133_right_eq box27686_13_gram134_checked box27686_13_gram135_checked

def box27686_13_gram129 : Tree 12 := .split 12 0x8091983191739740914090739740a9414031437197417031 1 10 (136710626180799) box27686_13_gram130 box27686_13_gram133
private theorem box27686_13_gram129_checked : box27686_13_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram128_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram129_run box27686_13_gram129_left_eq box27686_13_gram129_right_eq box27686_13_gram130_checked box27686_13_gram133_checked

private def box27686_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram128_right.bind (run row27686Orientation.signs 8 0x97409140a94197414031914343717031))).map Grid.toRows)
private def box27686_13_gram138_run0 : Option (Grid 12) := box27686_13_gram138_run0Rows.map Grid.ofRows
private theorem box27686_13_gram138_run0_eq : (box27686_13_gram128_right.bind (run row27686Orientation.signs 8 0x97409140a94197414031914343717031)) = box27686_13_gram138_run0 := by decide +kernel

private theorem box27686_13_gram138_run : box27686_13_gram128_right.bind (run row27686Orientation.signs 8 0x97409140a94197414031914343717031) = box27686_13_gram138_run0 :=
  box27686_13_gram138_run0_eq

private def box27686_13_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram138_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram138_left : Option (Grid 12) := box27686_13_gram138_leftRows.map Grid.ofRows
private theorem box27686_13_gram138_left_eq : splitChild? row27686Orientation.signs box27686_13_gram138_run0 0 0 1 10 (136710626180799) false = box27686_13_gram138_left := by decide +kernel

private def box27686_13_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram138_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram138_right : Option (Grid 12) := box27686_13_gram138_rightRows.map Grid.ofRows
private theorem box27686_13_gram138_right_eq : splitChild? row27686Orientation.signs box27686_13_gram138_run0 0 0 1 10 (136710626180799) true = box27686_13_gram138_right := by decide +kernel

private def box27686_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram138_left.bind (run row27686Orientation.signs 3 0xa341a041a471))).map Grid.toRows)
private def box27686_13_gram139_run0 : Option (Grid 12) := box27686_13_gram139_run0Rows.map Grid.ofRows
private theorem box27686_13_gram139_run0_eq : (box27686_13_gram138_left.bind (run row27686Orientation.signs 3 0xa341a041a471)) = box27686_13_gram139_run0 := by decide +kernel

private theorem box27686_13_gram139_run : box27686_13_gram138_left.bind (run row27686Orientation.signs 3 0xa341a041a471) = box27686_13_gram139_run0 :=
  box27686_13_gram139_run0_eq

private def box27686_13_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram139_run0 0 0 3 7 (-21243586937877) false).map Grid.toRows)
private def box27686_13_gram139_left : Option (Grid 12) := box27686_13_gram139_leftRows.map Grid.ofRows
private theorem box27686_13_gram139_left_eq : splitChild? row27686Orientation.signs box27686_13_gram139_run0 0 0 3 7 (-21243586937877) false = box27686_13_gram139_left := by decide +kernel

private def box27686_13_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram139_run0 0 0 3 7 (-21243586937877) true).map Grid.toRows)
private def box27686_13_gram139_right : Option (Grid 12) := box27686_13_gram139_rightRows.map Grid.ofRows
private theorem box27686_13_gram139_right_eq : splitChild? row27686Orientation.signs box27686_13_gram139_run0 0 0 3 7 (-21243586937877) true = box27686_13_gram139_right := by decide +kernel

private def box27686_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram139_left.bind (run row27686Orientation.signs 27 0x73a88793a37173a88793984073a88793849398409740849380919871847180a3879391739871a04184314031974087a3a37143717031))).map Grid.toRows)
private def box27686_13_gram140_run0 : Option (Grid 12) := box27686_13_gram140_run0Rows.map Grid.ofRows
private theorem box27686_13_gram140_run0_eq : (box27686_13_gram139_left.bind (run row27686Orientation.signs 27 0x73a88793a37173a88793984073a88793849398409740849380919871847180a3879391739871a04184314031974087a3a37143717031)) = box27686_13_gram140_run0 := by decide +kernel

private theorem box27686_13_gram140_run : box27686_13_gram139_left.bind (run row27686Orientation.signs 27 0x73a88793a37173a88793984073a88793849398409740849380919871847180a3879391739871a04184314031974087a3a37143717031) = box27686_13_gram140_run0 :=
  box27686_13_gram140_run0_eq

def box27686_13_gram140 : Tree 12 := .close 27 0x73a88793a37173a88793984073a88793849398409740849380919871847180a3879391739871a04184314031974087a3a37143717031
private theorem box27686_13_gram140_checked : box27686_13_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram139_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram140_run (by decide +kernel)

private def box27686_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram139_right.bind (run row27686Orientation.signs 9 0x8793917398719740914087a39073a3717031))).map Grid.toRows)
private def box27686_13_gram141_run0 : Option (Grid 12) := box27686_13_gram141_run0Rows.map Grid.ofRows
private theorem box27686_13_gram141_run0_eq : (box27686_13_gram139_right.bind (run row27686Orientation.signs 9 0x8793917398719740914087a39073a3717031)) = box27686_13_gram141_run0 := by decide +kernel

private theorem box27686_13_gram141_run : box27686_13_gram139_right.bind (run row27686Orientation.signs 9 0x8793917398719740914087a39073a3717031) = box27686_13_gram141_run0 :=
  box27686_13_gram141_run0_eq

private def box27686_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram141_run0 0 0 1 7 (-125100074796427) false).map Grid.toRows)
private def box27686_13_gram141_left : Option (Grid 12) := box27686_13_gram141_leftRows.map Grid.ofRows
private theorem box27686_13_gram141_left_eq : splitChild? row27686Orientation.signs box27686_13_gram141_run0 0 0 1 7 (-125100074796427) false = box27686_13_gram141_left := by decide +kernel

private def box27686_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram141_run0 0 0 1 7 (-125100074796427) true).map Grid.toRows)
private def box27686_13_gram141_right : Option (Grid 12) := box27686_13_gram141_rightRows.map Grid.ofRows
private theorem box27686_13_gram141_right_eq : splitChild? row27686Orientation.signs box27686_13_gram141_run0 0 0 1 7 (-125100074796427) true = box27686_13_gram141_right := by decide +kernel

private def box27686_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram141_left.bind (run row27686Orientation.signs 13 0xa083a37080a7a0948793a983a083907380739871a471a3717031))).map Grid.toRows)
private def box27686_13_gram142_run0 : Option (Grid 12) := box27686_13_gram142_run0Rows.map Grid.ofRows
private theorem box27686_13_gram142_run0_eq : (box27686_13_gram141_left.bind (run row27686Orientation.signs 13 0xa083a37080a7a0948793a983a083907380739871a471a3717031)) = box27686_13_gram142_run0 := by decide +kernel

private theorem box27686_13_gram142_run : box27686_13_gram141_left.bind (run row27686Orientation.signs 13 0xa083a37080a7a0948793a983a083907380739871a471a3717031) = box27686_13_gram142_run0 :=
  box27686_13_gram142_run0_eq

def box27686_13_gram142 : Tree 12 := .close 13 0xa083a37080a7a0948793a983a083907380739871a471a3717031
private theorem box27686_13_gram142_checked : box27686_13_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram141_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram142_run (by decide +kernel)

private def box27686_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram141_right.bind (run row27686Orientation.signs 18 0xa083a07380737031a37073a880a7a387a09487a38793a983a07390739871a471a3717031))).map Grid.toRows)
private def box27686_13_gram143_run0 : Option (Grid 12) := box27686_13_gram143_run0Rows.map Grid.ofRows
private theorem box27686_13_gram143_run0_eq : (box27686_13_gram141_right.bind (run row27686Orientation.signs 18 0xa083a07380737031a37073a880a7a387a09487a38793a983a07390739871a471a3717031)) = box27686_13_gram143_run0 := by decide +kernel

private theorem box27686_13_gram143_run : box27686_13_gram141_right.bind (run row27686Orientation.signs 18 0xa083a07380737031a37073a880a7a387a09487a38793a983a07390739871a471a3717031) = box27686_13_gram143_run0 :=
  box27686_13_gram143_run0_eq

def box27686_13_gram143 : Tree 12 := .close 18 0xa083a07380737031a37073a880a7a387a09487a38793a983a07390739871a471a3717031
private theorem box27686_13_gram143_checked : box27686_13_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram141_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram143_run (by decide +kernel)

def box27686_13_gram141 : Tree 12 := .split 9 0x8793917398719740914087a39073a3717031 1 7 (-125100074796427) box27686_13_gram142 box27686_13_gram143
private theorem box27686_13_gram141_checked : box27686_13_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram139_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram141_run box27686_13_gram141_left_eq box27686_13_gram141_right_eq box27686_13_gram142_checked box27686_13_gram143_checked

def box27686_13_gram139 : Tree 12 := .split 3 0xa341a041a471 3 7 (-21243586937877) box27686_13_gram140 box27686_13_gram141
private theorem box27686_13_gram139_checked : box27686_13_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram138_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram139_run box27686_13_gram139_left_eq box27686_13_gram139_right_eq box27686_13_gram140_checked box27686_13_gram141_checked

private def box27686_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram138_right.bind (run row27686Orientation.signs 11 0x84a78793987187a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_13_gram144_run0 : Option (Grid 12) := box27686_13_gram144_run0Rows.map Grid.ofRows
private theorem box27686_13_gram144_run0_eq : (box27686_13_gram138_right.bind (run row27686Orientation.signs 11 0x84a78793987187a380a3a051a341a041504154a1a471)) = box27686_13_gram144_run0 := by decide +kernel

private theorem box27686_13_gram144_run : box27686_13_gram138_right.bind (run row27686Orientation.signs 11 0x84a78793987187a380a3a051a341a041504154a1a471) = box27686_13_gram144_run0 :=
  box27686_13_gram144_run0_eq

private def box27686_13_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram144_run0 0 0 3 7 (-21243586937877) false).map Grid.toRows)
private def box27686_13_gram144_left : Option (Grid 12) := box27686_13_gram144_leftRows.map Grid.ofRows
private theorem box27686_13_gram144_left_eq : splitChild? row27686Orientation.signs box27686_13_gram144_run0 0 0 3 7 (-21243586937877) false = box27686_13_gram144_left := by decide +kernel

private def box27686_13_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram144_run0 0 0 3 7 (-21243586937877) true).map Grid.toRows)
private def box27686_13_gram144_right : Option (Grid 12) := box27686_13_gram144_rightRows.map Grid.ofRows
private theorem box27686_13_gram144_right_eq : splitChild? row27686Orientation.signs box27686_13_gram144_run0 0 0 3 7 (-21243586937877) true = box27686_13_gram144_right := by decide +kernel

private def box27686_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram144_left.bind (run row27686Orientation.signs 20 0x98409740914080a38793849380918471a0414031984084a787a38793849391738073a37143717031))).map Grid.toRows)
private def box27686_13_gram145_run0 : Option (Grid 12) := box27686_13_gram145_run0Rows.map Grid.ofRows
private theorem box27686_13_gram145_run0_eq : (box27686_13_gram144_left.bind (run row27686Orientation.signs 20 0x98409740914080a38793849380918471a0414031984084a787a38793849391738073a37143717031)) = box27686_13_gram145_run0 := by decide +kernel

private theorem box27686_13_gram145_run : box27686_13_gram144_left.bind (run row27686Orientation.signs 20 0x98409740914080a38793849380918471a0414031984084a787a38793849391738073a37143717031) = box27686_13_gram145_run0 :=
  box27686_13_gram145_run0_eq

private def box27686_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram145_run0 0 0 1 7 (-125100074796427) false).map Grid.toRows)
private def box27686_13_gram145_left : Option (Grid 12) := box27686_13_gram145_leftRows.map Grid.ofRows
private theorem box27686_13_gram145_left_eq : splitChild? row27686Orientation.signs box27686_13_gram145_run0 0 0 1 7 (-125100074796427) false = box27686_13_gram145_left := by decide +kernel

private def box27686_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram145_run0 0 0 1 7 (-125100074796427) true).map Grid.toRows)
private def box27686_13_gram145_right : Option (Grid 12) := box27686_13_gram145_rightRows.map Grid.ofRows
private theorem box27686_13_gram145_right_eq : splitChild? row27686Orientation.signs box27686_13_gram145_run0 0 0 1 7 (-125100074796427) true = box27686_13_gram145_right := by decide +kernel

private def box27686_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram145_left.bind (run row27686Orientation.signs 12 0x71a9a9b8ba81b198b193b39898739173974087a3a3717031))).map Grid.toRows)
private def box27686_13_gram146_run0 : Option (Grid 12) := box27686_13_gram146_run0Rows.map Grid.ofRows
private theorem box27686_13_gram146_run0_eq : (box27686_13_gram145_left.bind (run row27686Orientation.signs 12 0x71a9a9b8ba81b198b193b39898739173974087a3a3717031)) = box27686_13_gram146_run0 := by decide +kernel

private theorem box27686_13_gram146_run : box27686_13_gram145_left.bind (run row27686Orientation.signs 12 0x71a9a9b8ba81b198b193b39898739173974087a3a3717031) = box27686_13_gram146_run0 :=
  box27686_13_gram146_run0_eq

def box27686_13_gram146 : Tree 12 := .close 12 0x71a9a9b8ba81b198b193b39898739173974087a3a3717031
private theorem box27686_13_gram146_checked : box27686_13_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram145_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram146_run (by decide +kernel)

private def box27686_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram145_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375b794b573ba81b7815371973197409140b398b19875a38793b1939083a973987391738173807380914031a9409740b7a8b39887a387939873917375a1a3714371734197317031))).map Grid.toRows)
private def box27686_13_gram147_run0 : Option (Grid 12) := box27686_13_gram147_run0Rows.map Grid.ofRows
private theorem box27686_13_gram147_run0_eq : (box27686_13_gram145_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375b794b573ba81b7815371973197409140b398b19875a38793b1939083a973987391738173807380914031a9409740b7a8b39887a387939873917375a1a3714371734197317031)) = box27686_13_gram147_run0 := by decide +kernel

private def box27686_13_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram147_run0.bind (run row27686Orientation.signs 9 0xb793b753b3a9a9b8b7a8b375b794b573ba81))).map Grid.toRows)
private def box27686_13_gram147_run32 : Option (Grid 12) := box27686_13_gram147_run32Rows.map Grid.ofRows
private theorem box27686_13_gram147_run32_eq : (box27686_13_gram147_run0.bind (run row27686Orientation.signs 9 0xb793b753b3a9a9b8b7a8b375b794b573ba81)) = box27686_13_gram147_run32 := by decide +kernel

private theorem box27686_13_gram147_run : box27686_13_gram145_right.bind (run row27686Orientation.signs 41 0xb793b753b3a9a9b8b7a8b375b794b573ba81b7815371973197409140b398b19875a38793b1939083a973987391738173807380914031a9409740b7a8b39887a387939873917375a1a3714371734197317031) = box27686_13_gram147_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb793b753b3a9a9b8b7a8b375b794b573ba81b7815371973197409140b398b19875a38793b1939083a973987391738173807380914031a9409740b7a8b39887a387939873917375a1a3714371734197317031 box27686_13_gram147_run0_eq (box27686_13_gram147_run32_eq)

def box27686_13_gram147 : Tree 12 := .close 41 0xb793b753b3a9a9b8b7a8b375b794b573ba81b7815371973197409140b398b19875a38793b1939083a973987391738173807380914031a9409740b7a8b39887a387939873917375a1a3714371734197317031
private theorem box27686_13_gram147_checked : box27686_13_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram145_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram147_run (by decide +kernel)

def box27686_13_gram145 : Tree 12 := .split 20 0x98409740914080a38793849380918471a0414031984084a787a38793849391738073a37143717031 1 7 (-125100074796427) box27686_13_gram146 box27686_13_gram147
private theorem box27686_13_gram145_checked : box27686_13_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram144_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram145_run box27686_13_gram145_left_eq box27686_13_gram145_right_eq box27686_13_gram146_checked box27686_13_gram147_checked

private def box27686_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram144_right.bind (run row27686Orientation.signs 9 0x8793984090738091974087a3849391737031))).map Grid.toRows)
private def box27686_13_gram148_run0 : Option (Grid 12) := box27686_13_gram148_run0Rows.map Grid.ofRows
private theorem box27686_13_gram148_run0_eq : (box27686_13_gram144_right.bind (run row27686Orientation.signs 9 0x8793984090738091974087a3849391737031)) = box27686_13_gram148_run0 := by decide +kernel

private theorem box27686_13_gram148_run : box27686_13_gram144_right.bind (run row27686Orientation.signs 9 0x8793984090738091974087a3849391737031) = box27686_13_gram148_run0 :=
  box27686_13_gram148_run0_eq

private def box27686_13_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram148_run0 0 0 1 7 (-125100074796427) false).map Grid.toRows)
private def box27686_13_gram148_left : Option (Grid 12) := box27686_13_gram148_leftRows.map Grid.ofRows
private theorem box27686_13_gram148_left_eq : splitChild? row27686Orientation.signs box27686_13_gram148_run0 0 0 1 7 (-125100074796427) false = box27686_13_gram148_left := by decide +kernel

private def box27686_13_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram148_run0 0 0 1 7 (-125100074796427) true).map Grid.toRows)
private def box27686_13_gram148_right : Option (Grid 12) := box27686_13_gram148_rightRows.map Grid.ofRows
private theorem box27686_13_gram148_right_eq : splitChild? row27686Orientation.signs box27686_13_gram148_run0 0 0 1 7 (-125100074796427) true = box27686_13_gram148_right := by decide +kernel

private def box27686_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram148_left.bind (run row27686Orientation.signs 32 0xb265527475b3b783b573b273b753b781b3a9a9b8b7a8ba81a940b198b1935273917381739073b398879398735471a041403132709840974087a375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_13_gram149_run0 : Option (Grid 12) := box27686_13_gram149_run0Rows.map Grid.ofRows
private theorem box27686_13_gram149_run0_eq : (box27686_13_gram148_left.bind (run row27686Orientation.signs 32 0xb265527475b3b783b573b273b753b781b3a9a9b8b7a8ba81a940b198b1935273917381739073b398879398735471a041403132709840974087a375a1a4718471a37143717031)) = box27686_13_gram149_run0 := by decide +kernel

private def box27686_13_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram149_run0.bind (run row27686Orientation.signs 3 0xb265527475b3))).map Grid.toRows)
private def box27686_13_gram149_run32 : Option (Grid 12) := box27686_13_gram149_run32Rows.map Grid.ofRows
private theorem box27686_13_gram149_run32_eq : (box27686_13_gram149_run0.bind (run row27686Orientation.signs 3 0xb265527475b3)) = box27686_13_gram149_run32 := by decide +kernel

private theorem box27686_13_gram149_run : box27686_13_gram148_left.bind (run row27686Orientation.signs 35 0xb265527475b3b783b573b273b753b781b3a9a9b8b7a8ba81a940b198b1935273917381739073b398879398735471a041403132709840974087a375a1a4718471a37143717031) = box27686_13_gram149_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb265527475b3b783b573b273b753b781b3a9a9b8b7a8ba81a940b198b1935273917381739073b398879398735471a041403132709840974087a375a1a4718471a37143717031 box27686_13_gram149_run0_eq (box27686_13_gram149_run32_eq)

def box27686_13_gram149 : Tree 12 := .close 35 0xb265527475b3b783b573b273b753b781b3a9a9b8b7a8ba81a940b198b1935273917381739073b398879398735471a041403132709840974087a375a1a4718471a37143717031
private theorem box27686_13_gram149_checked : box27686_13_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram148_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram149_run (by decide +kernel)

private def box27686_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram148_right.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b19352739173b39898733270a9409840974087a375a1a4718471a3717031))).map Grid.toRows)
private def box27686_13_gram150_run0 : Option (Grid 12) := box27686_13_gram150_run0Rows.map Grid.ofRows
private theorem box27686_13_gram150_run0_eq : (box27686_13_gram148_right.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b19352739173b39898733270a9409840974087a375a1a4718471a3717031)) = box27686_13_gram150_run0 := by decide +kernel

private theorem box27686_13_gram150_run : box27686_13_gram148_right.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b19352739173b39898733270a9409840974087a375a1a4718471a3717031) = box27686_13_gram150_run0 :=
  box27686_13_gram150_run0_eq

def box27686_13_gram150 : Tree 12 := .close 26 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b19352739173b39898733270a9409840974087a375a1a4718471a3717031
private theorem box27686_13_gram150_checked : box27686_13_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram148_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram150_run (by decide +kernel)

def box27686_13_gram148 : Tree 12 := .split 9 0x8793984090738091974087a3849391737031 1 7 (-125100074796427) box27686_13_gram149 box27686_13_gram150
private theorem box27686_13_gram148_checked : box27686_13_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram144_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram148_run box27686_13_gram148_left_eq box27686_13_gram148_right_eq box27686_13_gram149_checked box27686_13_gram150_checked

def box27686_13_gram144 : Tree 12 := .split 11 0x84a78793987187a380a3a051a341a041504154a1a471 3 7 (-21243586937877) box27686_13_gram145 box27686_13_gram148
private theorem box27686_13_gram144_checked : box27686_13_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram138_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram144_run box27686_13_gram144_left_eq box27686_13_gram144_right_eq box27686_13_gram145_checked box27686_13_gram148_checked

def box27686_13_gram138 : Tree 12 := .split 8 0x97409140a94197414031914343717031 1 10 (136710626180799) box27686_13_gram139 box27686_13_gram144
private theorem box27686_13_gram138_checked : box27686_13_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram128_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram138_run box27686_13_gram138_left_eq box27686_13_gram138_right_eq box27686_13_gram139_checked box27686_13_gram144_checked

def box27686_13_gram128 : Tree 12 := .split 0 0x0 1 7 (-136710626180801) box27686_13_gram129 box27686_13_gram138
theorem box27686_13_gram128_checked : box27686_13_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram127_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram128_run box27686_13_gram128_left_eq box27686_13_gram128_right_eq box27686_13_gram129_checked box27686_13_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
