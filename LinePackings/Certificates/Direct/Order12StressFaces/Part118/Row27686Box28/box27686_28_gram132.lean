module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram124_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_28_gram132_run0 : Option (Grid 12) := box27686_28_gram132_run0Rows.map Grid.ofRows
private theorem box27686_28_gram132_run0_eq : (box27686_28_gram124_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_28_gram132_run0 := by decide +kernel

private theorem box27686_28_gram132_run : box27686_28_gram124_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_28_gram132_run0 :=
  box27686_28_gram132_run0_eq

private def box27686_28_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram132_run0 0 0 3 7 (-49615230648674) false).map Grid.toRows)
private def box27686_28_gram132_left : Option (Grid 12) := box27686_28_gram132_leftRows.map Grid.ofRows
private theorem box27686_28_gram132_left_eq : splitChild? row27686Orientation.signs box27686_28_gram132_run0 0 0 3 7 (-49615230648674) false = box27686_28_gram132_left := by decide +kernel

private def box27686_28_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram132_run0 0 0 3 7 (-49615230648674) true).map Grid.toRows)
private def box27686_28_gram132_right : Option (Grid 12) := box27686_28_gram132_rightRows.map Grid.ofRows
private theorem box27686_28_gram132_right_eq : splitChild? row27686Orientation.signs box27686_28_gram132_run0 0 0 3 7 (-49615230648674) true = box27686_28_gram132_right := by decide +kernel

private def box27686_28_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram132_left.bind (run row27686Orientation.signs 9 0x4173714343717341714343717341437575a3))).map Grid.toRows)
private def box27686_28_gram133_run0 : Option (Grid 12) := box27686_28_gram133_run0Rows.map Grid.ofRows
private theorem box27686_28_gram133_run0_eq : (box27686_28_gram132_left.bind (run row27686Orientation.signs 9 0x4173714343717341714343717341437575a3)) = box27686_28_gram133_run0 := by decide +kernel

private theorem box27686_28_gram133_run : box27686_28_gram132_left.bind (run row27686Orientation.signs 9 0x4173714343717341714343717341437575a3) = box27686_28_gram133_run0 :=
  box27686_28_gram133_run0_eq

def box27686_28_gram133 : Tree 12 := .close 9 0x4173714343717341714343717341437575a3
private theorem box27686_28_gram133_checked : box27686_28_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram132_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram133_run (by decide +kernel)

private def box27686_28_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram132_right.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_28_gram134_run0 : Option (Grid 12) := box27686_28_gram134_run0Rows.map Grid.ofRows
private theorem box27686_28_gram134_run0_eq : (box27686_28_gram132_right.bind (run row27686Orientation.signs 1 0x4375)) = box27686_28_gram134_run0 := by decide +kernel

private theorem box27686_28_gram134_run : box27686_28_gram132_right.bind (run row27686Orientation.signs 1 0x4375) = box27686_28_gram134_run0 :=
  box27686_28_gram134_run0_eq

private def box27686_28_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram134_run0 0 0 1 7 (-141507325715166) false).map Grid.toRows)
private def box27686_28_gram134_left : Option (Grid 12) := box27686_28_gram134_leftRows.map Grid.ofRows
private theorem box27686_28_gram134_left_eq : splitChild? row27686Orientation.signs box27686_28_gram134_run0 0 0 1 7 (-141507325715166) false = box27686_28_gram134_left := by decide +kernel

private def box27686_28_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram134_run0 0 0 1 7 (-141507325715166) true).map Grid.toRows)
private def box27686_28_gram134_right : Option (Grid 12) := box27686_28_gram134_rightRows.map Grid.ofRows
private theorem box27686_28_gram134_right_eq : splitChild? row27686Orientation.signs box27686_28_gram134_run0 0 0 1 7 (-141507325715166) true = box27686_28_gram134_right := by decide +kernel

private def box27686_28_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram134_left.bind (run row27686Orientation.signs 6 0x907340319740437197417031))).map Grid.toRows)
private def box27686_28_gram135_run0 : Option (Grid 12) := box27686_28_gram135_run0Rows.map Grid.ofRows
private theorem box27686_28_gram135_run0_eq : (box27686_28_gram134_left.bind (run row27686Orientation.signs 6 0x907340319740437197417031)) = box27686_28_gram135_run0 := by decide +kernel

private theorem box27686_28_gram135_run : box27686_28_gram134_left.bind (run row27686Orientation.signs 6 0x907340319740437197417031) = box27686_28_gram135_run0 :=
  box27686_28_gram135_run0_eq

private def box27686_28_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram135_run0 0 0 1 10 (141507325715165) false).map Grid.toRows)
private def box27686_28_gram135_left : Option (Grid 12) := box27686_28_gram135_leftRows.map Grid.ofRows
private theorem box27686_28_gram135_left_eq : splitChild? row27686Orientation.signs box27686_28_gram135_run0 0 0 1 10 (141507325715165) false = box27686_28_gram135_left := by decide +kernel

private def box27686_28_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram135_run0 0 0 1 10 (141507325715165) true).map Grid.toRows)
private def box27686_28_gram135_right : Option (Grid 12) := box27686_28_gram135_rightRows.map Grid.ofRows
private theorem box27686_28_gram135_right_eq : splitChild? row27686Orientation.signs box27686_28_gram135_run0 0 0 1 10 (141507325715165) true = box27686_28_gram135_right := by decide +kernel

private def box27686_28_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram135_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_28_gram136_run0 : Option (Grid 12) := box27686_28_gram136_run0Rows.map Grid.ofRows
private theorem box27686_28_gram136_run0_eq : (box27686_28_gram135_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_28_gram136_run0 := by decide +kernel

private theorem box27686_28_gram136_run : box27686_28_gram135_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_28_gram136_run0 :=
  box27686_28_gram136_run0_eq

private def box27686_28_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram136_run0 0 0 3 7 (-37853415446960) false).map Grid.toRows)
private def box27686_28_gram136_left : Option (Grid 12) := box27686_28_gram136_leftRows.map Grid.ofRows
private theorem box27686_28_gram136_left_eq : splitChild? row27686Orientation.signs box27686_28_gram136_run0 0 0 3 7 (-37853415446960) false = box27686_28_gram136_left := by decide +kernel

private def box27686_28_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram136_run0 0 0 3 7 (-37853415446960) true).map Grid.toRows)
private def box27686_28_gram136_right : Option (Grid 12) := box27686_28_gram136_rightRows.map Grid.ofRows
private theorem box27686_28_gram136_right_eq : splitChild? row27686Orientation.signs box27686_28_gram136_run0 0 0 3 7 (-37853415446960) true = box27686_28_gram136_right := by decide +kernel

private def box27686_28_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram136_left.bind (run row27686Orientation.signs 12 0x987080919870809191739073914087a3974080a3a3717031))).map Grid.toRows)
private def box27686_28_gram137_run0 : Option (Grid 12) := box27686_28_gram137_run0Rows.map Grid.ofRows
private theorem box27686_28_gram137_run0_eq : (box27686_28_gram136_left.bind (run row27686Orientation.signs 12 0x987080919870809191739073914087a3974080a3a3717031)) = box27686_28_gram137_run0 := by decide +kernel

private theorem box27686_28_gram137_run : box27686_28_gram136_left.bind (run row27686Orientation.signs 12 0x987080919870809191739073914087a3974080a3a3717031) = box27686_28_gram137_run0 :=
  box27686_28_gram137_run0_eq

private def box27686_28_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram137_run0 0 0 1 7 (-152780222060812) false).map Grid.toRows)
private def box27686_28_gram137_left : Option (Grid 12) := box27686_28_gram137_leftRows.map Grid.ofRows
private theorem box27686_28_gram137_left_eq : splitChild? row27686Orientation.signs box27686_28_gram137_run0 0 0 1 7 (-152780222060812) false = box27686_28_gram137_left := by decide +kernel

private def box27686_28_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram137_run0 0 0 1 7 (-152780222060812) true).map Grid.toRows)
private def box27686_28_gram137_right : Option (Grid 12) := box27686_28_gram137_rightRows.map Grid.ofRows
private theorem box27686_28_gram137_right_eq : splitChild? row27686Orientation.signs box27686_28_gram137_run0 0 0 1 7 (-152780222060812) true = box27686_28_gram137_right := by decide +kernel

private def box27686_28_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram137_left.bind (run row27686Orientation.signs 5 0x73a88793987087a3a371))).map Grid.toRows)
private def box27686_28_gram138_run0 : Option (Grid 12) := box27686_28_gram138_run0Rows.map Grid.ofRows
private theorem box27686_28_gram138_run0_eq : (box27686_28_gram137_left.bind (run row27686Orientation.signs 5 0x73a88793987087a3a371)) = box27686_28_gram138_run0 := by decide +kernel

private theorem box27686_28_gram138_run : box27686_28_gram137_left.bind (run row27686Orientation.signs 5 0x73a88793987087a3a371) = box27686_28_gram138_run0 :=
  box27686_28_gram138_run0_eq

def box27686_28_gram138 : Tree 12 := .close 5 0x73a88793987087a3a371
private theorem box27686_28_gram138_checked : box27686_28_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram137_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram138_run (by decide +kernel)

private def box27686_28_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram137_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341))).map Grid.toRows)
private def box27686_28_gram139_run0 : Option (Grid 12) := box27686_28_gram139_run0Rows.map Grid.ofRows
private theorem box27686_28_gram139_run0_eq : (box27686_28_gram137_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341)) = box27686_28_gram139_run0 := by decide +kernel

private theorem box27686_28_gram139_run : box27686_28_gram137_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341) = box27686_28_gram139_run0 :=
  box27686_28_gram139_run0_eq

def box27686_28_gram139 : Tree 12 := .close 4 0x73a88793a3717341
private theorem box27686_28_gram139_checked : box27686_28_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram137_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram139_run (by decide +kernel)

def box27686_28_gram137 : Tree 12 := .split 12 0x987080919870809191739073914087a3974080a3a3717031 1 7 (-152780222060812) box27686_28_gram138 box27686_28_gram139
private theorem box27686_28_gram137_checked : box27686_28_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram136_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram137_run box27686_28_gram137_left_eq box27686_28_gram137_right_eq box27686_28_gram138_checked box27686_28_gram139_checked

private def box27686_28_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram136_right.bind (run row27686Orientation.signs 2 0x80919173))).map Grid.toRows)
private def box27686_28_gram140_run0 : Option (Grid 12) := box27686_28_gram140_run0Rows.map Grid.ofRows
private theorem box27686_28_gram140_run0_eq : (box27686_28_gram136_right.bind (run row27686Orientation.signs 2 0x80919173)) = box27686_28_gram140_run0 := by decide +kernel

private theorem box27686_28_gram140_run : box27686_28_gram136_right.bind (run row27686Orientation.signs 2 0x80919173) = box27686_28_gram140_run0 :=
  box27686_28_gram140_run0_eq

private def box27686_28_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram140_run0 0 0 1 7 (-152780222060812) false).map Grid.toRows)
private def box27686_28_gram140_left : Option (Grid 12) := box27686_28_gram140_leftRows.map Grid.ofRows
private theorem box27686_28_gram140_left_eq : splitChild? row27686Orientation.signs box27686_28_gram140_run0 0 0 1 7 (-152780222060812) false = box27686_28_gram140_left := by decide +kernel

private def box27686_28_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram140_run0 0 0 1 7 (-152780222060812) true).map Grid.toRows)
private def box27686_28_gram140_right : Option (Grid 12) := box27686_28_gram140_rightRows.map Grid.ofRows
private theorem box27686_28_gram140_right_eq : splitChild? row27686Orientation.signs box27686_28_gram140_run0 0 0 1 7 (-152780222060812) true = box27686_28_gram140_right := by decide +kernel

private def box27686_28_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram140_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031))).map Grid.toRows)
private def box27686_28_gram141_run0 : Option (Grid 12) := box27686_28_gram141_run0Rows.map Grid.ofRows
private theorem box27686_28_gram141_run0_eq : (box27686_28_gram140_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031)) = box27686_28_gram141_run0 := by decide +kernel

private theorem box27686_28_gram141_run : box27686_28_gram140_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031) = box27686_28_gram141_run0 :=
  box27686_28_gram141_run0_eq

def box27686_28_gram141 : Tree 12 := .close 8 0x73a887939870974087a380a3a3717031
private theorem box27686_28_gram141_checked : box27686_28_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram140_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram141_run (by decide +kernel)

private def box27686_28_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram140_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031))).map Grid.toRows)
private def box27686_28_gram142_run0 : Option (Grid 12) := box27686_28_gram142_run0Rows.map Grid.ofRows
private theorem box27686_28_gram142_run0_eq : (box27686_28_gram140_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031)) = box27686_28_gram142_run0 := by decide +kernel

private theorem box27686_28_gram142_run : box27686_28_gram140_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031) = box27686_28_gram142_run0 :=
  box27686_28_gram142_run0_eq

def box27686_28_gram142 : Tree 12 := .close 8 0x73a887939870974087a380a3a3717031
private theorem box27686_28_gram142_checked : box27686_28_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram140_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram142_run (by decide +kernel)

def box27686_28_gram140 : Tree 12 := .split 2 0x80919173 1 7 (-152780222060812) box27686_28_gram141 box27686_28_gram142
private theorem box27686_28_gram140_checked : box27686_28_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram136_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram140_run box27686_28_gram140_left_eq box27686_28_gram140_right_eq box27686_28_gram141_checked box27686_28_gram142_checked

def box27686_28_gram136 : Tree 12 := .split 2 0xa041a471 3 7 (-37853415446960) box27686_28_gram137 box27686_28_gram140
private theorem box27686_28_gram136_checked : box27686_28_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram135_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram136_run box27686_28_gram136_left_eq box27686_28_gram136_right_eq box27686_28_gram137_checked box27686_28_gram140_checked

private def box27686_28_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram135_right.bind (run row27686Orientation.signs 16 0xa94087a380a38793a051a341a0415041987087a380a3a97354a1a471a341a041))).map Grid.toRows)
private def box27686_28_gram143_run0 : Option (Grid 12) := box27686_28_gram143_run0Rows.map Grid.ofRows
private theorem box27686_28_gram143_run0_eq : (box27686_28_gram135_right.bind (run row27686Orientation.signs 16 0xa94087a380a38793a051a341a0415041987087a380a3a97354a1a471a341a041)) = box27686_28_gram143_run0 := by decide +kernel

private theorem box27686_28_gram143_run : box27686_28_gram135_right.bind (run row27686Orientation.signs 16 0xa94087a380a38793a051a341a0415041987087a380a3a97354a1a471a341a041) = box27686_28_gram143_run0 :=
  box27686_28_gram143_run0_eq

private def box27686_28_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram143_run0 0 0 3 7 (-37853415446960) false).map Grid.toRows)
private def box27686_28_gram143_left : Option (Grid 12) := box27686_28_gram143_leftRows.map Grid.ofRows
private theorem box27686_28_gram143_left_eq : splitChild? row27686Orientation.signs box27686_28_gram143_run0 0 0 3 7 (-37853415446960) false = box27686_28_gram143_left := by decide +kernel

private def box27686_28_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram143_run0 0 0 3 7 (-37853415446960) true).map Grid.toRows)
private def box27686_28_gram143_right : Option (Grid 12) := box27686_28_gram143_rightRows.map Grid.ofRows
private theorem box27686_28_gram143_right_eq : splitChild? row27686Orientation.signs box27686_28_gram143_run0 0 0 3 7 (-37853415446960) true = box27686_28_gram143_right := by decide +kernel

private def box27686_28_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram143_left.bind (run row27686Orientation.signs 31 0x937497a3a39797a3a973a341a490a9b8ba81b198b193b398987398708793917390738073974087a380a38793a341a0414031987097409073807343717031))).map Grid.toRows)
private def box27686_28_gram144_run0 : Option (Grid 12) := box27686_28_gram144_run0Rows.map Grid.ofRows
private theorem box27686_28_gram144_run0_eq : (box27686_28_gram143_left.bind (run row27686Orientation.signs 31 0x937497a3a39797a3a973a341a490a9b8ba81b198b193b398987398708793917390738073974087a380a38793a341a0414031987097409073807343717031)) = box27686_28_gram144_run0 := by decide +kernel

private theorem box27686_28_gram144_run : box27686_28_gram143_left.bind (run row27686Orientation.signs 31 0x937497a3a39797a3a973a341a490a9b8ba81b198b193b398987398708793917390738073974087a380a38793a341a0414031987097409073807343717031) = box27686_28_gram144_run0 :=
  box27686_28_gram144_run0_eq

def box27686_28_gram144 : Tree 12 := .close 31 0x937497a3a39797a3a973a341a490a9b8ba81b198b193b398987398708793917390738073974087a380a38793a341a0414031987097409073807343717031
private theorem box27686_28_gram144_checked : box27686_28_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram143_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram144_run (by decide +kernel)

private def box27686_28_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram143_right.bind (run row27686Orientation.signs 13 0xb398987398708793907380739870974087a38793907370319870))).map Grid.toRows)
private def box27686_28_gram145_run0 : Option (Grid 12) := box27686_28_gram145_run0Rows.map Grid.ofRows
private theorem box27686_28_gram145_run0_eq : (box27686_28_gram143_right.bind (run row27686Orientation.signs 13 0xb398987398708793907380739870974087a38793907370319870)) = box27686_28_gram145_run0 := by decide +kernel

private theorem box27686_28_gram145_run : box27686_28_gram143_right.bind (run row27686Orientation.signs 13 0xb398987398708793907380739870974087a38793907370319870) = box27686_28_gram145_run0 :=
  box27686_28_gram145_run0_eq

private def box27686_28_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram145_run0 0 0 1 7 (-152780222060812) false).map Grid.toRows)
private def box27686_28_gram145_left : Option (Grid 12) := box27686_28_gram145_leftRows.map Grid.ofRows
private theorem box27686_28_gram145_left_eq : splitChild? row27686Orientation.signs box27686_28_gram145_run0 0 0 1 7 (-152780222060812) false = box27686_28_gram145_left := by decide +kernel

private def box27686_28_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram145_run0 0 0 1 7 (-152780222060812) true).map Grid.toRows)
private def box27686_28_gram145_right : Option (Grid 12) := box27686_28_gram145_rightRows.map Grid.ofRows
private theorem box27686_28_gram145_right_eq : splitChild? row27686Orientation.signs box27686_28_gram145_run0 0 0 1 7 (-152780222060812) true = box27686_28_gram145_right := by decide +kernel

private def box27686_28_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram145_left.bind (run row27686Orientation.signs 16 0x40a9a9b89873ba81a9409740b198b193987391738173a04187a3a471a3717031))).map Grid.toRows)
private def box27686_28_gram146_run0 : Option (Grid 12) := box27686_28_gram146_run0Rows.map Grid.ofRows
private theorem box27686_28_gram146_run0_eq : (box27686_28_gram145_left.bind (run row27686Orientation.signs 16 0x40a9a9b89873ba81a9409740b198b193987391738173a04187a3a471a3717031)) = box27686_28_gram146_run0 := by decide +kernel

private theorem box27686_28_gram146_run : box27686_28_gram145_left.bind (run row27686Orientation.signs 16 0x40a9a9b89873ba81a9409740b198b193987391738173a04187a3a471a3717031) = box27686_28_gram146_run0 :=
  box27686_28_gram146_run0_eq

def box27686_28_gram146 : Tree 12 := .close 16 0x40a9a9b89873ba81a9409740b198b193987391738173a04187a3a471a3717031
private theorem box27686_28_gram146_checked : box27686_28_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram145_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram146_run (by decide +kernel)

private def box27686_28_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram145_right.bind (run row27686Orientation.signs 15 0x73a9a9b89873ba819740b198b193987391738173403187a3a37143717031))).map Grid.toRows)
private def box27686_28_gram147_run0 : Option (Grid 12) := box27686_28_gram147_run0Rows.map Grid.ofRows
private theorem box27686_28_gram147_run0_eq : (box27686_28_gram145_right.bind (run row27686Orientation.signs 15 0x73a9a9b89873ba819740b198b193987391738173403187a3a37143717031)) = box27686_28_gram147_run0 := by decide +kernel

private theorem box27686_28_gram147_run : box27686_28_gram145_right.bind (run row27686Orientation.signs 15 0x73a9a9b89873ba819740b198b193987391738173403187a3a37143717031) = box27686_28_gram147_run0 :=
  box27686_28_gram147_run0_eq

def box27686_28_gram147 : Tree 12 := .close 15 0x73a9a9b89873ba819740b198b193987391738173403187a3a37143717031
private theorem box27686_28_gram147_checked : box27686_28_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram145_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram147_run (by decide +kernel)

def box27686_28_gram145 : Tree 12 := .split 13 0xb398987398708793907380739870974087a38793907370319870 1 7 (-152780222060812) box27686_28_gram146 box27686_28_gram147
private theorem box27686_28_gram145_checked : box27686_28_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram143_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram145_run box27686_28_gram145_left_eq box27686_28_gram145_right_eq box27686_28_gram146_checked box27686_28_gram147_checked

def box27686_28_gram143 : Tree 12 := .split 16 0xa94087a380a38793a051a341a0415041987087a380a3a97354a1a471a341a041 3 7 (-37853415446960) box27686_28_gram144 box27686_28_gram145
private theorem box27686_28_gram143_checked : box27686_28_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram135_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram143_run box27686_28_gram143_left_eq box27686_28_gram143_right_eq box27686_28_gram144_checked box27686_28_gram145_checked

def box27686_28_gram135 : Tree 12 := .split 6 0x907340319740437197417031 1 10 (141507325715165) box27686_28_gram136 box27686_28_gram143
private theorem box27686_28_gram135_checked : box27686_28_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram134_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram135_run box27686_28_gram135_left_eq box27686_28_gram135_right_eq box27686_28_gram136_checked box27686_28_gram143_checked

private def box27686_28_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram134_right.bind (run row27686Orientation.signs 9 0x917397409741a93198314031914343717031))).map Grid.toRows)
private def box27686_28_gram148_run0 : Option (Grid 12) := box27686_28_gram148_run0Rows.map Grid.ofRows
private theorem box27686_28_gram148_run0_eq : (box27686_28_gram134_right.bind (run row27686Orientation.signs 9 0x917397409741a93198314031914343717031)) = box27686_28_gram148_run0 := by decide +kernel

private theorem box27686_28_gram148_run : box27686_28_gram134_right.bind (run row27686Orientation.signs 9 0x917397409741a93198314031914343717031) = box27686_28_gram148_run0 :=
  box27686_28_gram148_run0_eq

private def box27686_28_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram148_run0 0 0 1 10 (141507325715165) false).map Grid.toRows)
private def box27686_28_gram148_left : Option (Grid 12) := box27686_28_gram148_leftRows.map Grid.ofRows
private theorem box27686_28_gram148_left_eq : splitChild? row27686Orientation.signs box27686_28_gram148_run0 0 0 1 10 (141507325715165) false = box27686_28_gram148_left := by decide +kernel

private def box27686_28_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram148_run0 0 0 1 10 (141507325715165) true).map Grid.toRows)
private def box27686_28_gram148_right : Option (Grid 12) := box27686_28_gram148_rightRows.map Grid.ofRows
private theorem box27686_28_gram148_right_eq : splitChild? row27686Orientation.signs box27686_28_gram148_run0 0 0 1 10 (141507325715165) true = box27686_28_gram148_right := by decide +kernel

private theorem box27686_28_gram149_run : box27686_28_gram148_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram148_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram148_left

private def box27686_28_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram148_left 0 0 1 7 (-130234429369521) false).map Grid.toRows)
private def box27686_28_gram149_left : Option (Grid 12) := box27686_28_gram149_leftRows.map Grid.ofRows
private theorem box27686_28_gram149_left_eq : splitChild? row27686Orientation.signs box27686_28_gram148_left 0 0 1 7 (-130234429369521) false = box27686_28_gram149_left := by decide +kernel

private def box27686_28_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram148_left 0 0 1 7 (-130234429369521) true).map Grid.toRows)
private def box27686_28_gram149_right : Option (Grid 12) := box27686_28_gram149_rightRows.map Grid.ofRows
private theorem box27686_28_gram149_right_eq : splitChild? row27686Orientation.signs box27686_28_gram148_left 0 0 1 7 (-130234429369521) true = box27686_28_gram149_right := by decide +kernel

private def box27686_28_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram149_left.bind (run row27686Orientation.signs 19 0x87939840974080a38493809198718471a04170314031974087a38493a471a371437173417031))).map Grid.toRows)
private def box27686_28_gram150_run0 : Option (Grid 12) := box27686_28_gram150_run0Rows.map Grid.ofRows
private theorem box27686_28_gram150_run0_eq : (box27686_28_gram149_left.bind (run row27686Orientation.signs 19 0x87939840974080a38493809198718471a04170314031974087a38493a471a371437173417031)) = box27686_28_gram150_run0 := by decide +kernel

private theorem box27686_28_gram150_run : box27686_28_gram149_left.bind (run row27686Orientation.signs 19 0x87939840974080a38493809198718471a04170314031974087a38493a471a371437173417031) = box27686_28_gram150_run0 :=
  box27686_28_gram150_run0_eq

private def box27686_28_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram150_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram150_left : Option (Grid 12) := box27686_28_gram150_leftRows.map Grid.ofRows
private theorem box27686_28_gram150_left_eq : splitChild? row27686Orientation.signs box27686_28_gram150_run0 0 0 1 10 (130234429369519) false = box27686_28_gram150_left := by decide +kernel

private def box27686_28_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram150_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram150_right : Option (Grid 12) := box27686_28_gram150_rightRows.map Grid.ofRows
private theorem box27686_28_gram150_right_eq : splitChild? row27686Orientation.signs box27686_28_gram150_run0 0 0 1 10 (130234429369519) true = box27686_28_gram150_right := by decide +kernel

private def box27686_28_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram150_left.bind (run row27686Orientation.signs 7 0xa09790a4a094a983a083a471a341))).map Grid.toRows)
private def box27686_28_gram151_run0 : Option (Grid 12) := box27686_28_gram151_run0Rows.map Grid.ofRows
private theorem box27686_28_gram151_run0_eq : (box27686_28_gram150_left.bind (run row27686Orientation.signs 7 0xa09790a4a094a983a083a471a341)) = box27686_28_gram151_run0 := by decide +kernel

private theorem box27686_28_gram151_run : box27686_28_gram150_left.bind (run row27686Orientation.signs 7 0xa09790a4a094a983a083a471a341) = box27686_28_gram151_run0 :=
  box27686_28_gram151_run0_eq

def box27686_28_gram151 : Tree 12 := .close 7 0xa09790a4a094a983a083a471a341
private theorem box27686_28_gram151_checked : box27686_28_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram150_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram151_run (by decide +kernel)

private def box27686_28_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram150_right.bind (run row27686Orientation.signs 11 0xa09790a4a094a983a371703173a8a083a341a041a471))).map Grid.toRows)
private def box27686_28_gram152_run0 : Option (Grid 12) := box27686_28_gram152_run0Rows.map Grid.ofRows
private theorem box27686_28_gram152_run0_eq : (box27686_28_gram150_right.bind (run row27686Orientation.signs 11 0xa09790a4a094a983a371703173a8a083a341a041a471)) = box27686_28_gram152_run0 := by decide +kernel

private theorem box27686_28_gram152_run : box27686_28_gram150_right.bind (run row27686Orientation.signs 11 0xa09790a4a094a983a371703173a8a083a341a041a471) = box27686_28_gram152_run0 :=
  box27686_28_gram152_run0_eq

def box27686_28_gram152 : Tree 12 := .close 11 0xa09790a4a094a983a371703173a8a083a341a041a471
private theorem box27686_28_gram152_checked : box27686_28_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram150_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram152_run (by decide +kernel)

def box27686_28_gram150 : Tree 12 := .split 19 0x87939840974080a38493809198718471a04170314031974087a38493a471a371437173417031 1 10 (130234429369519) box27686_28_gram151 box27686_28_gram152
private theorem box27686_28_gram150_checked : box27686_28_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram149_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram150_run box27686_28_gram150_left_eq box27686_28_gram150_right_eq box27686_28_gram151_checked box27686_28_gram152_checked

private def box27686_28_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram149_right.bind (run row27686Orientation.signs 22 0x8793b78391739840974080a387938493a0739043809198718471a0417031403187a38493a471a37143717341))).map Grid.toRows)
private def box27686_28_gram153_run0 : Option (Grid 12) := box27686_28_gram153_run0Rows.map Grid.ofRows
private theorem box27686_28_gram153_run0_eq : (box27686_28_gram149_right.bind (run row27686Orientation.signs 22 0x8793b78391739840974080a387938493a0739043809198718471a0417031403187a38493a471a37143717341)) = box27686_28_gram153_run0 := by decide +kernel

private theorem box27686_28_gram153_run : box27686_28_gram149_right.bind (run row27686Orientation.signs 22 0x8793b78391739840974080a387938493a0739043809198718471a0417031403187a38493a471a37143717341) = box27686_28_gram153_run0 :=
  box27686_28_gram153_run0_eq

private def box27686_28_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram153_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram153_left : Option (Grid 12) := box27686_28_gram153_leftRows.map Grid.ofRows
private theorem box27686_28_gram153_left_eq : splitChild? row27686Orientation.signs box27686_28_gram153_run0 0 0 1 10 (130234429369519) false = box27686_28_gram153_left := by decide +kernel

private def box27686_28_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram153_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram153_right : Option (Grid 12) := box27686_28_gram153_rightRows.map Grid.ofRows
private theorem box27686_28_gram153_right_eq : splitChild? row27686Orientation.signs box27686_28_gram153_run0 0 0 1 10 (130234429369519) true = box27686_28_gram153_right := by decide +kernel

private def box27686_28_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram153_left.bind (run row27686Orientation.signs 2 0x73a8a341))).map Grid.toRows)
private def box27686_28_gram154_run0 : Option (Grid 12) := box27686_28_gram154_run0Rows.map Grid.ofRows
private theorem box27686_28_gram154_run0_eq : (box27686_28_gram153_left.bind (run row27686Orientation.signs 2 0x73a8a341)) = box27686_28_gram154_run0 := by decide +kernel

private theorem box27686_28_gram154_run : box27686_28_gram153_left.bind (run row27686Orientation.signs 2 0x73a8a341) = box27686_28_gram154_run0 :=
  box27686_28_gram154_run0_eq

def box27686_28_gram154 : Tree 12 := .close 2 0x73a8a341
private theorem box27686_28_gram154_checked : box27686_28_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram153_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram154_run (by decide +kernel)

private def box27686_28_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram153_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375ba93b793b573ba81a940b3a9b7a8b198b375b193ba83b783b573a0515031a940b3a9b398b79497a3a9839083987380915371a341a0415041a940984087a380a375a154a1a471a371a341a041))).map Grid.toRows)
private def box27686_28_gram155_run0 : Option (Grid 12) := box27686_28_gram155_run0Rows.map Grid.ofRows
private theorem box27686_28_gram155_run0_eq : (box27686_28_gram153_right.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375ba93b793b573ba81a940b3a9b7a8b198b375b193ba83b783b573a0515031a940b3a9b398b79497a3a9839083987380915371a341a0415041a940984087a380a375a154a1a471a371a341a041)) = box27686_28_gram155_run0 := by decide +kernel

private def box27686_28_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram155_run0.bind (run row27686Orientation.signs 12 0xb793b753b3a9a9b8b7a8b375ba93b793b573ba81a940b3a9))).map Grid.toRows)
private def box27686_28_gram155_run32 : Option (Grid 12) := box27686_28_gram155_run32Rows.map Grid.ofRows
private theorem box27686_28_gram155_run32_eq : (box27686_28_gram155_run0.bind (run row27686Orientation.signs 12 0xb793b753b3a9a9b8b7a8b375ba93b793b573ba81a940b3a9)) = box27686_28_gram155_run32 := by decide +kernel

private theorem box27686_28_gram155_run : box27686_28_gram153_right.bind (run row27686Orientation.signs 44 0xb793b753b3a9a9b8b7a8b375ba93b793b573ba81a940b3a9b7a8b198b375b193ba83b783b573a0515031a940b3a9b398b79497a3a9839083987380915371a341a0415041a940984087a380a375a154a1a471a371a341a041) = box27686_28_gram155_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb793b753b3a9a9b8b7a8b375ba93b793b573ba81a940b3a9b7a8b198b375b193ba83b783b573a0515031a940b3a9b398b79497a3a9839083987380915371a341a0415041a940984087a380a375a154a1a471a371a341a041 box27686_28_gram155_run0_eq (box27686_28_gram155_run32_eq)

def box27686_28_gram155 : Tree 12 := .close 44 0xb793b753b3a9a9b8b7a8b375ba93b793b573ba81a940b3a9b7a8b198b375b193ba83b783b573a0515031a940b3a9b398b79497a3a9839083987380915371a341a0415041a940984087a380a375a154a1a471a371a341a041
private theorem box27686_28_gram155_checked : box27686_28_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram153_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram155_run (by decide +kernel)

def box27686_28_gram153 : Tree 12 := .split 22 0x8793b78391739840974080a387938493a0739043809198718471a0417031403187a38493a471a37143717341 1 10 (130234429369519) box27686_28_gram154 box27686_28_gram155
private theorem box27686_28_gram153_checked : box27686_28_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram149_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram153_run box27686_28_gram153_left_eq box27686_28_gram153_right_eq box27686_28_gram154_checked box27686_28_gram155_checked

def box27686_28_gram149 : Tree 12 := .split 0 0x0 1 7 (-130234429369521) box27686_28_gram150 box27686_28_gram153
private theorem box27686_28_gram149_checked : box27686_28_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram148_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram149_run box27686_28_gram149_left_eq box27686_28_gram149_right_eq box27686_28_gram150_checked box27686_28_gram153_checked

private def box27686_28_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram148_right.bind (run row27686Orientation.signs 11 0x8793981087a380a384938091a341a04175a1a971a471))).map Grid.toRows)
private def box27686_28_gram156_run0 : Option (Grid 12) := box27686_28_gram156_run0Rows.map Grid.ofRows
private theorem box27686_28_gram156_run0_eq : (box27686_28_gram148_right.bind (run row27686Orientation.signs 11 0x8793981087a380a384938091a341a04175a1a971a471)) = box27686_28_gram156_run0 := by decide +kernel

private theorem box27686_28_gram156_run : box27686_28_gram148_right.bind (run row27686Orientation.signs 11 0x8793981087a380a384938091a341a04175a1a971a471) = box27686_28_gram156_run0 :=
  box27686_28_gram156_run0_eq

private def box27686_28_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram156_run0 0 0 1 7 (-130234429369521) false).map Grid.toRows)
private def box27686_28_gram156_left : Option (Grid 12) := box27686_28_gram156_leftRows.map Grid.ofRows
private theorem box27686_28_gram156_left_eq : splitChild? row27686Orientation.signs box27686_28_gram156_run0 0 0 1 7 (-130234429369521) false = box27686_28_gram156_left := by decide +kernel

private def box27686_28_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram156_run0 0 0 1 7 (-130234429369521) true).map Grid.toRows)
private def box27686_28_gram156_right : Option (Grid 12) := box27686_28_gram156_rightRows.map Grid.ofRows
private theorem box27686_28_gram156_right_eq : splitChild? row27686Orientation.signs box27686_28_gram156_run0 0 0 1 7 (-130234429369521) true = box27686_28_gram156_right := by decide +kernel

private def box27686_28_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram156_left.bind (run row27686Orientation.signs 32 0x71b9b7a891b7b197b1a5917497a3ba93b793b573a9b8b7a8b397b37587a3b783b573ba81b397a397b19797a3b783b3a9a9b8b7a8ba81b1988793b193a973987391739740b39898739073703140319840974087a3849375a18471a371437173417031))).map Grid.toRows)
private def box27686_28_gram157_run0 : Option (Grid 12) := box27686_28_gram157_run0Rows.map Grid.ofRows
private theorem box27686_28_gram157_run0_eq : (box27686_28_gram156_left.bind (run row27686Orientation.signs 32 0x71b9b7a891b7b197b1a5917497a3ba93b793b573a9b8b7a8b397b37587a3b783b573ba81b397a397b19797a3b783b3a9a9b8b7a8ba81b1988793b193a973987391739740b39898739073703140319840974087a3849375a18471a371437173417031)) = box27686_28_gram157_run0 := by decide +kernel

private def box27686_28_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram157_run0.bind (run row27686Orientation.signs 17 0x71b9b7a891b7b197b1a5917497a3ba93b793b573a9b8b7a8b397b37587a3b783b573))).map Grid.toRows)
private def box27686_28_gram157_run32 : Option (Grid 12) := box27686_28_gram157_run32Rows.map Grid.ofRows
private theorem box27686_28_gram157_run32_eq : (box27686_28_gram157_run0.bind (run row27686Orientation.signs 17 0x71b9b7a891b7b197b1a5917497a3ba93b793b573a9b8b7a8b397b37587a3b783b573)) = box27686_28_gram157_run32 := by decide +kernel

private theorem box27686_28_gram157_run : box27686_28_gram156_left.bind (run row27686Orientation.signs 49 0x71b9b7a891b7b197b1a5917497a3ba93b793b573a9b8b7a8b397b37587a3b783b573ba81b397a397b19797a3b783b3a9a9b8b7a8ba81b1988793b193a973987391739740b39898739073703140319840974087a3849375a18471a371437173417031) = box27686_28_gram157_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x71b9b7a891b7b197b1a5917497a3ba93b793b573a9b8b7a8b397b37587a3b783b573ba81b397a397b19797a3b783b3a9a9b8b7a8ba81b1988793b193a973987391739740b39898739073703140319840974087a3849375a18471a371437173417031 box27686_28_gram157_run0_eq (box27686_28_gram157_run32_eq)

def box27686_28_gram157 : Tree 12 := .close 49 0x71b9b7a891b7b197b1a5917497a3ba93b793b573a9b8b7a8b397b37587a3b783b573ba81b397a397b19797a3b783b3a9a9b8b7a8ba81b1988793b193a973987391739740b39898739073703140319840974087a3849375a18471a371437173417031
private theorem box27686_28_gram157_checked : box27686_28_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram156_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram157_run (by decide +kernel)

private def box27686_28_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram156_right.bind (run row27686Orientation.signs 32 0x71b9b1a5b573b173b791b197b1a5b793b573ba819140b397b375b793b573b173b37597a3b7839083b573b3a9a9b8b7a88091ba81b781b398b1988793b193a97398739173817397409140b39880a3879390839873a0418041703140319840974087a3849375a1a4718471a3715371437173417031))).map Grid.toRows)
private def box27686_28_gram158_run0 : Option (Grid 12) := box27686_28_gram158_run0Rows.map Grid.ofRows
private theorem box27686_28_gram158_run0_eq : (box27686_28_gram156_right.bind (run row27686Orientation.signs 32 0x71b9b1a5b573b173b791b197b1a5b793b573ba819140b397b375b793b573b173b37597a3b7839083b573b3a9a9b8b7a88091ba81b781b398b1988793b193a97398739173817397409140b39880a3879390839873a0418041703140319840974087a3849375a1a4718471a3715371437173417031)) = box27686_28_gram158_run0 := by decide +kernel

private def box27686_28_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram158_run0.bind (run row27686Orientation.signs 26 0x71b9b1a5b573b173b791b197b1a5b793b573ba819140b397b375b793b573b173b37597a3b7839083b573b3a9a9b8b7a88091ba81))).map Grid.toRows)
private def box27686_28_gram158_run32 : Option (Grid 12) := box27686_28_gram158_run32Rows.map Grid.ofRows
private theorem box27686_28_gram158_run32_eq : (box27686_28_gram158_run0.bind (run row27686Orientation.signs 26 0x71b9b1a5b573b173b791b197b1a5b793b573ba819140b397b375b793b573b173b37597a3b7839083b573b3a9a9b8b7a88091ba81)) = box27686_28_gram158_run32 := by decide +kernel

private theorem box27686_28_gram158_run : box27686_28_gram156_right.bind (run row27686Orientation.signs 58 0x71b9b1a5b573b173b791b197b1a5b793b573ba819140b397b375b793b573b173b37597a3b7839083b573b3a9a9b8b7a88091ba81b781b398b1988793b193a97398739173817397409140b39880a3879390839873a0418041703140319840974087a3849375a1a4718471a3715371437173417031) = box27686_28_gram158_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x71b9b1a5b573b173b791b197b1a5b793b573ba819140b397b375b793b573b173b37597a3b7839083b573b3a9a9b8b7a88091ba81b781b398b1988793b193a97398739173817397409140b39880a3879390839873a0418041703140319840974087a3849375a1a4718471a3715371437173417031 box27686_28_gram158_run0_eq (box27686_28_gram158_run32_eq)

def box27686_28_gram158 : Tree 12 := .close 58 0x71b9b1a5b573b173b791b197b1a5b793b573ba819140b397b375b793b573b173b37597a3b7839083b573b3a9a9b8b7a88091ba81b781b398b1988793b193a97398739173817397409140b39880a3879390839873a0418041703140319840974087a3849375a1a4718471a3715371437173417031
private theorem box27686_28_gram158_checked : box27686_28_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram156_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram158_run (by decide +kernel)

def box27686_28_gram156 : Tree 12 := .split 11 0x8793981087a380a384938091a341a04175a1a971a471 1 7 (-130234429369521) box27686_28_gram157 box27686_28_gram158
private theorem box27686_28_gram156_checked : box27686_28_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram148_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram156_run box27686_28_gram156_left_eq box27686_28_gram156_right_eq box27686_28_gram157_checked box27686_28_gram158_checked

def box27686_28_gram148 : Tree 12 := .split 9 0x917397409741a93198314031914343717031 1 10 (141507325715165) box27686_28_gram149 box27686_28_gram156
private theorem box27686_28_gram148_checked : box27686_28_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram148_run box27686_28_gram148_left_eq box27686_28_gram148_right_eq box27686_28_gram149_checked box27686_28_gram156_checked

def box27686_28_gram134 : Tree 12 := .split 1 0x4375 1 7 (-141507325715166) box27686_28_gram135 box27686_28_gram148
private theorem box27686_28_gram134_checked : box27686_28_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram132_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram134_run box27686_28_gram134_left_eq box27686_28_gram134_right_eq box27686_28_gram135_checked box27686_28_gram148_checked

def box27686_28_gram132 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-49615230648674) box27686_28_gram133 box27686_28_gram134
theorem box27686_28_gram132_checked : box27686_28_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram124_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram132_run box27686_28_gram132_left_eq box27686_28_gram132_right_eq box27686_28_gram133_checked box27686_28_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
