module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1305_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031))).map Grid.toRows)
private def box27686_22_gram1306_run0 : Option (Grid 12) := box27686_22_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1306_run0_eq : (box27686_22_gram1305_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031)) = box27686_22_gram1306_run0 := by decide +kernel

private theorem box27686_22_gram1306_run : box27686_22_gram1305_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031) = box27686_22_gram1306_run0 :=
  box27686_22_gram1306_run0_eq

private def box27686_22_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1306_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
private def box27686_22_gram1306_left : Option (Grid 12) := box27686_22_gram1306_leftRows.map Grid.ofRows
private theorem box27686_22_gram1306_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1306_run0 0 0 1 10 (139583736444561) false = box27686_22_gram1306_left := by decide +kernel

private def box27686_22_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1306_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
private def box27686_22_gram1306_right : Option (Grid 12) := box27686_22_gram1306_rightRows.map Grid.ofRows
private theorem box27686_22_gram1306_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1306_run0 0 0 1 10 (139583736444561) true = box27686_22_gram1306_right := by decide +kernel

private def box27686_22_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1306_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_22_gram1307_run0 : Option (Grid 12) := box27686_22_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1307_run0_eq : (box27686_22_gram1306_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_22_gram1307_run0 := by decide +kernel

private theorem box27686_22_gram1307_run : box27686_22_gram1306_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_22_gram1307_run0 :=
  box27686_22_gram1307_run0_eq

private def box27686_22_gram1307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1307_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram1307_left : Option (Grid 12) := box27686_22_gram1307_leftRows.map Grid.ofRows
private theorem box27686_22_gram1307_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1307_run0 0 0 3 7 (30273693016142) false = box27686_22_gram1307_left := by decide +kernel

private def box27686_22_gram1307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1307_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram1307_right : Option (Grid 12) := box27686_22_gram1307_rightRows.map Grid.ofRows
private theorem box27686_22_gram1307_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1307_run0 0 0 3 7 (30273693016142) true = box27686_22_gram1307_right := by decide +kernel

private def box27686_22_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1307_left.bind (run row27686Orientation.signs 2 0x40319173))).map Grid.toRows)
private def box27686_22_gram1308_run0 : Option (Grid 12) := box27686_22_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1308_run0_eq : (box27686_22_gram1307_left.bind (run row27686Orientation.signs 2 0x40319173)) = box27686_22_gram1308_run0 := by decide +kernel

private theorem box27686_22_gram1308_run : box27686_22_gram1307_left.bind (run row27686Orientation.signs 2 0x40319173) = box27686_22_gram1308_run0 :=
  box27686_22_gram1308_run0_eq

private def box27686_22_gram1308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1308_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram1308_left : Option (Grid 12) := box27686_22_gram1308_leftRows.map Grid.ofRows
private theorem box27686_22_gram1308_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1308_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram1308_left := by decide +kernel

private def box27686_22_gram1308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1308_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram1308_right : Option (Grid 12) := box27686_22_gram1308_rightRows.map Grid.ofRows
private theorem box27686_22_gram1308_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1308_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram1308_right := by decide +kernel

private def box27686_22_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1308_left.bind (run row27686Orientation.signs 28 0x93a8a38787a38793a9839873a341a490a9409740981087a380a3a983a07390739871a3414031974087a391739143a471a371437197417031))).map Grid.toRows)
private def box27686_22_gram1309_run0 : Option (Grid 12) := box27686_22_gram1309_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1309_run0_eq : (box27686_22_gram1308_left.bind (run row27686Orientation.signs 28 0x93a8a38787a38793a9839873a341a490a9409740981087a380a3a983a07390739871a3414031974087a391739143a471a371437197417031)) = box27686_22_gram1309_run0 := by decide +kernel

private theorem box27686_22_gram1309_run : box27686_22_gram1308_left.bind (run row27686Orientation.signs 28 0x93a8a38787a38793a9839873a341a490a9409740981087a380a3a983a07390739871a3414031974087a391739143a471a371437197417031) = box27686_22_gram1309_run0 :=
  box27686_22_gram1309_run0_eq

def box27686_22_gram1309 : Tree 12 := .close 28 0x93a8a38787a38793a9839873a341a490a9409740981087a380a3a983a07390739871a3414031974087a391739143a471a371437197417031
private theorem box27686_22_gram1309_checked : box27686_22_gram1309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1308_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1309_run (by decide +kernel)

private def box27686_22_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1308_right.bind (run row27686Orientation.signs 11 0x9871a940974087a3a34140319143a471437197417031))).map Grid.toRows)
private def box27686_22_gram1310_run0 : Option (Grid 12) := box27686_22_gram1310_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1310_run0_eq : (box27686_22_gram1308_right.bind (run row27686Orientation.signs 11 0x9871a940974087a3a34140319143a471437197417031)) = box27686_22_gram1310_run0 := by decide +kernel

private theorem box27686_22_gram1310_run : box27686_22_gram1308_right.bind (run row27686Orientation.signs 11 0x9871a940974087a3a34140319143a471437197417031) = box27686_22_gram1310_run0 :=
  box27686_22_gram1310_run0_eq

private def box27686_22_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1310_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1310_left : Option (Grid 12) := box27686_22_gram1310_leftRows.map Grid.ofRows
private theorem box27686_22_gram1310_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1310_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1310_left := by decide +kernel

private def box27686_22_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1310_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1310_right : Option (Grid 12) := box27686_22_gram1310_rightRows.map Grid.ofRows
private theorem box27686_22_gram1310_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1310_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1310_right := by decide +kernel

private def box27686_22_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1310_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341))).map Grid.toRows)
private def box27686_22_gram1311_run0 : Option (Grid 12) := box27686_22_gram1311_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1311_run0_eq : (box27686_22_gram1310_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341)) = box27686_22_gram1311_run0 := by decide +kernel

private theorem box27686_22_gram1311_run : box27686_22_gram1310_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341) = box27686_22_gram1311_run0 :=
  box27686_22_gram1311_run0_eq

def box27686_22_gram1311 : Tree 12 := .close 5 0xa094a983a073a471a341
private theorem box27686_22_gram1311_checked : box27686_22_gram1311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1310_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1311_run (by decide +kernel)

private def box27686_22_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1310_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a94087a390a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_22_gram1312_run0 : Option (Grid 12) := box27686_22_gram1312_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1312_run0_eq : (box27686_22_gram1310_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a94087a390a3a983a073a471a051a341)) = box27686_22_gram1312_run0 := by decide +kernel

private theorem box27686_22_gram1312_run : box27686_22_gram1310_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a94087a390a3a983a073a471a051a341) = box27686_22_gram1312_run0 :=
  box27686_22_gram1312_run0_eq

def box27686_22_gram1312 : Tree 12 := .close 13 0x93a898a3a9839873a341a94087a390a3a983a073a471a051a341
private theorem box27686_22_gram1312_checked : box27686_22_gram1312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1310_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1312_run (by decide +kernel)

def box27686_22_gram1310 : Tree 12 := .split 11 0x9871a940974087a3a34140319143a471437197417031 1 10 (128174959840615) box27686_22_gram1311 box27686_22_gram1312
private theorem box27686_22_gram1310_checked : box27686_22_gram1310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1308_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1310_run box27686_22_gram1310_left_eq box27686_22_gram1310_right_eq box27686_22_gram1311_checked box27686_22_gram1312_checked

def box27686_22_gram1308 : Tree 12 := .split 2 0x40319173 1 7 (-105357406632723) box27686_22_gram1309 box27686_22_gram1310
private theorem box27686_22_gram1308_checked : box27686_22_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1307_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1308_run box27686_22_gram1308_left_eq box27686_22_gram1308_right_eq box27686_22_gram1309_checked box27686_22_gram1310_checked

private def box27686_22_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1307_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_22_gram1313_run0 : Option (Grid 12) := box27686_22_gram1313_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1313_run0_eq : (box27686_22_gram1307_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_22_gram1313_run0 := by decide +kernel

private theorem box27686_22_gram1313_run : box27686_22_gram1307_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_22_gram1313_run0 :=
  box27686_22_gram1313_run0_eq

private def box27686_22_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1313_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram1313_left : Option (Grid 12) := box27686_22_gram1313_leftRows.map Grid.ofRows
private theorem box27686_22_gram1313_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1313_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram1313_left := by decide +kernel

private def box27686_22_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1313_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram1313_right : Option (Grid 12) := box27686_22_gram1313_rightRows.map Grid.ofRows
private theorem box27686_22_gram1313_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1313_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram1313_right := by decide +kernel

private def box27686_22_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1313_left.bind (run row27686Orientation.signs 17 0xa0949074a9839783984084a797a387a380a38493a073a3414031a940a47143717031))).map Grid.toRows)
private def box27686_22_gram1314_run0 : Option (Grid 12) := box27686_22_gram1314_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1314_run0_eq : (box27686_22_gram1313_left.bind (run row27686Orientation.signs 17 0xa0949074a9839783984084a797a387a380a38493a073a3414031a940a47143717031)) = box27686_22_gram1314_run0 := by decide +kernel

private theorem box27686_22_gram1314_run : box27686_22_gram1313_left.bind (run row27686Orientation.signs 17 0xa0949074a9839783984084a797a387a380a38493a073a3414031a940a47143717031) = box27686_22_gram1314_run0 :=
  box27686_22_gram1314_run0_eq

def box27686_22_gram1314 : Tree 12 := .close 17 0xa0949074a9839783984084a797a387a380a38493a073a3414031a940a47143717031
private theorem box27686_22_gram1314_checked : box27686_22_gram1314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1313_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1314_run (by decide +kernel)

private def box27686_22_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1313_right.bind (run row27686Orientation.signs 32 0x93a8a398a983987387a1a9409740a387a084819398739073807387a1874184a787938193917391748493978398739840974084a797a387a384938073a3414031a940981087a3a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_22_gram1315_run0 : Option (Grid 12) := box27686_22_gram1315_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1315_run0_eq : (box27686_22_gram1313_right.bind (run row27686Orientation.signs 32 0x93a8a398a983987387a1a9409740a387a084819398739073807387a1874184a787938193917391748493978398739840974084a797a387a384938073a3414031a940981087a3a07380739143a471a37143717031)) = box27686_22_gram1315_run0 := by decide +kernel

private def box27686_22_gram1315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1315_run0.bind (run row27686Orientation.signs 10 0x93a8a398a983987387a1a9409740a387a0848193))).map Grid.toRows)
private def box27686_22_gram1315_run32 : Option (Grid 12) := box27686_22_gram1315_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1315_run32_eq : (box27686_22_gram1315_run0.bind (run row27686Orientation.signs 10 0x93a8a398a983987387a1a9409740a387a0848193)) = box27686_22_gram1315_run32 := by decide +kernel

private theorem box27686_22_gram1315_run : box27686_22_gram1313_right.bind (run row27686Orientation.signs 42 0x93a8a398a983987387a1a9409740a387a084819398739073807387a1874184a787938193917391748493978398739840974084a797a387a384938073a3414031a940981087a3a07380739143a471a37143717031) = box27686_22_gram1315_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x93a8a398a983987387a1a9409740a387a084819398739073807387a1874184a787938193917391748493978398739840974084a797a387a384938073a3414031a940981087a3a07380739143a471a37143717031 box27686_22_gram1315_run0_eq (box27686_22_gram1315_run32_eq)

def box27686_22_gram1315 : Tree 12 := .close 42 0x93a8a398a983987387a1a9409740a387a084819398739073807387a1874184a787938193917391748493978398739840974084a797a387a384938073a3414031a940981087a3a07380739143a471a37143717031
private theorem box27686_22_gram1315_checked : box27686_22_gram1315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1313_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1315_run (by decide +kernel)

def box27686_22_gram1313 : Tree 12 := .split 2 0x87a3a341 1 7 (-105357406632723) box27686_22_gram1314 box27686_22_gram1315
private theorem box27686_22_gram1313_checked : box27686_22_gram1313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1307_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1313_run box27686_22_gram1313_left_eq box27686_22_gram1313_right_eq box27686_22_gram1314_checked box27686_22_gram1315_checked

def box27686_22_gram1307 : Tree 12 := .split 3 0xa051507375a1 3 7 (30273693016142) box27686_22_gram1308 box27686_22_gram1313
private theorem box27686_22_gram1307_checked : box27686_22_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1306_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1307_run box27686_22_gram1307_left_eq box27686_22_gram1307_right_eq box27686_22_gram1308_checked box27686_22_gram1313_checked

private def box27686_22_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1306_right.bind (run row27686Orientation.signs 9 0x98a397a3a940a073a051a341507375a1a471))).map Grid.toRows)
private def box27686_22_gram1316_run0 : Option (Grid 12) := box27686_22_gram1316_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1316_run0_eq : (box27686_22_gram1306_right.bind (run row27686Orientation.signs 9 0x98a397a3a940a073a051a341507375a1a471)) = box27686_22_gram1316_run0 := by decide +kernel

private theorem box27686_22_gram1316_run : box27686_22_gram1306_right.bind (run row27686Orientation.signs 9 0x98a397a3a940a073a051a341507375a1a471) = box27686_22_gram1316_run0 :=
  box27686_22_gram1316_run0_eq

private def box27686_22_gram1316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1316_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram1316_left : Option (Grid 12) := box27686_22_gram1316_leftRows.map Grid.ofRows
private theorem box27686_22_gram1316_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1316_run0 0 0 3 7 (30273693016142) false = box27686_22_gram1316_left := by decide +kernel

private def box27686_22_gram1316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1316_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram1316_right : Option (Grid 12) := box27686_22_gram1316_rightRows.map Grid.ofRows
private theorem box27686_22_gram1316_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1316_run0 0 0 3 7 (30273693016142) true = box27686_22_gram1316_right := by decide +kernel

private def box27686_22_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1316_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_22_gram1317_run0 : Option (Grid 12) := box27686_22_gram1317_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1317_run0_eq : (box27686_22_gram1316_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_22_gram1317_run0 := by decide +kernel

private theorem box27686_22_gram1317_run : box27686_22_gram1316_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_22_gram1317_run0 :=
  box27686_22_gram1317_run0_eq

private def box27686_22_gram1317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1317_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1317_left : Option (Grid 12) := box27686_22_gram1317_leftRows.map Grid.ofRows
private theorem box27686_22_gram1317_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1317_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1317_left := by decide +kernel

private def box27686_22_gram1317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1317_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1317_right : Option (Grid 12) := box27686_22_gram1317_rightRows.map Grid.ofRows
private theorem box27686_22_gram1317_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1317_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1317_right := by decide +kernel

private def box27686_22_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1317_left.bind (run row27686Orientation.signs 3 0x87a3a051a341))).map Grid.toRows)
private def box27686_22_gram1318_run0 : Option (Grid 12) := box27686_22_gram1318_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1318_run0_eq : (box27686_22_gram1317_left.bind (run row27686Orientation.signs 3 0x87a3a051a341)) = box27686_22_gram1318_run0 := by decide +kernel

private theorem box27686_22_gram1318_run : box27686_22_gram1317_left.bind (run row27686Orientation.signs 3 0x87a3a051a341) = box27686_22_gram1318_run0 :=
  box27686_22_gram1318_run0_eq

private def box27686_22_gram1318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1318_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram1318_left : Option (Grid 12) := box27686_22_gram1318_leftRows.map Grid.ofRows
private theorem box27686_22_gram1318_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1318_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram1318_left := by decide +kernel

private def box27686_22_gram1318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1318_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram1318_right : Option (Grid 12) := box27686_22_gram1318_rightRows.map Grid.ofRows
private theorem box27686_22_gram1318_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1318_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram1318_right := by decide +kernel

private def box27686_22_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1318_left.bind (run row27686Orientation.signs 21 0x93a898a3a9839873a341a490a940974087a390a3a983a3414031a9409810a07380739143a47143717031))).map Grid.toRows)
private def box27686_22_gram1319_run0 : Option (Grid 12) := box27686_22_gram1319_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1319_run0_eq : (box27686_22_gram1318_left.bind (run row27686Orientation.signs 21 0x93a898a3a9839873a341a490a940974087a390a3a983a3414031a9409810a07380739143a47143717031)) = box27686_22_gram1319_run0 := by decide +kernel

private theorem box27686_22_gram1319_run : box27686_22_gram1318_left.bind (run row27686Orientation.signs 21 0x93a898a3a9839873a341a490a940974087a390a3a983a3414031a9409810a07380739143a47143717031) = box27686_22_gram1319_run0 :=
  box27686_22_gram1319_run0_eq

def box27686_22_gram1319 : Tree 12 := .close 21 0x93a898a3a9839873a341a490a940974087a390a3a983a3414031a9409810a07380739143a47143717031
private theorem box27686_22_gram1319_checked : box27686_22_gram1319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1318_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1319_run (by decide +kernel)

private def box27686_22_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1318_right.bind (run row27686Orientation.signs 27 0x90a3a94090a3a983a9409840974087a390a38493a983a07384715371a3414031a940984084a787a38493807375a1a471a37143717031))).map Grid.toRows)
private def box27686_22_gram1320_run0 : Option (Grid 12) := box27686_22_gram1320_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1320_run0_eq : (box27686_22_gram1318_right.bind (run row27686Orientation.signs 27 0x90a3a94090a3a983a9409840974087a390a38493a983a07384715371a3414031a940984084a787a38493807375a1a471a37143717031)) = box27686_22_gram1320_run0 := by decide +kernel

private theorem box27686_22_gram1320_run : box27686_22_gram1318_right.bind (run row27686Orientation.signs 27 0x90a3a94090a3a983a9409840974087a390a38493a983a07384715371a3414031a940984084a787a38493807375a1a471a37143717031) = box27686_22_gram1320_run0 :=
  box27686_22_gram1320_run0_eq

private def box27686_22_gram1320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1320_run0 0 0 3 7 (24348269581072) false).map Grid.toRows)
private def box27686_22_gram1320_left : Option (Grid 12) := box27686_22_gram1320_leftRows.map Grid.ofRows
private theorem box27686_22_gram1320_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1320_run0 0 0 3 7 (24348269581072) false = box27686_22_gram1320_left := by decide +kernel

private def box27686_22_gram1320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1320_run0 0 0 3 7 (24348269581072) true).map Grid.toRows)
private def box27686_22_gram1320_right : Option (Grid 12) := box27686_22_gram1320_rightRows.map Grid.ofRows
private theorem box27686_22_gram1320_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1320_run0 0 0 3 7 (24348269581072) true = box27686_22_gram1320_right := by decide +kernel

private def box27686_22_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1320_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a8b39852b6b375b2659873b5738273ba92b7929740b7a8b2a8b398b26590a387939873b5738273ba92b79292a0a9409740b398b26590a387939873b573a9409740b39887a392a3a983b7839873a2735273a073a341403132709740b398b79497a387a38793987343717031))).map Grid.toRows)
private def box27686_22_gram1321_run0 : Option (Grid 12) := box27686_22_gram1321_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1321_run0_eq : (box27686_22_gram1320_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a8b39852b6b375b2659873b5738273ba92b7929740b7a8b2a8b398b26590a387939873b5738273ba92b79292a0a9409740b398b26590a387939873b573a9409740b39887a392a3a983b7839873a2735273a073a341403132709740b398b79497a387a38793987343717031)) = box27686_22_gram1321_run0 := by decide +kernel

private def box27686_22_gram1321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1321_run0.bind (run row27686Orientation.signs 27 0x52b6b573b562b732b7a8b2a8b39852b6b375b2659873b5738273ba92b7929740b7a8b2a8b398b26590a387939873b5738273ba92b792))).map Grid.toRows)
private def box27686_22_gram1321_run32 : Option (Grid 12) := box27686_22_gram1321_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1321_run32_eq : (box27686_22_gram1321_run0.bind (run row27686Orientation.signs 27 0x52b6b573b562b732b7a8b2a8b39852b6b375b2659873b5738273ba92b7929740b7a8b2a8b398b26590a387939873b5738273ba92b792)) = box27686_22_gram1321_run32 := by decide +kernel

private theorem box27686_22_gram1321_run : box27686_22_gram1320_left.bind (run row27686Orientation.signs 59 0x52b6b573b562b732b7a8b2a8b39852b6b375b2659873b5738273ba92b7929740b7a8b2a8b398b26590a387939873b5738273ba92b79292a0a9409740b398b26590a387939873b573a9409740b39887a392a3a983b7839873a2735273a073a341403132709740b398b79497a387a38793987343717031) = box27686_22_gram1321_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x52b6b573b562b732b7a8b2a8b39852b6b375b2659873b5738273ba92b7929740b7a8b2a8b398b26590a387939873b5738273ba92b79292a0a9409740b398b26590a387939873b573a9409740b39887a392a3a983b7839873a2735273a073a341403132709740b398b79497a387a38793987343717031 box27686_22_gram1321_run0_eq (box27686_22_gram1321_run32_eq)

def box27686_22_gram1321 : Tree 12 := .close 59 0x52b6b573b562b732b7a8b2a8b39852b6b375b2659873b5738273ba92b7929740b7a8b2a8b398b26590a387939873b5738273ba92b79292a0a9409740b398b26590a387939873b573a9409740b39887a392a3a983b7839873a2735273a073a341403132709740b398b79497a387a38793987343717031
private theorem box27686_22_gram1321_checked : box27686_22_gram1321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1320_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1321_run (by decide +kernel)

private def box27686_22_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1320_right.bind (run row27686Orientation.signs 26 0xa15252b6b2a3ba83b573a273b3a9b398b79497a3a983b78398735273a3413270a9409740b39887a3879398732173a07343717031))).map Grid.toRows)
private def box27686_22_gram1322_run0 : Option (Grid 12) := box27686_22_gram1322_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1322_run0_eq : (box27686_22_gram1320_right.bind (run row27686Orientation.signs 26 0xa15252b6b2a3ba83b573a273b3a9b398b79497a3a983b78398735273a3413270a9409740b39887a3879398732173a07343717031)) = box27686_22_gram1322_run0 := by decide +kernel

private theorem box27686_22_gram1322_run : box27686_22_gram1320_right.bind (run row27686Orientation.signs 26 0xa15252b6b2a3ba83b573a273b3a9b398b79497a3a983b78398735273a3413270a9409740b39887a3879398732173a07343717031) = box27686_22_gram1322_run0 :=
  box27686_22_gram1322_run0_eq

def box27686_22_gram1322 : Tree 12 := .close 26 0xa15252b6b2a3ba83b573a273b3a9b398b79497a3a983b78398735273a3413270a9409740b39887a3879398732173a07343717031
private theorem box27686_22_gram1322_checked : box27686_22_gram1322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1320_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1322_run (by decide +kernel)

def box27686_22_gram1320 : Tree 12 := .split 27 0x90a3a94090a3a983a9409840974087a390a38493a983a07384715371a3414031a940984084a787a38493807375a1a471a37143717031 3 7 (24348269581072) box27686_22_gram1321 box27686_22_gram1322
private theorem box27686_22_gram1320_checked : box27686_22_gram1320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1318_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1320_run box27686_22_gram1320_left_eq box27686_22_gram1320_right_eq box27686_22_gram1321_checked box27686_22_gram1322_checked

def box27686_22_gram1318 : Tree 12 := .split 3 0x87a3a051a341 1 7 (-105357406632723) box27686_22_gram1319 box27686_22_gram1320
private theorem box27686_22_gram1318_checked : box27686_22_gram1318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1317_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1318_run box27686_22_gram1318_left_eq box27686_22_gram1318_right_eq box27686_22_gram1319_checked box27686_22_gram1320_checked

private def box27686_22_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1317_right.bind (run row27686Orientation.signs 5 0x84a798a387a3a051a341))).map Grid.toRows)
private def box27686_22_gram1323_run0 : Option (Grid 12) := box27686_22_gram1323_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1323_run0_eq : (box27686_22_gram1317_right.bind (run row27686Orientation.signs 5 0x84a798a387a3a051a341)) = box27686_22_gram1323_run0 := by decide +kernel

private theorem box27686_22_gram1323_run : box27686_22_gram1317_right.bind (run row27686Orientation.signs 5 0x84a798a387a3a051a341) = box27686_22_gram1323_run0 :=
  box27686_22_gram1323_run0_eq

private def box27686_22_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1323_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram1323_left : Option (Grid 12) := box27686_22_gram1323_leftRows.map Grid.ofRows
private theorem box27686_22_gram1323_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1323_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram1323_left := by decide +kernel

private def box27686_22_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1323_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram1323_right : Option (Grid 12) := box27686_22_gram1323_rightRows.map Grid.ofRows
private theorem box27686_22_gram1323_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1323_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram1323_right := by decide +kernel

private def box27686_22_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1323_left.bind (run row27686Orientation.signs 28 0xa27332a0ba83a27332a0b39887939873a27332a09740a273907332a0974087a3a073a341403198408493a273807375a1a471847143717031))).map Grid.toRows)
private def box27686_22_gram1324_run0 : Option (Grid 12) := box27686_22_gram1324_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1324_run0_eq : (box27686_22_gram1323_left.bind (run row27686Orientation.signs 28 0xa27332a0ba83a27332a0b39887939873a27332a09740a273907332a0974087a3a073a341403198408493a273807375a1a471847143717031)) = box27686_22_gram1324_run0 := by decide +kernel

private theorem box27686_22_gram1324_run : box27686_22_gram1323_left.bind (run row27686Orientation.signs 28 0xa27332a0ba83a27332a0b39887939873a27332a09740a273907332a0974087a3a073a341403198408493a273807375a1a471847143717031) = box27686_22_gram1324_run0 :=
  box27686_22_gram1324_run0_eq

private def box27686_22_gram1324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1324_run0 0 0 3 7 (24348269581072) false).map Grid.toRows)
private def box27686_22_gram1324_left : Option (Grid 12) := box27686_22_gram1324_leftRows.map Grid.ofRows
private theorem box27686_22_gram1324_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1324_run0 0 0 3 7 (24348269581072) false = box27686_22_gram1324_left := by decide +kernel

private def box27686_22_gram1324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1324_run0 0 0 3 7 (24348269581072) true).map Grid.toRows)
private def box27686_22_gram1324_right : Option (Grid 12) := box27686_22_gram1324_rightRows.map Grid.ofRows
private theorem box27686_22_gram1324_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1324_run0 0 0 3 7 (24348269581072) true = box27686_22_gram1324_right := by decide +kernel

private def box27686_22_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1324_left.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b573a27382735273ba81b781537132a0a940b7a8b398b1988793b1938193ba8398739173a073327097409140b39887a3987390737031))).map Grid.toRows)
private def box27686_22_gram1325_run0 : Option (Grid 12) := box27686_22_gram1325_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1325_run0_eq : (box27686_22_gram1324_left.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b573a27382735273ba81b781537132a0a940b7a8b398b1988793b1938193ba8398739173a073327097409140b39887a3987390737031)) = box27686_22_gram1325_run0 := by decide +kernel

private def box27686_22_gram1325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1325_run0.bind (run row27686Orientation.signs 4 0xb253b562b3a9a9b8))).map Grid.toRows)
private def box27686_22_gram1325_run32 : Option (Grid 12) := box27686_22_gram1325_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1325_run32_eq : (box27686_22_gram1325_run0.bind (run row27686Orientation.signs 4 0xb253b562b3a9a9b8)) = box27686_22_gram1325_run32 := by decide +kernel

private theorem box27686_22_gram1325_run : box27686_22_gram1324_left.bind (run row27686Orientation.signs 36 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b573a27382735273ba81b781537132a0a940b7a8b398b1988793b1938193ba8398739173a073327097409140b39887a3987390737031) = box27686_22_gram1325_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b573a27382735273ba81b781537132a0a940b7a8b398b1988793b1938193ba8398739173a073327097409140b39887a3987390737031 box27686_22_gram1325_run0_eq (box27686_22_gram1325_run32_eq)

def box27686_22_gram1325 : Tree 12 := .close 36 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b573a27382735273ba81b781537132a0a940b7a8b398b1988793b1938193ba8398739173a073327097409140b39887a3987390737031
private theorem box27686_22_gram1325_checked : box27686_22_gram1325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1324_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1325_run (by decide +kernel)

private def box27686_22_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1324_right.bind (run row27686Orientation.signs 32 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a38793ba839873b573a273927352732173a07390735371a3414031a62192a032a09740b7a8b39861a5a67587a375a38793b7839873a2732173a0739073537143717531703132a0))).map Grid.toRows)
private def box27686_22_gram1326_run0 : Option (Grid 12) := box27686_22_gram1326_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1326_run0_eq : (box27686_22_gram1324_right.bind (run row27686Orientation.signs 32 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a38793ba839873b573a273927352732173a07390735371a3414031a62192a032a09740b7a8b39861a5a67587a375a38793b7839873a2732173a0739073537143717531703132a0)) = box27686_22_gram1326_run0 := by decide +kernel

private def box27686_22_gram1326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1326_run0.bind (run row27686Orientation.signs 32 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a38793ba839873))).map Grid.toRows)
private def box27686_22_gram1326_run32 : Option (Grid 12) := box27686_22_gram1326_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1326_run32_eq : (box27686_22_gram1326_run0.bind (run row27686Orientation.signs 32 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a38793ba839873)) = box27686_22_gram1326_run32 := by decide +kernel

private def box27686_22_gram1326_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1326_run32.bind (run row27686Orientation.signs 3 0xb162b132b261))).map Grid.toRows)
private def box27686_22_gram1326_run64 : Option (Grid 12) := box27686_22_gram1326_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1326_run64_eq : (box27686_22_gram1326_run32.bind (run row27686Orientation.signs 3 0xb162b132b261)) = box27686_22_gram1326_run64 := by decide +kernel

private theorem box27686_22_gram1326_run : box27686_22_gram1324_right.bind (run row27686Orientation.signs 67 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a38793ba839873b573a273927352732173a07390735371a3414031a62192a032a09740b7a8b39861a5a67587a375a38793b7839873a2732173a0739073537143717531703132a0) = box27686_22_gram1326_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a38793ba839873b573a273927352732173a07390735371a3414031a62192a032a09740b7a8b39861a5a67587a375a38793b7839873a2732173a0739073537143717531703132a0 box27686_22_gram1326_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a38793ba839873 box27686_22_gram1326_run32_eq (box27686_22_gram1326_run64_eq))

def box27686_22_gram1326 : Tree 12 := .close 67 0xb162b132b26132a0b3a9a9b8b2a8b198b1a561a5ba6581939873b573a273827391732173b7928271a62192a032a0a94097409140b7a8b39861a5b26587a375a38793ba839873b573a273927352732173a07390735371a3414031a62192a032a09740b7a8b39861a5a67587a375a38793b7839873a2732173a0739073537143717531703132a0
private theorem box27686_22_gram1326_checked : box27686_22_gram1326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1324_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1326_run (by decide +kernel)

def box27686_22_gram1324 : Tree 12 := .split 28 0xa27332a0ba83a27332a0b39887939873a27332a09740a273907332a0974087a3a073a341403198408493a273807375a1a471847143717031 3 7 (24348269581072) box27686_22_gram1325 box27686_22_gram1326
private theorem box27686_22_gram1324_checked : box27686_22_gram1324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1323_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1324_run box27686_22_gram1324_left_eq box27686_22_gram1324_right_eq box27686_22_gram1325_checked box27686_22_gram1326_checked

private def box27686_22_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1323_right.bind (run row27686Orientation.signs 10 0x5371a341403198408493807375a1a47184714371))).map Grid.toRows)
private def box27686_22_gram1327_run0 : Option (Grid 12) := box27686_22_gram1327_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1327_run0_eq : (box27686_22_gram1323_right.bind (run row27686Orientation.signs 10 0x5371a341403198408493807375a1a47184714371)) = box27686_22_gram1327_run0 := by decide +kernel

private theorem box27686_22_gram1327_run : box27686_22_gram1323_right.bind (run row27686Orientation.signs 10 0x5371a341403198408493807375a1a47184714371) = box27686_22_gram1327_run0 :=
  box27686_22_gram1327_run0_eq

private def box27686_22_gram1327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1327_run0 0 0 3 7 (24348269581072) false).map Grid.toRows)
private def box27686_22_gram1327_left : Option (Grid 12) := box27686_22_gram1327_leftRows.map Grid.ofRows
private theorem box27686_22_gram1327_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1327_run0 0 0 3 7 (24348269581072) false = box27686_22_gram1327_left := by decide +kernel

private def box27686_22_gram1327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1327_run0 0 0 3 7 (24348269581072) true).map Grid.toRows)
private def box27686_22_gram1327_right : Option (Grid 12) := box27686_22_gram1327_rightRows.map Grid.ofRows
private theorem box27686_22_gram1327_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1327_run0 0 0 3 7 (24348269581072) true = box27686_22_gram1327_right := by decide +kernel

private def box27686_22_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1327_left.bind (run row27686Orientation.signs 32 0x529696739573763276916321974063b996b895b661a5b37590a3b7929671a6218621b39861a5b26592a381939873b5738273917376a2a62192a0a94097409140b7a8b39861a590a38793ba83b7839873a621a9409740b39890a387939873a27352732173a0736372a34140313270a940974061a5a67587a375a343717031))).map Grid.toRows)
private def box27686_22_gram1328_run0 : Option (Grid 12) := box27686_22_gram1328_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1328_run0_eq : (box27686_22_gram1327_left.bind (run row27686Orientation.signs 32 0x529696739573763276916321974063b996b895b661a5b37590a3b7929671a6218621b39861a5b26592a381939873b5738273917376a2a62192a0a94097409140b7a8b39861a590a38793ba83b7839873a621a9409740b39890a387939873a27352732173a0736372a34140313270a940974061a5a67587a375a343717031)) = box27686_22_gram1328_run0 := by decide +kernel

private def box27686_22_gram1328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1328_run0.bind (run row27686Orientation.signs 31 0x529696739573763276916321974063b996b895b661a5b37590a3b7929671a6218621b39861a5b26592a381939873b5738273917376a2a62192a0a9409740))).map Grid.toRows)
private def box27686_22_gram1328_run32 : Option (Grid 12) := box27686_22_gram1328_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1328_run32_eq : (box27686_22_gram1328_run0.bind (run row27686Orientation.signs 31 0x529696739573763276916321974063b996b895b661a5b37590a3b7929671a6218621b39861a5b26592a381939873b5738273917376a2a62192a0a9409740)) = box27686_22_gram1328_run32 := by decide +kernel

private theorem box27686_22_gram1328_run : box27686_22_gram1327_left.bind (run row27686Orientation.signs 63 0x529696739573763276916321974063b996b895b661a5b37590a3b7929671a6218621b39861a5b26592a381939873b5738273917376a2a62192a0a94097409140b7a8b39861a590a38793ba83b7839873a621a9409740b39890a387939873a27352732173a0736372a34140313270a940974061a5a67587a375a343717031) = box27686_22_gram1328_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x529696739573763276916321974063b996b895b661a5b37590a3b7929671a6218621b39861a5b26592a381939873b5738273917376a2a62192a0a94097409140b7a8b39861a590a38793ba83b7839873a621a9409740b39890a387939873a27352732173a0736372a34140313270a940974061a5a67587a375a343717031 box27686_22_gram1328_run0_eq (box27686_22_gram1328_run32_eq)

def box27686_22_gram1328 : Tree 12 := .close 63 0x529696739573763276916321974063b996b895b661a5b37590a3b7929671a6218621b39861a5b26592a381939873b5738273917376a2a62192a0a94097409140b7a8b39861a590a38793ba83b7839873a621a9409740b39890a387939873a27352732173a0736372a34140313270a940974061a5a67587a375a343717031
private theorem box27686_22_gram1328_checked : box27686_22_gram1328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1327_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1328_run (by decide +kernel)

private def box27686_22_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1327_right.bind (run row27686Orientation.signs 32 0x9762769196719761926196b861a592a39671a6218621762192a0a94061a5819398738273917376a2a6219740914061a5a621a2732173a073a3414031327061a5a67587a343717031))).map Grid.toRows)
private def box27686_22_gram1329_run0 : Option (Grid 12) := box27686_22_gram1329_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1329_run0_eq : (box27686_22_gram1327_right.bind (run row27686Orientation.signs 32 0x9762769196719761926196b861a592a39671a6218621762192a0a94061a5819398738273917376a2a6219740914061a5a621a2732173a073a3414031327061a5a67587a343717031)) = box27686_22_gram1329_run0 := by decide +kernel

private def box27686_22_gram1329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1329_run0.bind (run row27686Orientation.signs 4 0x9762769196719761))).map Grid.toRows)
private def box27686_22_gram1329_run32 : Option (Grid 12) := box27686_22_gram1329_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1329_run32_eq : (box27686_22_gram1329_run0.bind (run row27686Orientation.signs 4 0x9762769196719761)) = box27686_22_gram1329_run32 := by decide +kernel

private theorem box27686_22_gram1329_run : box27686_22_gram1327_right.bind (run row27686Orientation.signs 36 0x9762769196719761926196b861a592a39671a6218621762192a0a94061a5819398738273917376a2a6219740914061a5a621a2732173a073a3414031327061a5a67587a343717031) = box27686_22_gram1329_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x9762769196719761926196b861a592a39671a6218621762192a0a94061a5819398738273917376a2a6219740914061a5a621a2732173a073a3414031327061a5a67587a343717031 box27686_22_gram1329_run0_eq (box27686_22_gram1329_run32_eq)

def box27686_22_gram1329 : Tree 12 := .close 36 0x9762769196719761926196b861a592a39671a6218621762192a0a94061a5819398738273917376a2a6219740914061a5a621a2732173a073a3414031327061a5a67587a343717031
private theorem box27686_22_gram1329_checked : box27686_22_gram1329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1327_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1329_run (by decide +kernel)

def box27686_22_gram1327 : Tree 12 := .split 10 0x5371a341403198408493807375a1a47184714371 3 7 (24348269581072) box27686_22_gram1328 box27686_22_gram1329
private theorem box27686_22_gram1327_checked : box27686_22_gram1327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1323_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1327_run box27686_22_gram1327_left_eq box27686_22_gram1327_right_eq box27686_22_gram1328_checked box27686_22_gram1329_checked

def box27686_22_gram1323 : Tree 12 := .split 5 0x84a798a387a3a051a341 1 7 (-105357406632723) box27686_22_gram1324 box27686_22_gram1327
private theorem box27686_22_gram1323_checked : box27686_22_gram1323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1317_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1323_run box27686_22_gram1323_left_eq box27686_22_gram1323_right_eq box27686_22_gram1324_checked box27686_22_gram1327_checked

def box27686_22_gram1317 : Tree 12 := .split 2 0x92303270 1 10 (150992513048507) box27686_22_gram1318 box27686_22_gram1323
private theorem box27686_22_gram1317_checked : box27686_22_gram1317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1316_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1317_run box27686_22_gram1317_left_eq box27686_22_gram1317_right_eq box27686_22_gram1318_checked box27686_22_gram1323_checked

private def box27686_22_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1316_right.bind (run row27686Orientation.signs 4 0x9230403132704371))).map Grid.toRows)
private def box27686_22_gram1330_run0 : Option (Grid 12) := box27686_22_gram1330_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1330_run0_eq : (box27686_22_gram1316_right.bind (run row27686Orientation.signs 4 0x9230403132704371)) = box27686_22_gram1330_run0 := by decide +kernel

private theorem box27686_22_gram1330_run : box27686_22_gram1316_right.bind (run row27686Orientation.signs 4 0x9230403132704371) = box27686_22_gram1330_run0 :=
  box27686_22_gram1330_run0_eq

private def box27686_22_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1330_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1330_left : Option (Grid 12) := box27686_22_gram1330_leftRows.map Grid.ofRows
private theorem box27686_22_gram1330_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1330_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1330_left := by decide +kernel

private def box27686_22_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1330_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1330_right : Option (Grid 12) := box27686_22_gram1330_rightRows.map Grid.ofRows
private theorem box27686_22_gram1330_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1330_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1330_right := by decide +kernel

private def box27686_22_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1330_left.bind (run row27686Orientation.signs 11 0x8493984084a787a384938073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_22_gram1331_run0 : Option (Grid 12) := box27686_22_gram1331_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1331_run0_eq : (box27686_22_gram1330_left.bind (run row27686Orientation.signs 11 0x8493984084a787a384938073a34187a3a471a051a341)) = box27686_22_gram1331_run0 := by decide +kernel

private theorem box27686_22_gram1331_run : box27686_22_gram1330_left.bind (run row27686Orientation.signs 11 0x8493984084a787a384938073a34187a3a471a051a341) = box27686_22_gram1331_run0 :=
  box27686_22_gram1331_run0_eq

private def box27686_22_gram1331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1331_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram1331_left : Option (Grid 12) := box27686_22_gram1331_leftRows.map Grid.ofRows
private theorem box27686_22_gram1331_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1331_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram1331_left := by decide +kernel

private def box27686_22_gram1331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1331_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram1331_right : Option (Grid 12) := box27686_22_gram1331_rightRows.map Grid.ofRows
private theorem box27686_22_gram1331_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1331_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram1331_right := by decide +kernel

private def box27686_22_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1331_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a073a3414031a940984084a78073a4714371))).map Grid.toRows)
private def box27686_22_gram1332_run0 : Option (Grid 12) := box27686_22_gram1332_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1332_run0_eq : (box27686_22_gram1331_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a073a3414031a940984084a78073a4714371)) = box27686_22_gram1332_run0 := by decide +kernel

private theorem box27686_22_gram1332_run : box27686_22_gram1331_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a073a3414031a940984084a78073a4714371) = box27686_22_gram1332_run0 :=
  box27686_22_gram1332_run0_eq

def box27686_22_gram1332 : Tree 12 := .close 12 0xa09490a3a983a073a3414031a940984084a78073a4714371
private theorem box27686_22_gram1332_checked : box27686_22_gram1332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1331_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1332_run (by decide +kernel)

private def box27686_22_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1331_right.bind (run row27686Orientation.signs 32 0xb763b7537653b5626352b7327532b78132a063b9b398b19852b6b26598a3b2a3b193ba83b573a2735273b7929672637292a032a0a9409740b39898a390a387939873a27332a0a9409740b794917497a387a390a3a983a273a07376535371a34140313270a940984084a78493a0738073637275a1a471437170319840))).map Grid.toRows)
private def box27686_22_gram1333_run0 : Option (Grid 12) := box27686_22_gram1333_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1333_run0_eq : (box27686_22_gram1331_right.bind (run row27686Orientation.signs 32 0xb763b7537653b5626352b7327532b78132a063b9b398b19852b6b26598a3b2a3b193ba83b573a2735273b7929672637292a032a0a9409740b39898a390a387939873a27332a0a9409740b794917497a387a390a3a983a273a07376535371a34140313270a940984084a78493a0738073637275a1a471437170319840)) = box27686_22_gram1333_run0 := by decide +kernel

private def box27686_22_gram1333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1333_run0.bind (run row27686Orientation.signs 30 0xb763b7537653b5626352b7327532b78132a063b9b398b19852b6b26598a3b2a3b193ba83b573a2735273b7929672637292a032a0a9409740b39898a3))).map Grid.toRows)
private def box27686_22_gram1333_run32 : Option (Grid 12) := box27686_22_gram1333_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1333_run32_eq : (box27686_22_gram1333_run0.bind (run row27686Orientation.signs 30 0xb763b7537653b5626352b7327532b78132a063b9b398b19852b6b26598a3b2a3b193ba83b573a2735273b7929672637292a032a0a9409740b39898a3)) = box27686_22_gram1333_run32 := by decide +kernel

private theorem box27686_22_gram1333_run : box27686_22_gram1331_right.bind (run row27686Orientation.signs 62 0xb763b7537653b5626352b7327532b78132a063b9b398b19852b6b26598a3b2a3b193ba83b573a2735273b7929672637292a032a0a9409740b39898a390a387939873a27332a0a9409740b794917497a387a390a3a983a273a07376535371a34140313270a940984084a78493a0738073637275a1a471437170319840) = box27686_22_gram1333_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb763b7537653b5626352b7327532b78132a063b9b398b19852b6b26598a3b2a3b193ba83b573a2735273b7929672637292a032a0a9409740b39898a390a387939873a27332a0a9409740b794917497a387a390a3a983a273a07376535371a34140313270a940984084a78493a0738073637275a1a471437170319840 box27686_22_gram1333_run0_eq (box27686_22_gram1333_run32_eq)

def box27686_22_gram1333 : Tree 12 := .close 62 0xb763b7537653b5626352b7327532b78132a063b9b398b19852b6b26598a3b2a3b193ba83b573a2735273b7929672637292a032a0a9409740b39898a390a387939873a27332a0a9409740b794917497a387a390a3a983a273a07376535371a34140313270a940984084a78493a0738073637275a1a471437170319840
private theorem box27686_22_gram1333_checked : box27686_22_gram1333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1331_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1333_run (by decide +kernel)

def box27686_22_gram1331 : Tree 12 := .split 11 0x8493984084a787a384938073a34187a3a471a051a341 1 7 (-105357406632723) box27686_22_gram1332 box27686_22_gram1333
private theorem box27686_22_gram1331_checked : box27686_22_gram1331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1330_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1331_run box27686_22_gram1331_left_eq box27686_22_gram1331_right_eq box27686_22_gram1332_checked box27686_22_gram1333_checked

private def box27686_22_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1330_right.bind (run row27686Orientation.signs 18 0xa27332a0984084a787a38493a273a34132a0984084a787a380a3a273a073a471a051a341))).map Grid.toRows)
private def box27686_22_gram1334_run0 : Option (Grid 12) := box27686_22_gram1334_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1334_run0_eq : (box27686_22_gram1330_right.bind (run row27686Orientation.signs 18 0xa27332a0984084a787a38493a273a34132a0984084a787a380a3a273a073a471a051a341)) = box27686_22_gram1334_run0 := by decide +kernel

private theorem box27686_22_gram1334_run : box27686_22_gram1330_right.bind (run row27686Orientation.signs 18 0xa27332a0984084a787a38493a273a34132a0984084a787a380a3a273a073a471a051a341) = box27686_22_gram1334_run0 :=
  box27686_22_gram1334_run0_eq

private def box27686_22_gram1334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1334_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram1334_left : Option (Grid 12) := box27686_22_gram1334_leftRows.map Grid.ofRows
private theorem box27686_22_gram1334_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1334_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram1334_left := by decide +kernel

private def box27686_22_gram1334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1334_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram1334_right : Option (Grid 12) := box27686_22_gram1334_rightRows.map Grid.ofRows
private theorem box27686_22_gram1334_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1334_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram1334_right := by decide +kernel

private def box27686_22_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1334_left.bind (run row27686Orientation.signs 32 0x98b6967386217621632186b961a596a38193987382739173217376a2967263525371a62132a0a9409740914061a5a67587a375a392a390a370a3a983a2735273a0735371a3414031a62132a0a94061a575a3a2732173a07376536372a47163715371437132717531703132a0))).map Grid.toRows)
private def box27686_22_gram1335_run0 : Option (Grid 12) := box27686_22_gram1335_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1335_run0_eq : (box27686_22_gram1334_left.bind (run row27686Orientation.signs 32 0x98b6967386217621632186b961a596a38193987382739173217376a2967263525371a62132a0a9409740914061a5a67587a375a392a390a370a3a983a2735273a0735371a3414031a62132a0a94061a575a3a2732173a07376536372a47163715371437132717531703132a0)) = box27686_22_gram1335_run0 := by decide +kernel

private def box27686_22_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1335_run0.bind (run row27686Orientation.signs 22 0x98b6967386217621632186b961a596a38193987382739173217376a2967263525371a62132a0a94097409140))).map Grid.toRows)
private def box27686_22_gram1335_run32 : Option (Grid 12) := box27686_22_gram1335_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1335_run32_eq : (box27686_22_gram1335_run0.bind (run row27686Orientation.signs 22 0x98b6967386217621632186b961a596a38193987382739173217376a2967263525371a62132a0a94097409140)) = box27686_22_gram1335_run32 := by decide +kernel

private theorem box27686_22_gram1335_run : box27686_22_gram1334_left.bind (run row27686Orientation.signs 54 0x98b6967386217621632186b961a596a38193987382739173217376a2967263525371a62132a0a9409740914061a5a67587a375a392a390a370a3a983a2735273a0735371a3414031a62132a0a94061a575a3a2732173a07376536372a47163715371437132717531703132a0) = box27686_22_gram1335_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b6967386217621632186b961a596a38193987382739173217376a2967263525371a62132a0a9409740914061a5a67587a375a392a390a370a3a983a2735273a0735371a3414031a62132a0a94061a575a3a2732173a07376536372a47163715371437132717531703132a0 box27686_22_gram1335_run0_eq (box27686_22_gram1335_run32_eq)

def box27686_22_gram1335 : Tree 12 := .close 54 0x98b6967386217621632186b961a596a38193987382739173217376a2967263525371a62132a0a9409740914061a5a67587a375a392a390a370a3a983a2735273a0735371a3414031a62132a0a94061a575a3a2732173a07376536372a47163715371437132717531703132a0
private theorem box27686_22_gram1335_checked : box27686_22_gram1335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1334_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1335_run (by decide +kernel)

private def box27686_22_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1334_right.bind (run row27686Orientation.signs 32 0x63a996b898b69671a62186217621632186b961a5819398739673827391739671a621762163219740914061a590a3879376a26372a621974061a591732173a62132a0a940a273217332a061a5a67587a375a390a3a273a0735371a341403132a0a9409740a273a4714371703132a0))).map Grid.toRows)
private def box27686_22_gram1336_run0 : Option (Grid 12) := box27686_22_gram1336_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1336_run0_eq : (box27686_22_gram1334_right.bind (run row27686Orientation.signs 32 0x63a996b898b69671a62186217621632186b961a5819398739673827391739671a621762163219740914061a590a3879376a26372a621974061a591732173a62132a0a940a273217332a061a5a67587a375a390a3a273a0735371a341403132a0a9409740a273a4714371703132a0)) = box27686_22_gram1336_run0 := by decide +kernel

private def box27686_22_gram1336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1336_run0.bind (run row27686Orientation.signs 23 0x63a996b898b69671a62186217621632186b961a5819398739673827391739671a621762163219740914061a590a3))).map Grid.toRows)
private def box27686_22_gram1336_run32 : Option (Grid 12) := box27686_22_gram1336_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1336_run32_eq : (box27686_22_gram1336_run0.bind (run row27686Orientation.signs 23 0x63a996b898b69671a62186217621632186b961a5819398739673827391739671a621762163219740914061a590a3)) = box27686_22_gram1336_run32 := by decide +kernel

private theorem box27686_22_gram1336_run : box27686_22_gram1334_right.bind (run row27686Orientation.signs 55 0x63a996b898b69671a62186217621632186b961a5819398739673827391739671a621762163219740914061a590a3879376a26372a621974061a591732173a62132a0a940a273217332a061a5a67587a375a390a3a273a0735371a341403132a0a9409740a273a4714371703132a0) = box27686_22_gram1336_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63a996b898b69671a62186217621632186b961a5819398739673827391739671a621762163219740914061a590a3879376a26372a621974061a591732173a62132a0a940a273217332a061a5a67587a375a390a3a273a0735371a341403132a0a9409740a273a4714371703132a0 box27686_22_gram1336_run0_eq (box27686_22_gram1336_run32_eq)

def box27686_22_gram1336 : Tree 12 := .close 55 0x63a996b898b69671a62186217621632186b961a5819398739673827391739671a621762163219740914061a590a3879376a26372a621974061a591732173a62132a0a940a273217332a061a5a67587a375a390a3a273a0735371a341403132a0a9409740a273a4714371703132a0
private theorem box27686_22_gram1336_checked : box27686_22_gram1336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1334_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1336_run (by decide +kernel)

def box27686_22_gram1334 : Tree 12 := .split 18 0xa27332a0984084a787a38493a273a34132a0984084a787a380a3a273a073a471a051a341 1 7 (-105357406632723) box27686_22_gram1335 box27686_22_gram1336
private theorem box27686_22_gram1334_checked : box27686_22_gram1334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1330_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1334_run box27686_22_gram1334_left_eq box27686_22_gram1334_right_eq box27686_22_gram1335_checked box27686_22_gram1336_checked

def box27686_22_gram1330 : Tree 12 := .split 4 0x9230403132704371 1 10 (150992513048507) box27686_22_gram1331 box27686_22_gram1334
private theorem box27686_22_gram1330_checked : box27686_22_gram1330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1316_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1330_run box27686_22_gram1330_left_eq box27686_22_gram1330_right_eq box27686_22_gram1331_checked box27686_22_gram1334_checked

def box27686_22_gram1316 : Tree 12 := .split 9 0x98a397a3a940a073a051a341507375a1a471 3 7 (30273693016142) box27686_22_gram1317 box27686_22_gram1330
private theorem box27686_22_gram1316_checked : box27686_22_gram1316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1306_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1316_run box27686_22_gram1316_left_eq box27686_22_gram1316_right_eq box27686_22_gram1317_checked box27686_22_gram1330_checked

def box27686_22_gram1306 : Tree 12 := .split 6 0x43714351a941a47154717031 1 10 (139583736444561) box27686_22_gram1307 box27686_22_gram1316
theorem box27686_22_gram1306_checked : box27686_22_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1305_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1306_run box27686_22_gram1306_left_eq box27686_22_gram1306_right_eq box27686_22_gram1307_checked box27686_22_gram1316_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
