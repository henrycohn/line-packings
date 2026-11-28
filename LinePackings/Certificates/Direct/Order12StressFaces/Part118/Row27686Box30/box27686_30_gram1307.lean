module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram1307_run : box27686_30_gram1306_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1306_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1306_left

private def box27686_30_gram1307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1306_left 0 0 1 10 (97240534856990) false).map Grid.toRows)
private def box27686_30_gram1307_left : Option (Grid 12) := box27686_30_gram1307_leftRows.map Grid.ofRows
private theorem box27686_30_gram1307_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1306_left 0 0 1 10 (97240534856990) false = box27686_30_gram1307_left := by decide +kernel

private def box27686_30_gram1307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1306_left 0 0 1 10 (97240534856990) true).map Grid.toRows)
private def box27686_30_gram1307_right : Option (Grid 12) := box27686_30_gram1307_rightRows.map Grid.ofRows
private theorem box27686_30_gram1307_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1306_left 0 0 1 10 (97240534856990) true = box27686_30_gram1307_right := by decide +kernel

private theorem box27686_30_gram1308_run : box27686_30_gram1307_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1307_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1307_left

private def box27686_30_gram1308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1307_left 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram1308_left : Option (Grid 12) := box27686_30_gram1308_leftRows.map Grid.ofRows
private theorem box27686_30_gram1308_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1307_left 0 0 1 7 (-95592057053141) false = box27686_30_gram1308_left := by decide +kernel

private def box27686_30_gram1308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1307_left 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram1308_right : Option (Grid 12) := box27686_30_gram1308_rightRows.map Grid.ofRows
private theorem box27686_30_gram1308_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1307_left 0 0 1 7 (-95592057053141) true = box27686_30_gram1308_right := by decide +kernel

private def box27686_30_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1308_left.bind (run row27686Orientation.signs 22 0xa981a971a941973181909180981091749783984084a7807387a187a3a341403184934371435154a1a4717031))).map Grid.toRows)
private def box27686_30_gram1309_run0 : Option (Grid 12) := box27686_30_gram1309_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1309_run0_eq : (box27686_30_gram1308_left.bind (run row27686Orientation.signs 22 0xa981a971a941973181909180981091749783984084a7807387a187a3a341403184934371435154a1a4717031)) = box27686_30_gram1309_run0 := by decide +kernel

private theorem box27686_30_gram1309_run : box27686_30_gram1308_left.bind (run row27686Orientation.signs 22 0xa981a971a941973181909180981091749783984084a7807387a187a3a341403184934371435154a1a4717031) = box27686_30_gram1309_run0 :=
  box27686_30_gram1309_run0_eq

def box27686_30_gram1309 : Tree 12 := .close 22 0xa981a971a941973181909180981091749783984084a7807387a187a3a341403184934371435154a1a4717031
private theorem box27686_30_gram1309_checked : box27686_30_gram1309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1308_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1309_run (by decide +kernel)

private def box27686_30_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1308_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_30_gram1310_run0 : Option (Grid 12) := box27686_30_gram1310_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1310_run0_eq : (box27686_30_gram1308_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_30_gram1310_run0 := by decide +kernel

private theorem box27686_30_gram1310_run : box27686_30_gram1308_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_30_gram1310_run0 :=
  box27686_30_gram1310_run0_eq

private def box27686_30_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1310_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
private def box27686_30_gram1310_left : Option (Grid 12) := box27686_30_gram1310_leftRows.map Grid.ofRows
private theorem box27686_30_gram1310_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1310_run0 0 0 3 7 (33540154705774) false = box27686_30_gram1310_left := by decide +kernel

private def box27686_30_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1310_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
private def box27686_30_gram1310_right : Option (Grid 12) := box27686_30_gram1310_rightRows.map Grid.ofRows
private theorem box27686_30_gram1310_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1310_run0 0 0 3 7 (33540154705774) true = box27686_30_gram1310_right := by decide +kernel

private def box27686_30_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1310_left.bind (run row27686Orientation.signs 32 0x87a18791973181907194917497839173807387a1903181909180981091749783807387a1981091749783817387a1981081738073914387a1437143a787a3a3717031))).map Grid.toRows)
private def box27686_30_gram1311_run0 : Option (Grid 12) := box27686_30_gram1311_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1311_run0_eq : (box27686_30_gram1310_left.bind (run row27686Orientation.signs 32 0x87a18791973181907194917497839173807387a1903181909180981091749783807387a1981091749783817387a1981081738073914387a1437143a787a3a3717031)) = box27686_30_gram1311_run0 := by decide +kernel

private def box27686_30_gram1311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1311_run0.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_30_gram1311_run32 : Option (Grid 12) := box27686_30_gram1311_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1311_run32_eq : (box27686_30_gram1311_run0.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_30_gram1311_run32 := by decide +kernel

private theorem box27686_30_gram1311_run : box27686_30_gram1310_left.bind (run row27686Orientation.signs 33 0x87a18791973181907194917497839173807387a1903181909180981091749783807387a1981091749783817387a1981081738073914387a1437143a787a3a3717031) = box27686_30_gram1311_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x87a18791973181907194917497839173807387a1903181909180981091749783807387a1981091749783817387a1981081738073914387a1437143a787a3a3717031 box27686_30_gram1311_run0_eq (box27686_30_gram1311_run32_eq)

def box27686_30_gram1311 : Tree 12 := .close 33 0x87a18791973181907194917497839173807387a1903181909180981091749783807387a1981091749783817387a1981081738073914387a1437143a787a3a3717031
private theorem box27686_30_gram1311_checked : box27686_30_gram1311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1310_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1311_run (by decide +kernel)

private def box27686_30_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1310_right.bind (run row27686Orientation.signs 23 0x87a18791973171949174819397839873917387a197318190917497839810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1312_run0 : Option (Grid 12) := box27686_30_gram1312_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1312_run0_eq : (box27686_30_gram1310_right.bind (run row27686Orientation.signs 23 0x87a18791973171949174819397839873917387a197318190917497839810917497839830807387a187a3a3717031)) = box27686_30_gram1312_run0 := by decide +kernel

private theorem box27686_30_gram1312_run : box27686_30_gram1310_right.bind (run row27686Orientation.signs 23 0x87a18791973171949174819397839873917387a197318190917497839810917497839830807387a187a3a3717031) = box27686_30_gram1312_run0 :=
  box27686_30_gram1312_run0_eq

def box27686_30_gram1312 : Tree 12 := .close 23 0x87a18791973171949174819397839873917387a197318190917497839810917497839830807387a187a3a3717031
private theorem box27686_30_gram1312_checked : box27686_30_gram1312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1310_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1312_run (by decide +kernel)

def box27686_30_gram1310 : Tree 12 := .split 1 0xa471 3 7 (33540154705774) box27686_30_gram1311 box27686_30_gram1312
private theorem box27686_30_gram1310_checked : box27686_30_gram1310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1308_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1310_run box27686_30_gram1310_left_eq box27686_30_gram1310_right_eq box27686_30_gram1311_checked box27686_30_gram1312_checked

def box27686_30_gram1308 : Tree 12 := .split 0 0x0 1 7 (-95592057053141) box27686_30_gram1309 box27686_30_gram1310
private theorem box27686_30_gram1308_checked : box27686_30_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1307_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1308_run box27686_30_gram1308_left_eq box27686_30_gram1308_right_eq box27686_30_gram1309_checked box27686_30_gram1310_checked

private def box27686_30_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1307_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_30_gram1313_run0 : Option (Grid 12) := box27686_30_gram1313_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1313_run0_eq : (box27686_30_gram1307_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_30_gram1313_run0 := by decide +kernel

private theorem box27686_30_gram1313_run : box27686_30_gram1307_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_30_gram1313_run0 :=
  box27686_30_gram1313_run0_eq

private def box27686_30_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1313_run0 0 0 1 7 (-95592057053141) false).map Grid.toRows)
private def box27686_30_gram1313_left : Option (Grid 12) := box27686_30_gram1313_leftRows.map Grid.ofRows
private theorem box27686_30_gram1313_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1313_run0 0 0 1 7 (-95592057053141) false = box27686_30_gram1313_left := by decide +kernel

private def box27686_30_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1313_run0 0 0 1 7 (-95592057053141) true).map Grid.toRows)
private def box27686_30_gram1313_right : Option (Grid 12) := box27686_30_gram1313_rightRows.map Grid.ofRows
private theorem box27686_30_gram1313_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1313_run0 0 0 1 7 (-95592057053141) true = box27686_30_gram1313_right := by decide +kernel

private def box27686_30_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1313_left.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a4717031))).map Grid.toRows)
private def box27686_30_gram1314_run0 : Option (Grid 12) := box27686_30_gram1314_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1314_run0_eq : (box27686_30_gram1313_left.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a4717031)) = box27686_30_gram1314_run0 := by decide +kernel

private theorem box27686_30_gram1314_run : box27686_30_gram1313_left.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a4717031) = box27686_30_gram1314_run0 :=
  box27686_30_gram1314_run0_eq

private def box27686_30_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1314_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
private def box27686_30_gram1314_left : Option (Grid 12) := box27686_30_gram1314_leftRows.map Grid.ofRows
private theorem box27686_30_gram1314_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1314_run0 0 0 3 7 (33540154705774) false = box27686_30_gram1314_left := by decide +kernel

private def box27686_30_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1314_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
private def box27686_30_gram1314_right : Option (Grid 12) := box27686_30_gram1314_rightRows.map Grid.ofRows
private theorem box27686_30_gram1314_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1314_run0 0 0 3 7 (33540154705774) true = box27686_30_gram1314_right := by decide +kernel

private def box27686_30_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1314_left.bind (run row27686Orientation.signs 10 0x9871974087a39741a34140319173914343717031))).map Grid.toRows)
private def box27686_30_gram1315_run0 : Option (Grid 12) := box27686_30_gram1315_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1315_run0_eq : (box27686_30_gram1314_left.bind (run row27686Orientation.signs 10 0x9871974087a39741a34140319173914343717031)) = box27686_30_gram1315_run0 := by decide +kernel

private theorem box27686_30_gram1315_run : box27686_30_gram1314_left.bind (run row27686Orientation.signs 10 0x9871974087a39741a34140319173914343717031) = box27686_30_gram1315_run0 :=
  box27686_30_gram1315_run0_eq

private def box27686_30_gram1315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1315_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1315_left : Option (Grid 12) := box27686_30_gram1315_leftRows.map Grid.ofRows
private theorem box27686_30_gram1315_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1315_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1315_left := by decide +kernel

private def box27686_30_gram1315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1315_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1315_right : Option (Grid 12) := box27686_30_gram1315_rightRows.map Grid.ofRows
private theorem box27686_30_gram1315_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1315_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1315_right := by decide +kernel

private def box27686_30_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1315_left.bind (run row27686Orientation.signs 23 0x80a780a4a094a493a98384718741a34198a084a08490a940984084a58493a9838573a073807387a185a154a1a471))).map Grid.toRows)
private def box27686_30_gram1316_run0 : Option (Grid 12) := box27686_30_gram1316_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1316_run0_eq : (box27686_30_gram1315_left.bind (run row27686Orientation.signs 23 0x80a780a4a094a493a98384718741a34198a084a08490a940984084a58493a9838573a073807387a185a154a1a471)) = box27686_30_gram1316_run0 := by decide +kernel

private theorem box27686_30_gram1316_run : box27686_30_gram1315_left.bind (run row27686Orientation.signs 23 0x80a780a4a094a493a98384718741a34198a084a08490a940984084a58493a9838573a073807387a185a154a1a471) = box27686_30_gram1316_run0 :=
  box27686_30_gram1316_run0_eq

def box27686_30_gram1316 : Tree 12 := .close 23 0x80a780a4a094a493a98384718741a34198a084a08490a940984084a58493a9838573a073807387a185a154a1a471
private theorem box27686_30_gram1316_checked : box27686_30_gram1316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1315_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1316_run (by decide +kernel)

private def box27686_30_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1315_right.bind (run row27686Orientation.signs 23 0x9731719491749783917387a181939783987391739810917497a387a3a98380739871a341a94087a3a073a471a341))).map Grid.toRows)
private def box27686_30_gram1317_run0 : Option (Grid 12) := box27686_30_gram1317_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1317_run0_eq : (box27686_30_gram1315_right.bind (run row27686Orientation.signs 23 0x9731719491749783917387a181939783987391739810917497a387a3a98380739871a341a94087a3a073a471a341)) = box27686_30_gram1317_run0 := by decide +kernel

private theorem box27686_30_gram1317_run : box27686_30_gram1315_right.bind (run row27686Orientation.signs 23 0x9731719491749783917387a181939783987391739810917497a387a3a98380739871a341a94087a3a073a471a341) = box27686_30_gram1317_run0 :=
  box27686_30_gram1317_run0_eq

def box27686_30_gram1317 : Tree 12 := .close 23 0x9731719491749783917387a181939783987391739810917497a387a3a98380739871a341a94087a3a073a471a341
private theorem box27686_30_gram1317_checked : box27686_30_gram1317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1315_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1317_run (by decide +kernel)

def box27686_30_gram1315 : Tree 12 := .split 10 0x9871974087a39741a34140319173914343717031 1 10 (108467895340888) box27686_30_gram1316 box27686_30_gram1317
private theorem box27686_30_gram1315_checked : box27686_30_gram1315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1314_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1315_run box27686_30_gram1315_left_eq box27686_30_gram1315_right_eq box27686_30_gram1316_checked box27686_30_gram1317_checked

private def box27686_30_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1314_right.bind (run row27686Orientation.signs 17 0x984084a08430849380739871a940974087a3a0739741a34140319173914343717031))).map Grid.toRows)
private def box27686_30_gram1318_run0 : Option (Grid 12) := box27686_30_gram1318_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1318_run0_eq : (box27686_30_gram1314_right.bind (run row27686Orientation.signs 17 0x984084a08430849380739871a940974087a3a0739741a34140319173914343717031)) = box27686_30_gram1318_run0 := by decide +kernel

private theorem box27686_30_gram1318_run : box27686_30_gram1314_right.bind (run row27686Orientation.signs 17 0x984084a08430849380739871a940974087a3a0739741a34140319173914343717031) = box27686_30_gram1318_run0 :=
  box27686_30_gram1318_run0_eq

private def box27686_30_gram1318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1318_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1318_left : Option (Grid 12) := box27686_30_gram1318_leftRows.map Grid.ofRows
private theorem box27686_30_gram1318_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1318_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1318_left := by decide +kernel

private def box27686_30_gram1318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1318_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1318_right : Option (Grid 12) := box27686_30_gram1318_rightRows.map Grid.ofRows
private theorem box27686_30_gram1318_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1318_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1318_right := by decide +kernel

private def box27686_30_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1318_left.bind (run row27686Orientation.signs 4 0x97319174978387a1))).map Grid.toRows)
private def box27686_30_gram1319_run0 : Option (Grid 12) := box27686_30_gram1319_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1319_run0_eq : (box27686_30_gram1318_left.bind (run row27686Orientation.signs 4 0x97319174978387a1)) = box27686_30_gram1319_run0 := by decide +kernel

private theorem box27686_30_gram1319_run : box27686_30_gram1318_left.bind (run row27686Orientation.signs 4 0x97319174978387a1) = box27686_30_gram1319_run0 :=
  box27686_30_gram1319_run0_eq

def box27686_30_gram1319 : Tree 12 := .close 4 0x97319174978387a1
private theorem box27686_30_gram1319_checked : box27686_30_gram1319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1318_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1319_run (by decide +kernel)

private def box27686_30_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1318_right.bind (run row27686Orientation.signs 19 0x807387a1809191a48193a98398739173a341a490a940917497a387a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_30_gram1320_run0 : Option (Grid 12) := box27686_30_gram1320_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1320_run0_eq : (box27686_30_gram1318_right.bind (run row27686Orientation.signs 19 0x807387a1809191a48193a98398739173a341a490a940917497a387a3a983a073a471a051a341)) = box27686_30_gram1320_run0 := by decide +kernel

private theorem box27686_30_gram1320_run : box27686_30_gram1318_right.bind (run row27686Orientation.signs 19 0x807387a1809191a48193a98398739173a341a490a940917497a387a3a983a073a471a051a341) = box27686_30_gram1320_run0 :=
  box27686_30_gram1320_run0_eq

def box27686_30_gram1320 : Tree 12 := .close 19 0x807387a1809191a48193a98398739173a341a490a940917497a387a3a983a073a471a051a341
private theorem box27686_30_gram1320_checked : box27686_30_gram1320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1318_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1320_run (by decide +kernel)

def box27686_30_gram1318 : Tree 12 := .split 17 0x984084a08430849380739871a940974087a3a0739741a34140319173914343717031 1 10 (108467895340888) box27686_30_gram1319 box27686_30_gram1320
private theorem box27686_30_gram1318_checked : box27686_30_gram1318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1314_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1318_run box27686_30_gram1318_left_eq box27686_30_gram1318_right_eq box27686_30_gram1319_checked box27686_30_gram1320_checked

def box27686_30_gram1314 : Tree 12 := .split 7 0x4351a051507375a154a1a4717031 3 7 (33540154705774) box27686_30_gram1315 box27686_30_gram1318
private theorem box27686_30_gram1314_checked : box27686_30_gram1314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1313_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1314_run box27686_30_gram1314_left_eq box27686_30_gram1314_right_eq box27686_30_gram1315_checked box27686_30_gram1318_checked

private def box27686_30_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1313_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031))).map Grid.toRows)
private def box27686_30_gram1321_run0 : Option (Grid 12) := box27686_30_gram1321_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1321_run0_eq : (box27686_30_gram1313_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031)) = box27686_30_gram1321_run0 := by decide +kernel

private theorem box27686_30_gram1321_run : box27686_30_gram1313_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031) = box27686_30_gram1321_run0 :=
  box27686_30_gram1321_run0_eq

private def box27686_30_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1321_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
private def box27686_30_gram1321_left : Option (Grid 12) := box27686_30_gram1321_leftRows.map Grid.ofRows
private theorem box27686_30_gram1321_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1321_run0 0 0 3 7 (33540154705774) false = box27686_30_gram1321_left := by decide +kernel

private def box27686_30_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1321_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
private def box27686_30_gram1321_right : Option (Grid 12) := box27686_30_gram1321_rightRows.map Grid.ofRows
private theorem box27686_30_gram1321_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1321_run0 0 0 3 7 (33540154705774) true = box27686_30_gram1321_right := by decide +kernel

private def box27686_30_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1321_left.bind (run row27686Orientation.signs 9 0x87a3a341403192309143a371437170313270))).map Grid.toRows)
private def box27686_30_gram1322_run0 : Option (Grid 12) := box27686_30_gram1322_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1322_run0_eq : (box27686_30_gram1321_left.bind (run row27686Orientation.signs 9 0x87a3a341403192309143a371437170313270)) = box27686_30_gram1322_run0 := by decide +kernel

private theorem box27686_30_gram1322_run : box27686_30_gram1321_left.bind (run row27686Orientation.signs 9 0x87a3a341403192309143a371437170313270) = box27686_30_gram1322_run0 :=
  box27686_30_gram1322_run0_eq

private def box27686_30_gram1322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1322_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1322_left : Option (Grid 12) := box27686_30_gram1322_leftRows.map Grid.ofRows
private theorem box27686_30_gram1322_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1322_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1322_left := by decide +kernel

private def box27686_30_gram1322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1322_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1322_right : Option (Grid 12) := box27686_30_gram1322_rightRows.map Grid.ofRows
private theorem box27686_30_gram1322_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1322_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1322_right := by decide +kernel

private def box27686_30_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1322_left.bind (run row27686Orientation.signs 20 0xa9409810917497839810917497839840849384a098408493a073a34198108473807387a1a471a371))).map Grid.toRows)
private def box27686_30_gram1323_run0 : Option (Grid 12) := box27686_30_gram1323_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1323_run0_eq : (box27686_30_gram1322_left.bind (run row27686Orientation.signs 20 0xa9409810917497839810917497839840849384a098408493a073a34198108473807387a1a471a371)) = box27686_30_gram1323_run0 := by decide +kernel

private theorem box27686_30_gram1323_run : box27686_30_gram1322_left.bind (run row27686Orientation.signs 20 0xa9409810917497839810917497839840849384a098408493a073a34198108473807387a1a471a371) = box27686_30_gram1323_run0 :=
  box27686_30_gram1323_run0_eq

private def box27686_30_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1323_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram1323_left : Option (Grid 12) := box27686_30_gram1323_leftRows.map Grid.ofRows
private theorem box27686_30_gram1323_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1323_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram1323_left := by decide +kernel

private def box27686_30_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1323_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram1323_right : Option (Grid 12) := box27686_30_gram1323_rightRows.map Grid.ofRows
private theorem box27686_30_gram1323_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1323_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram1323_right := by decide +kernel

private def box27686_30_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1323_left.bind (run row27686Orientation.signs 15 0x807387a180918190981091a490a4a9839173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram1324_run0 : Option (Grid 12) := box27686_30_gram1324_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1324_run0_eq : (box27686_30_gram1323_left.bind (run row27686Orientation.signs 15 0x807387a180918190981091a490a4a9839173a073807387a1a471a3717031)) = box27686_30_gram1324_run0 := by decide +kernel

private theorem box27686_30_gram1324_run : box27686_30_gram1323_left.bind (run row27686Orientation.signs 15 0x807387a180918190981091a490a4a9839173a073807387a1a471a3717031) = box27686_30_gram1324_run0 :=
  box27686_30_gram1324_run0_eq

def box27686_30_gram1324 : Tree 12 := .close 15 0x807387a180918190981091a490a4a9839173a073807387a1a471a3717031
private theorem box27686_30_gram1324_checked : box27686_30_gram1324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1323_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1324_run (by decide +kernel)

private def box27686_30_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1323_right.bind (run row27686Orientation.signs 32 0xa981a971973181909810719491749783908398739173807387a18091917497839173817387a187419740817387a184a187419731403184a0849397838173a073807387a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1325_run0 : Option (Grid 12) := box27686_30_gram1325_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1325_run0_eq : (box27686_30_gram1323_right.bind (run row27686Orientation.signs 32 0xa981a971973181909810719491749783908398739173807387a18091917497839173817387a187419740817387a184a187419731403184a0849397838173a073807387a1a471a37143717031)) = box27686_30_gram1325_run0 := by decide +kernel

private def box27686_30_gram1325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1325_run0.bind (run row27686Orientation.signs 6 0xa981a9719731819098107194))).map Grid.toRows)
private def box27686_30_gram1325_run32 : Option (Grid 12) := box27686_30_gram1325_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1325_run32_eq : (box27686_30_gram1325_run0.bind (run row27686Orientation.signs 6 0xa981a9719731819098107194)) = box27686_30_gram1325_run32 := by decide +kernel

private theorem box27686_30_gram1325_run : box27686_30_gram1323_right.bind (run row27686Orientation.signs 38 0xa981a971973181909810719491749783908398739173807387a18091917497839173817387a187419740817387a184a187419731403184a0849397838173a073807387a1a471a37143717031) = box27686_30_gram1325_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa981a971973181909810719491749783908398739173807387a18091917497839173817387a187419740817387a184a187419731403184a0849397838173a073807387a1a471a37143717031 box27686_30_gram1325_run0_eq (box27686_30_gram1325_run32_eq)

def box27686_30_gram1325 : Tree 12 := .close 38 0xa981a971973181909810719491749783908398739173807387a18091917497839173817387a187419740817387a184a187419731403184a0849397838173a073807387a1a471a37143717031
private theorem box27686_30_gram1325_checked : box27686_30_gram1325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1323_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1325_run (by decide +kernel)

def box27686_30_gram1323 : Tree 12 := .split 20 0xa9409810917497839810917497839840849384a098408493a073a34198108473807387a1a471a371 1 7 (-84639442869885) box27686_30_gram1324 box27686_30_gram1325
private theorem box27686_30_gram1323_checked : box27686_30_gram1323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1322_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1323_run box27686_30_gram1323_left_eq box27686_30_gram1323_right_eq box27686_30_gram1324_checked box27686_30_gram1325_checked

private def box27686_30_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1322_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_30_gram1326_run0 : Option (Grid 12) := box27686_30_gram1326_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1326_run0_eq : (box27686_30_gram1322_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_30_gram1326_run0 := by decide +kernel

private theorem box27686_30_gram1326_run : box27686_30_gram1322_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_30_gram1326_run0 :=
  box27686_30_gram1326_run0_eq

private def box27686_30_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1326_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram1326_left : Option (Grid 12) := box27686_30_gram1326_leftRows.map Grid.ofRows
private theorem box27686_30_gram1326_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1326_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram1326_left := by decide +kernel

private def box27686_30_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1326_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram1326_right : Option (Grid 12) := box27686_30_gram1326_rightRows.map Grid.ofRows
private theorem box27686_30_gram1326_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1326_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram1326_right := by decide +kernel

private def box27686_30_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1326_left.bind (run row27686Orientation.signs 26 0x40a880a4a0948493a9839873a0738073a0918091974091a4917497a387a3a983a3414031a9409810a07380739143a47143717031))).map Grid.toRows)
private def box27686_30_gram1327_run0 : Option (Grid 12) := box27686_30_gram1327_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1327_run0_eq : (box27686_30_gram1326_left.bind (run row27686Orientation.signs 26 0x40a880a4a0948493a9839873a0738073a0918091974091a4917497a387a3a983a3414031a9409810a07380739143a47143717031)) = box27686_30_gram1327_run0 := by decide +kernel

private theorem box27686_30_gram1327_run : box27686_30_gram1326_left.bind (run row27686Orientation.signs 26 0x40a880a4a0948493a9839873a0738073a0918091974091a4917497a387a3a983a3414031a9409810a07380739143a47143717031) = box27686_30_gram1327_run0 :=
  box27686_30_gram1327_run0_eq

def box27686_30_gram1327 : Tree 12 := .close 26 0x40a880a4a0948493a9839873a0738073a0918091974091a4917497a387a3a983a3414031a9409810a07380739143a47143717031
private theorem box27686_30_gram1327_checked : box27686_30_gram1327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1326_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1327_run (by decide +kernel)

private def box27686_30_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1326_right.bind (run row27686Orientation.signs 32 0xb398b198917481939783917387a190319840b1849174978391738173807387a18091847187419031917497839173817387a19783817387a18741817387a18741817387a1817387a18741b794b1939783817387a18741b39898a3817387418493a98398738173a073a051705150415031a9409840974087a3847154715371a3419731403184a787a3a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1328_run0 : Option (Grid 12) := box27686_30_gram1328_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1328_run0_eq : (box27686_30_gram1326_right.bind (run row27686Orientation.signs 32 0xb398b198917481939783917387a190319840b1849174978391738173807387a18091847187419031917497839173817387a19783817387a18741817387a18741817387a1817387a18741b794b1939783817387a18741b39898a3817387418493a98398738173a073a051705150415031a9409840974087a3847154715371a3419731403184a787a3a0738073914387a175a1a471a37143717031)) = box27686_30_gram1328_run0 := by decide +kernel

private def box27686_30_gram1328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1328_run0.bind (run row27686Orientation.signs 32 0xb398b198917481939783917387a190319840b1849174978391738173807387a18091847187419031917497839173817387a19783817387a18741817387a18741817387a1817387a18741b794b1939783817387a18741b39898a3))).map Grid.toRows)
private def box27686_30_gram1328_run32 : Option (Grid 12) := box27686_30_gram1328_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1328_run32_eq : (box27686_30_gram1328_run0.bind (run row27686Orientation.signs 32 0xb398b198917481939783917387a190319840b1849174978391738173807387a18091847187419031917497839173817387a19783817387a18741817387a18741817387a1817387a18741b794b1939783817387a18741b39898a3)) = box27686_30_gram1328_run32 := by decide +kernel

private def box27686_30_gram1328_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1328_run32.bind (run row27686Orientation.signs 13 0xb398b198917481939783917387a190319840b184917497839173))).map Grid.toRows)
private def box27686_30_gram1328_run64 : Option (Grid 12) := box27686_30_gram1328_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1328_run64_eq : (box27686_30_gram1328_run32.bind (run row27686Orientation.signs 13 0xb398b198917481939783917387a190319840b184917497839173)) = box27686_30_gram1328_run64 := by decide +kernel

private theorem box27686_30_gram1328_run : box27686_30_gram1326_right.bind (run row27686Orientation.signs 77 0xb398b198917481939783917387a190319840b1849174978391738173807387a18091847187419031917497839173817387a19783817387a18741817387a18741817387a1817387a18741b794b1939783817387a18741b39898a3817387418493a98398738173a073a051705150415031a9409840974087a3847154715371a3419731403184a787a3a0738073914387a175a1a471a37143717031) = box27686_30_gram1328_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0xb398b198917481939783917387a190319840b1849174978391738173807387a18091847187419031917497839173817387a19783817387a18741817387a18741817387a1817387a18741b794b1939783817387a18741b39898a3817387418493a98398738173a073a051705150415031a9409840974087a3847154715371a3419731403184a787a3a0738073914387a175a1a471a37143717031 box27686_30_gram1328_run0_eq (run_from_eq row27686Orientation.signs 32 13 0xb398b198917481939783917387a190319840b1849174978391738173807387a18091847187419031917497839173817387a19783817387a18741817387a18741817387a1817387a18741b794b1939783817387a18741b39898a3 box27686_30_gram1328_run32_eq (box27686_30_gram1328_run64_eq))

private def box27686_30_gram1328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1328_run64 0 0 3 7 (27674355206101) false).map Grid.toRows)
private def box27686_30_gram1328_left : Option (Grid 12) := box27686_30_gram1328_leftRows.map Grid.ofRows
private theorem box27686_30_gram1328_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1328_run64 0 0 3 7 (27674355206101) false = box27686_30_gram1328_left := by decide +kernel

private def box27686_30_gram1328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1328_run64 0 0 3 7 (27674355206101) true).map Grid.toRows)
private def box27686_30_gram1328_right : Option (Grid 12) := box27686_30_gram1328_rightRows.map Grid.ofRows
private theorem box27686_30_gram1328_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1328_run64 0 0 3 7 (27674355206101) true = box27686_30_gram1328_right := by decide +kernel

private def box27686_30_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1328_left.bind (run row27686Orientation.signs 31 0x735252b6b573b273b792973192a03270a940b398b785b265917498a392a3a9839783b5738573a2735273a07387a1b7818571a3715371874170313270a940))).map Grid.toRows)
private def box27686_30_gram1329_run0 : Option (Grid 12) := box27686_30_gram1329_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1329_run0_eq : (box27686_30_gram1328_left.bind (run row27686Orientation.signs 31 0x735252b6b573b273b792973192a03270a940b398b785b265917498a392a3a9839783b5738573a2735273a07387a1b7818571a3715371874170313270a940)) = box27686_30_gram1329_run0 := by decide +kernel

private theorem box27686_30_gram1329_run : box27686_30_gram1328_left.bind (run row27686Orientation.signs 31 0x735252b6b573b273b792973192a03270a940b398b785b265917498a392a3a9839783b5738573a2735273a07387a1b7818571a3715371874170313270a940) = box27686_30_gram1329_run0 :=
  box27686_30_gram1329_run0_eq

def box27686_30_gram1329 : Tree 12 := .close 31 0x735252b6b573b273b792973192a03270a940b398b785b265917498a392a3a9839783b5738573a2735273a07387a1b7818571a3715371874170313270a940
private theorem box27686_30_gram1329_checked : box27686_30_gram1329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1328_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1329_run (by decide +kernel)

private def box27686_30_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1328_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273b79287a184a1b48187419731423192a03270a940b398b198b785b265b184917492a384938193a98397839873b5738573a273527391732173a07387a1b7818571a3714371973170313270a940))).map Grid.toRows)
private def box27686_30_gram1330_run0 : Option (Grid 12) := box27686_30_gram1330_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1330_run0_eq : (box27686_30_gram1328_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273b79287a184a1b48187419731423192a03270a940b398b198b785b265b184917492a384938193a98397839873b5738573a273527391732173a07387a1b7818571a3714371973170313270a940)) = box27686_30_gram1330_run0 := by decide +kernel

private def box27686_30_gram1330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1330_run0.bind (run row27686Orientation.signs 12 0x52b6b284b573b27382735273b79287a184a1b48187419731))).map Grid.toRows)
private def box27686_30_gram1330_run32 : Option (Grid 12) := box27686_30_gram1330_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1330_run32_eq : (box27686_30_gram1330_run0.bind (run row27686Orientation.signs 12 0x52b6b284b573b27382735273b79287a184a1b48187419731)) = box27686_30_gram1330_run32 := by decide +kernel

private theorem box27686_30_gram1330_run : box27686_30_gram1328_right.bind (run row27686Orientation.signs 44 0x52b6b284b573b27382735273b79287a184a1b48187419731423192a03270a940b398b198b785b265b184917492a384938193a98397839873b5738573a273527391732173a07387a1b7818571a3714371973170313270a940) = box27686_30_gram1330_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b284b573b27382735273b79287a184a1b48187419731423192a03270a940b398b198b785b265b184917492a384938193a98397839873b5738573a273527391732173a07387a1b7818571a3714371973170313270a940 box27686_30_gram1330_run0_eq (box27686_30_gram1330_run32_eq)

def box27686_30_gram1330 : Tree 12 := .close 44 0x52b6b284b573b27382735273b79287a184a1b48187419731423192a03270a940b398b198b785b265b184917492a384938193a98397839873b5738573a273527391732173a07387a1b7818571a3714371973170313270a940
private theorem box27686_30_gram1330_checked : box27686_30_gram1330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1328_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1330_run (by decide +kernel)

def box27686_30_gram1328 : Tree 12 := .split 77 0xb398b198917481939783917387a190319840b1849174978391738173807387a18091847187419031917497839173817387a19783817387a18741817387a18741817387a1817387a18741b794b1939783817387a18741b39898a3817387418493a98398738173a073a051705150415031a9409840974087a3847154715371a3419731403184a787a3a0738073914387a175a1a471a37143717031 3 7 (27674355206101) box27686_30_gram1329 box27686_30_gram1330
private theorem box27686_30_gram1328_checked : box27686_30_gram1328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1326_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1328_run box27686_30_gram1328_left_eq box27686_30_gram1328_right_eq box27686_30_gram1329_checked box27686_30_gram1330_checked

def box27686_30_gram1326 : Tree 12 := .split 2 0x87a3a341 1 7 (-84639442869885) box27686_30_gram1327 box27686_30_gram1328
private theorem box27686_30_gram1326_checked : box27686_30_gram1326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1322_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1326_run box27686_30_gram1326_left_eq box27686_30_gram1326_right_eq box27686_30_gram1327_checked box27686_30_gram1328_checked

def box27686_30_gram1322 : Tree 12 := .split 9 0x87a3a341403192309143a371437170313270 1 10 (108467895340888) box27686_30_gram1323 box27686_30_gram1326
private theorem box27686_30_gram1322_checked : box27686_30_gram1322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1321_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1322_run box27686_30_gram1322_left_eq box27686_30_gram1322_right_eq box27686_30_gram1323_checked box27686_30_gram1326_checked

private def box27686_30_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1321_right.bind (run row27686Orientation.signs 4 0x4031914343717031))).map Grid.toRows)
private def box27686_30_gram1331_run0 : Option (Grid 12) := box27686_30_gram1331_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1331_run0_eq : (box27686_30_gram1321_right.bind (run row27686Orientation.signs 4 0x4031914343717031)) = box27686_30_gram1331_run0 := by decide +kernel

private theorem box27686_30_gram1331_run : box27686_30_gram1321_right.bind (run row27686Orientation.signs 4 0x4031914343717031) = box27686_30_gram1331_run0 :=
  box27686_30_gram1331_run0_eq

private def box27686_30_gram1331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1331_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1331_left : Option (Grid 12) := box27686_30_gram1331_leftRows.map Grid.ofRows
private theorem box27686_30_gram1331_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1331_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1331_left := by decide +kernel

private def box27686_30_gram1331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1331_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1331_right : Option (Grid 12) := box27686_30_gram1331_rightRows.map Grid.ofRows
private theorem box27686_30_gram1331_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1331_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1331_right := by decide +kernel

private def box27686_30_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1331_left.bind (run row27686Orientation.signs 32 0x7193978387a1917481939783917387a198109174819397839873807387a181939873917397319810917497839840849384a098308473a073807387a1a34187a3a471a371))).map Grid.toRows)
private def box27686_30_gram1332_run0 : Option (Grid 12) := box27686_30_gram1332_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1332_run0_eq : (box27686_30_gram1331_left.bind (run row27686Orientation.signs 32 0x7193978387a1917481939783917387a198109174819397839873807387a181939873917397319810917497839840849384a098308473a073807387a1a34187a3a471a371)) = box27686_30_gram1332_run0 := by decide +kernel

private def box27686_30_gram1332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1332_run0.bind (run row27686Orientation.signs 2 0x71939783))).map Grid.toRows)
private def box27686_30_gram1332_run32 : Option (Grid 12) := box27686_30_gram1332_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1332_run32_eq : (box27686_30_gram1332_run0.bind (run row27686Orientation.signs 2 0x71939783)) = box27686_30_gram1332_run32 := by decide +kernel

private theorem box27686_30_gram1332_run : box27686_30_gram1331_left.bind (run row27686Orientation.signs 34 0x7193978387a1917481939783917387a198109174819397839873807387a181939873917397319810917497839840849384a098308473a073807387a1a34187a3a471a371) = box27686_30_gram1332_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7193978387a1917481939783917387a198109174819397839873807387a181939873917397319810917497839840849384a098308473a073807387a1a34187a3a471a371 box27686_30_gram1332_run0_eq (box27686_30_gram1332_run32_eq)

def box27686_30_gram1332 : Tree 12 := .close 34 0x7193978387a1917481939783917387a198109174819397839873807387a181939873917397319810917497839840849384a098308473a073807387a1a34187a3a471a371
private theorem box27686_30_gram1332_checked : box27686_30_gram1332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1331_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1332_run (by decide +kernel)

private theorem box27686_30_gram1333_run : box27686_30_gram1331_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1331_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1331_right

private def box27686_30_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1331_right 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram1333_left : Option (Grid 12) := box27686_30_gram1333_leftRows.map Grid.ofRows
private theorem box27686_30_gram1333_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1331_right 0 0 1 7 (-84639442869885) false = box27686_30_gram1333_left := by decide +kernel

private def box27686_30_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1331_right 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram1333_right : Option (Grid 12) := box27686_30_gram1333_rightRows.map Grid.ofRows
private theorem box27686_30_gram1333_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1331_right 0 0 1 7 (-84639442869885) true = box27686_30_gram1333_right := by decide +kernel

private def box27686_30_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1333_left.bind (run row27686Orientation.signs 15 0xa094a9839873a0739871a3414031974087a39143a471a371437197317031))).map Grid.toRows)
private def box27686_30_gram1334_run0 : Option (Grid 12) := box27686_30_gram1334_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1334_run0_eq : (box27686_30_gram1333_left.bind (run row27686Orientation.signs 15 0xa094a9839873a0739871a3414031974087a39143a471a371437197317031)) = box27686_30_gram1334_run0 := by decide +kernel

private theorem box27686_30_gram1334_run : box27686_30_gram1333_left.bind (run row27686Orientation.signs 15 0xa094a9839873a0739871a3414031974087a39143a471a371437197317031) = box27686_30_gram1334_run0 :=
  box27686_30_gram1334_run0_eq

def box27686_30_gram1334 : Tree 12 := .close 15 0xa094a9839873a0739871a3414031974087a39143a471a371437197317031
private theorem box27686_30_gram1334_checked : box27686_30_gram1334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1333_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1334_run (by decide +kernel)

private def box27686_30_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1333_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28187413270b398b198b2657094b1849174819397839873b2738273917387a184a1b781b57197319031b398b198917481939783917387a1b78187419840b198b794b1849174b19381939783527391732173807387a184a1874190313270b398917498a384938193a98397839873a94097409140981087a3a073807353717051a34150419731403187a3914375a154a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1335_run0 : Option (Grid 12) := box27686_30_gram1335_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1335_run0_eq : (box27686_30_gram1333_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28187413270b398b198b2657094b1849174819397839873b2738273917387a184a1b781b57197319031b398b198917481939783917387a1b78187419840b198b794b1849174b19381939783527391732173807387a184a1874190313270b398917498a384938193a98397839873a94097409140981087a3a073807353717051a34150419731403187a3914375a154a1a471a37143717031)) = box27686_30_gram1335_run0 := by decide +kernel

private def box27686_30_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1335_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28187413270b398b198b2657094b1849174819397839873b2738273917387a184a1b781b57197319031b398b198917481939783917387a1b78187419840b198b794b1849174b19381939783527391732173807387a184a1))).map Grid.toRows)
private def box27686_30_gram1335_run32 : Option (Grid 12) := box27686_30_gram1335_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1335_run32_eq : (box27686_30_gram1335_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28187413270b398b198b2657094b1849174819397839873b2738273917387a184a1b781b57197319031b398b198917481939783917387a1b78187419840b198b794b1849174b19381939783527391732173807387a184a1)) = box27686_30_gram1335_run32 := by decide +kernel

private def box27686_30_gram1335_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1335_run32.bind (run row27686Orientation.signs 19 0xb265b573b273b753b562b732b781b28187413270b398b198b2657094b1849174819397839873))).map Grid.toRows)
private def box27686_30_gram1335_run64 : Option (Grid 12) := box27686_30_gram1335_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1335_run64_eq : (box27686_30_gram1335_run32.bind (run row27686Orientation.signs 19 0xb265b573b273b753b562b732b781b28187413270b398b198b2657094b1849174819397839873)) = box27686_30_gram1335_run64 := by decide +kernel

private theorem box27686_30_gram1335_run : box27686_30_gram1333_right.bind (run row27686Orientation.signs 83 0xb265b573b273b753b562b732b781b28187413270b398b198b2657094b1849174819397839873b2738273917387a184a1b781b57197319031b398b198917481939783917387a1b78187419840b198b794b1849174b19381939783527391732173807387a184a1874190313270b398917498a384938193a98397839873a94097409140981087a3a073807353717051a34150419731403187a3914375a154a1a471a37143717031) = box27686_30_gram1335_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb265b573b273b753b562b732b781b28187413270b398b198b2657094b1849174819397839873b2738273917387a184a1b781b57197319031b398b198917481939783917387a1b78187419840b198b794b1849174b19381939783527391732173807387a184a1874190313270b398917498a384938193a98397839873a94097409140981087a3a073807353717051a34150419731403187a3914375a154a1a471a37143717031 box27686_30_gram1335_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb265b573b273b753b562b732b781b28187413270b398b198b2657094b1849174819397839873b2738273917387a184a1b781b57197319031b398b198917481939783917387a1b78187419840b198b794b1849174b19381939783527391732173807387a184a1 box27686_30_gram1335_run32_eq (box27686_30_gram1335_run64_eq))

def box27686_30_gram1335 : Tree 12 := .close 83 0xb265b573b273b753b562b732b781b28187413270b398b198b2657094b1849174819397839873b2738273917387a184a1b781b57197319031b398b198917481939783917387a1b78187419840b198b794b1849174b19381939783527391732173807387a184a1874190313270b398917498a384938193a98397839873a94097409140981087a3a073807353717051a34150419731403187a3914375a154a1a471a37143717031
private theorem box27686_30_gram1335_checked : box27686_30_gram1335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1333_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1335_run (by decide +kernel)

def box27686_30_gram1333 : Tree 12 := .split 0 0x0 1 7 (-84639442869885) box27686_30_gram1334 box27686_30_gram1335
private theorem box27686_30_gram1333_checked : box27686_30_gram1333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1331_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1333_run box27686_30_gram1333_left_eq box27686_30_gram1333_right_eq box27686_30_gram1334_checked box27686_30_gram1335_checked

def box27686_30_gram1331 : Tree 12 := .split 4 0x4031914343717031 1 10 (108467895340888) box27686_30_gram1332 box27686_30_gram1333
private theorem box27686_30_gram1331_checked : box27686_30_gram1331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1321_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1331_run box27686_30_gram1331_left_eq box27686_30_gram1331_right_eq box27686_30_gram1332_checked box27686_30_gram1333_checked

def box27686_30_gram1321 : Tree 12 := .split 4 0x43a7a471a3717031 3 7 (33540154705774) box27686_30_gram1322 box27686_30_gram1331
private theorem box27686_30_gram1321_checked : box27686_30_gram1321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1313_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1321_run box27686_30_gram1321_left_eq box27686_30_gram1321_right_eq box27686_30_gram1322_checked box27686_30_gram1331_checked

def box27686_30_gram1313 : Tree 12 := .split 2 0xa941a471 1 7 (-95592057053141) box27686_30_gram1314 box27686_30_gram1321
private theorem box27686_30_gram1313_checked : box27686_30_gram1313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1307_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1313_run box27686_30_gram1313_left_eq box27686_30_gram1313_right_eq box27686_30_gram1314_checked box27686_30_gram1321_checked

def box27686_30_gram1307 : Tree 12 := .split 0 0x0 1 10 (97240534856990) box27686_30_gram1308 box27686_30_gram1313
theorem box27686_30_gram1307_checked : box27686_30_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1306_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1307_run box27686_30_gram1307_left_eq box27686_30_gram1307_right_eq box27686_30_gram1308_checked box27686_30_gram1313_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
