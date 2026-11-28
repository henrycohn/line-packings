module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram1379_run : box27686_31_gram1378_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1378_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1378_left

private def box27686_31_gram1379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1378_left 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram1379_left : Option (Grid 12) := box27686_31_gram1379_leftRows.map Grid.ofRows
private theorem box27686_31_gram1379_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1378_left 0 0 1 10 (97653386698533) false = box27686_31_gram1379_left := by decide +kernel

private def box27686_31_gram1379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1378_left 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram1379_right : Option (Grid 12) := box27686_31_gram1379_rightRows.map Grid.ofRows
private theorem box27686_31_gram1379_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1378_left 0 0 1 10 (97653386698533) true = box27686_31_gram1379_right := by decide +kernel

private theorem box27686_31_gram1380_run : box27686_31_gram1379_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1379_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1379_left

private def box27686_31_gram1380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1379_left 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram1380_left : Option (Grid 12) := box27686_31_gram1380_leftRows.map Grid.ofRows
private theorem box27686_31_gram1380_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1379_left 0 0 1 7 (-95671894793167) false = box27686_31_gram1380_left := by decide +kernel

private def box27686_31_gram1380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1379_left 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram1380_right : Option (Grid 12) := box27686_31_gram1380_rightRows.map Grid.ofRows
private theorem box27686_31_gram1380_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1379_left 0 0 1 7 (-95671894793167) true = box27686_31_gram1380_right := by decide +kernel

private def box27686_31_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1380_left.bind (run row27686Orientation.signs 20 0x7193978387a18190981091749783984084a7807387a187a3a341403184934371435154a1a4717031))).map Grid.toRows)
private def box27686_31_gram1381_run0 : Option (Grid 12) := box27686_31_gram1381_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1381_run0_eq : (box27686_31_gram1380_left.bind (run row27686Orientation.signs 20 0x7193978387a18190981091749783984084a7807387a187a3a341403184934371435154a1a4717031)) = box27686_31_gram1381_run0 := by decide +kernel

private theorem box27686_31_gram1381_run : box27686_31_gram1380_left.bind (run row27686Orientation.signs 20 0x7193978387a18190981091749783984084a7807387a187a3a341403184934371435154a1a4717031) = box27686_31_gram1381_run0 :=
  box27686_31_gram1381_run0_eq

def box27686_31_gram1381 : Tree 12 := .close 20 0x7193978387a18190981091749783984084a7807387a187a3a341403184934371435154a1a4717031
private theorem box27686_31_gram1381_checked : box27686_31_gram1381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1380_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1381_run (by decide +kernel)

private def box27686_31_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1380_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_31_gram1382_run0 : Option (Grid 12) := box27686_31_gram1382_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1382_run0_eq : (box27686_31_gram1380_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_31_gram1382_run0 := by decide +kernel

private theorem box27686_31_gram1382_run : box27686_31_gram1380_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_31_gram1382_run0 :=
  box27686_31_gram1382_run0_eq

private def box27686_31_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1382_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
private def box27686_31_gram1382_left : Option (Grid 12) := box27686_31_gram1382_leftRows.map Grid.ofRows
private theorem box27686_31_gram1382_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1382_run0 0 0 3 7 (33953014083306) false = box27686_31_gram1382_left := by decide +kernel

private def box27686_31_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1382_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
private def box27686_31_gram1382_right : Option (Grid 12) := box27686_31_gram1382_rightRows.map Grid.ofRows
private theorem box27686_31_gram1382_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1382_run0 0 0 3 7 (33953014083306) true = box27686_31_gram1382_right := by decide +kernel

private def box27686_31_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1382_left.bind (run row27686Orientation.signs 27 0x981091749783807387a1819398739173809197319174978398408493847387a14031981081738073914387a1437143a787a3a3717031))).map Grid.toRows)
private def box27686_31_gram1383_run0 : Option (Grid 12) := box27686_31_gram1383_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1383_run0_eq : (box27686_31_gram1382_left.bind (run row27686Orientation.signs 27 0x981091749783807387a1819398739173809197319174978398408493847387a14031981081738073914387a1437143a787a3a3717031)) = box27686_31_gram1383_run0 := by decide +kernel

private theorem box27686_31_gram1383_run : box27686_31_gram1382_left.bind (run row27686Orientation.signs 27 0x981091749783807387a1819398739173809197319174978398408493847387a14031981081738073914387a1437143a787a3a3717031) = box27686_31_gram1383_run0 :=
  box27686_31_gram1383_run0_eq

def box27686_31_gram1383 : Tree 12 := .close 27 0x981091749783807387a1819398739173809197319174978398408493847387a14031981081738073914387a1437143a787a3a3717031
private theorem box27686_31_gram1383_checked : box27686_31_gram1383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1382_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1383_run (by decide +kernel)

private def box27686_31_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1382_right.bind (run row27686Orientation.signs 17 0x9174978387a1819391739810917497839810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram1384_run0 : Option (Grid 12) := box27686_31_gram1384_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1384_run0_eq : (box27686_31_gram1382_right.bind (run row27686Orientation.signs 17 0x9174978387a1819391739810917497839810917497839830807387a187a3a3717031)) = box27686_31_gram1384_run0 := by decide +kernel

private theorem box27686_31_gram1384_run : box27686_31_gram1382_right.bind (run row27686Orientation.signs 17 0x9174978387a1819391739810917497839810917497839830807387a187a3a3717031) = box27686_31_gram1384_run0 :=
  box27686_31_gram1384_run0_eq

def box27686_31_gram1384 : Tree 12 := .close 17 0x9174978387a1819391739810917497839810917497839830807387a187a3a3717031
private theorem box27686_31_gram1384_checked : box27686_31_gram1384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1382_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1384_run (by decide +kernel)

def box27686_31_gram1382 : Tree 12 := .split 1 0xa471 3 7 (33953014083306) box27686_31_gram1383 box27686_31_gram1384
private theorem box27686_31_gram1382_checked : box27686_31_gram1382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1380_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1382_run box27686_31_gram1382_left_eq box27686_31_gram1382_right_eq box27686_31_gram1383_checked box27686_31_gram1384_checked

def box27686_31_gram1380 : Tree 12 := .split 0 0x0 1 7 (-95671894793167) box27686_31_gram1381 box27686_31_gram1382
private theorem box27686_31_gram1380_checked : box27686_31_gram1380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1379_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1380_run box27686_31_gram1380_left_eq box27686_31_gram1380_right_eq box27686_31_gram1381_checked box27686_31_gram1382_checked

private def box27686_31_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1379_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_31_gram1385_run0 : Option (Grid 12) := box27686_31_gram1385_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1385_run0_eq : (box27686_31_gram1379_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_31_gram1385_run0 := by decide +kernel

private theorem box27686_31_gram1385_run : box27686_31_gram1379_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_31_gram1385_run0 :=
  box27686_31_gram1385_run0_eq

private def box27686_31_gram1385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1385_run0 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram1385_left : Option (Grid 12) := box27686_31_gram1385_leftRows.map Grid.ofRows
private theorem box27686_31_gram1385_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1385_run0 0 0 1 7 (-95671894793167) false = box27686_31_gram1385_left := by decide +kernel

private def box27686_31_gram1385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1385_run0 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram1385_right : Option (Grid 12) := box27686_31_gram1385_rightRows.map Grid.ofRows
private theorem box27686_31_gram1385_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1385_run0 0 0 1 7 (-95671894793167) true = box27686_31_gram1385_right := by decide +kernel

private def box27686_31_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1385_left.bind (run row27686Orientation.signs 7 0xa051504140314371435154a1a471))).map Grid.toRows)
private def box27686_31_gram1386_run0 : Option (Grid 12) := box27686_31_gram1386_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1386_run0_eq : (box27686_31_gram1385_left.bind (run row27686Orientation.signs 7 0xa051504140314371435154a1a471)) = box27686_31_gram1386_run0 := by decide +kernel

private theorem box27686_31_gram1386_run : box27686_31_gram1385_left.bind (run row27686Orientation.signs 7 0xa051504140314371435154a1a471) = box27686_31_gram1386_run0 :=
  box27686_31_gram1386_run0_eq

private def box27686_31_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1386_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
private def box27686_31_gram1386_left : Option (Grid 12) := box27686_31_gram1386_leftRows.map Grid.ofRows
private theorem box27686_31_gram1386_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1386_run0 0 0 3 7 (33953014083306) false = box27686_31_gram1386_left := by decide +kernel

private def box27686_31_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1386_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
private def box27686_31_gram1386_right : Option (Grid 12) := box27686_31_gram1386_rightRows.map Grid.ofRows
private theorem box27686_31_gram1386_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1386_run0 0 0 3 7 (33953014083306) true = box27686_31_gram1386_right := by decide +kernel

private def box27686_31_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1386_left.bind (run row27686Orientation.signs 9 0x9173974087a39741a3419173914343717031))).map Grid.toRows)
private def box27686_31_gram1387_run0 : Option (Grid 12) := box27686_31_gram1387_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1387_run0_eq : (box27686_31_gram1386_left.bind (run row27686Orientation.signs 9 0x9173974087a39741a3419173914343717031)) = box27686_31_gram1387_run0 := by decide +kernel

private theorem box27686_31_gram1387_run : box27686_31_gram1386_left.bind (run row27686Orientation.signs 9 0x9173974087a39741a3419173914343717031) = box27686_31_gram1387_run0 :=
  box27686_31_gram1387_run0_eq

private def box27686_31_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1387_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram1387_left : Option (Grid 12) := box27686_31_gram1387_leftRows.map Grid.ofRows
private theorem box27686_31_gram1387_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1387_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1387_left := by decide +kernel

private def box27686_31_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1387_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram1387_right : Option (Grid 12) := box27686_31_gram1387_rightRows.map Grid.ofRows
private theorem box27686_31_gram1387_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1387_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1387_right := by decide +kernel

private def box27686_31_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1387_left.bind (run row27686Orientation.signs 22 0x40a880a7a094709487938493a9839783a0738471a34198a084a0a9409810a9838473a073807387a1a471a051))).map Grid.toRows)
private def box27686_31_gram1388_run0 : Option (Grid 12) := box27686_31_gram1388_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1388_run0_eq : (box27686_31_gram1387_left.bind (run row27686Orientation.signs 22 0x40a880a7a094709487938493a9839783a0738471a34198a084a0a9409810a9838473a073807387a1a471a051)) = box27686_31_gram1388_run0 := by decide +kernel

private theorem box27686_31_gram1388_run : box27686_31_gram1387_left.bind (run row27686Orientation.signs 22 0x40a880a7a094709487938493a9839783a0738471a34198a084a0a9409810a9838473a073807387a1a471a051) = box27686_31_gram1388_run0 :=
  box27686_31_gram1388_run0_eq

def box27686_31_gram1388 : Tree 12 := .close 22 0x40a880a7a094709487938493a9839783a0738471a34198a084a0a9409810a9838473a073807387a1a471a051
private theorem box27686_31_gram1388_checked : box27686_31_gram1388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1387_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1388_run (by decide +kernel)

private def box27686_31_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1387_right.bind (run row27686Orientation.signs 27 0xa9719731719491749783917397a187a191748193a98397839873917398a0917497a387a3a98380739871a341a94087a3a073a471a341))).map Grid.toRows)
private def box27686_31_gram1389_run0 : Option (Grid 12) := box27686_31_gram1389_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1389_run0_eq : (box27686_31_gram1387_right.bind (run row27686Orientation.signs 27 0xa9719731719491749783917397a187a191748193a98397839873917398a0917497a387a3a98380739871a341a94087a3a073a471a341)) = box27686_31_gram1389_run0 := by decide +kernel

private theorem box27686_31_gram1389_run : box27686_31_gram1387_right.bind (run row27686Orientation.signs 27 0xa9719731719491749783917397a187a191748193a98397839873917398a0917497a387a3a98380739871a341a94087a3a073a471a341) = box27686_31_gram1389_run0 :=
  box27686_31_gram1389_run0_eq

def box27686_31_gram1389 : Tree 12 := .close 27 0xa9719731719491749783917397a187a191748193a98397839873917398a0917497a387a3a98380739871a341a94087a3a073a471a341
private theorem box27686_31_gram1389_checked : box27686_31_gram1389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1387_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1389_run (by decide +kernel)

def box27686_31_gram1387 : Tree 12 := .split 9 0x9173974087a39741a3419173914343717031 1 10 (108857933793623) box27686_31_gram1388 box27686_31_gram1389
private theorem box27686_31_gram1387_checked : box27686_31_gram1387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1386_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1387_run box27686_31_gram1387_left_eq box27686_31_gram1387_right_eq box27686_31_gram1388_checked box27686_31_gram1389_checked

private def box27686_31_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1386_right.bind (run row27686Orientation.signs 23 0x984084a7879398a0a9839840849398408430849380739871a940974087a3a0739741a34140319173914343717031))).map Grid.toRows)
private def box27686_31_gram1390_run0 : Option (Grid 12) := box27686_31_gram1390_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1390_run0_eq : (box27686_31_gram1386_right.bind (run row27686Orientation.signs 23 0x984084a7879398a0a9839840849398408430849380739871a940974087a3a0739741a34140319173914343717031)) = box27686_31_gram1390_run0 := by decide +kernel

private theorem box27686_31_gram1390_run : box27686_31_gram1386_right.bind (run row27686Orientation.signs 23 0x984084a7879398a0a9839840849398408430849380739871a940974087a3a0739741a34140319173914343717031) = box27686_31_gram1390_run0 :=
  box27686_31_gram1390_run0_eq

private def box27686_31_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1390_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram1390_left : Option (Grid 12) := box27686_31_gram1390_leftRows.map Grid.ofRows
private theorem box27686_31_gram1390_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1390_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1390_left := by decide +kernel

private def box27686_31_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1390_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram1390_right : Option (Grid 12) := box27686_31_gram1390_rightRows.map Grid.ofRows
private theorem box27686_31_gram1390_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1390_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1390_right := by decide +kernel

private def box27686_31_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1390_left.bind (run row27686Orientation.signs 8 0xa97197319174a9839783987387a1a341))).map Grid.toRows)
private def box27686_31_gram1391_run0 : Option (Grid 12) := box27686_31_gram1391_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1391_run0_eq : (box27686_31_gram1390_left.bind (run row27686Orientation.signs 8 0xa97197319174a9839783987387a1a341)) = box27686_31_gram1391_run0 := by decide +kernel

private theorem box27686_31_gram1391_run : box27686_31_gram1390_left.bind (run row27686Orientation.signs 8 0xa97197319174a9839783987387a1a341) = box27686_31_gram1391_run0 :=
  box27686_31_gram1391_run0_eq

def box27686_31_gram1391 : Tree 12 := .close 8 0xa97197319174a9839783987387a1a341
private theorem box27686_31_gram1391_checked : box27686_31_gram1391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1390_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1391_run (by decide +kernel)

private def box27686_31_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1390_right.bind (run row27686Orientation.signs 21 0x7193978387a191a491748193a983978398739173a341a490a940917497a387a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_31_gram1392_run0 : Option (Grid 12) := box27686_31_gram1392_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1392_run0_eq : (box27686_31_gram1390_right.bind (run row27686Orientation.signs 21 0x7193978387a191a491748193a983978398739173a341a490a940917497a387a3a983a073a471a051a341)) = box27686_31_gram1392_run0 := by decide +kernel

private theorem box27686_31_gram1392_run : box27686_31_gram1390_right.bind (run row27686Orientation.signs 21 0x7193978387a191a491748193a983978398739173a341a490a940917497a387a3a983a073a471a051a341) = box27686_31_gram1392_run0 :=
  box27686_31_gram1392_run0_eq

def box27686_31_gram1392 : Tree 12 := .close 21 0x7193978387a191a491748193a983978398739173a341a490a940917497a387a3a983a073a471a051a341
private theorem box27686_31_gram1392_checked : box27686_31_gram1392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1390_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1392_run (by decide +kernel)

def box27686_31_gram1390 : Tree 12 := .split 23 0x984084a7879398a0a9839840849398408430849380739871a940974087a3a0739741a34140319173914343717031 1 10 (108857933793623) box27686_31_gram1391 box27686_31_gram1392
private theorem box27686_31_gram1390_checked : box27686_31_gram1390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1386_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1390_run box27686_31_gram1390_left_eq box27686_31_gram1390_right_eq box27686_31_gram1391_checked box27686_31_gram1392_checked

def box27686_31_gram1386 : Tree 12 := .split 7 0xa051504140314371435154a1a471 3 7 (33953014083306) box27686_31_gram1387 box27686_31_gram1390
private theorem box27686_31_gram1386_checked : box27686_31_gram1386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1385_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1386_run box27686_31_gram1386_left_eq box27686_31_gram1386_right_eq box27686_31_gram1387_checked box27686_31_gram1390_checked

private def box27686_31_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1385_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_31_gram1393_run0 : Option (Grid 12) := box27686_31_gram1393_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1393_run0_eq : (box27686_31_gram1385_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_31_gram1393_run0 := by decide +kernel

private theorem box27686_31_gram1393_run : box27686_31_gram1385_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_31_gram1393_run0 :=
  box27686_31_gram1393_run0_eq

private def box27686_31_gram1393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1393_run0 0 0 3 7 (33953014083306) false).map Grid.toRows)
private def box27686_31_gram1393_left : Option (Grid 12) := box27686_31_gram1393_leftRows.map Grid.ofRows
private theorem box27686_31_gram1393_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1393_run0 0 0 3 7 (33953014083306) false = box27686_31_gram1393_left := by decide +kernel

private def box27686_31_gram1393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1393_run0 0 0 3 7 (33953014083306) true).map Grid.toRows)
private def box27686_31_gram1393_right : Option (Grid 12) := box27686_31_gram1393_rightRows.map Grid.ofRows
private theorem box27686_31_gram1393_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1393_run0 0 0 3 7 (33953014083306) true = box27686_31_gram1393_right := by decide +kernel

private def box27686_31_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1393_left.bind (run row27686Orientation.signs 4 0x4031a37143717031))).map Grid.toRows)
private def box27686_31_gram1394_run0 : Option (Grid 12) := box27686_31_gram1394_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1394_run0_eq : (box27686_31_gram1393_left.bind (run row27686Orientation.signs 4 0x4031a37143717031)) = box27686_31_gram1394_run0 := by decide +kernel

private theorem box27686_31_gram1394_run : box27686_31_gram1393_left.bind (run row27686Orientation.signs 4 0x4031a37143717031) = box27686_31_gram1394_run0 :=
  box27686_31_gram1394_run0_eq

private def box27686_31_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1394_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram1394_left : Option (Grid 12) := box27686_31_gram1394_leftRows.map Grid.ofRows
private theorem box27686_31_gram1394_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1394_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1394_left := by decide +kernel

private def box27686_31_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1394_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram1394_right : Option (Grid 12) := box27686_31_gram1394_rightRows.map Grid.ofRows
private theorem box27686_31_gram1394_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1394_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1394_right := by decide +kernel

private def box27686_31_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1394_left.bind (run row27686Orientation.signs 15 0x98408493984084939840849384a0a073807387a184a787a3a471a371a341))).map Grid.toRows)
private def box27686_31_gram1395_run0 : Option (Grid 12) := box27686_31_gram1395_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1395_run0_eq : (box27686_31_gram1394_left.bind (run row27686Orientation.signs 15 0x98408493984084939840849384a0a073807387a184a787a3a471a371a341)) = box27686_31_gram1395_run0 := by decide +kernel

private theorem box27686_31_gram1395_run : box27686_31_gram1394_left.bind (run row27686Orientation.signs 15 0x98408493984084939840849384a0a073807387a184a787a3a471a371a341) = box27686_31_gram1395_run0 :=
  box27686_31_gram1395_run0_eq

private def box27686_31_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1395_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram1395_left : Option (Grid 12) := box27686_31_gram1395_leftRows.map Grid.ofRows
private theorem box27686_31_gram1395_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1395_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram1395_left := by decide +kernel

private def box27686_31_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1395_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram1395_right : Option (Grid 12) := box27686_31_gram1395_rightRows.map Grid.ofRows
private theorem box27686_31_gram1395_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1395_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram1395_right := by decide +kernel

private def box27686_31_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1395_left.bind (run row27686Orientation.signs 11 0xa094a983a073a3414031a94098109143a47143717031))).map Grid.toRows)
private def box27686_31_gram1396_run0 : Option (Grid 12) := box27686_31_gram1396_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1396_run0_eq : (box27686_31_gram1395_left.bind (run row27686Orientation.signs 11 0xa094a983a073a3414031a94098109143a47143717031)) = box27686_31_gram1396_run0 := by decide +kernel

private theorem box27686_31_gram1396_run : box27686_31_gram1395_left.bind (run row27686Orientation.signs 11 0xa094a983a073a3414031a94098109143a47143717031) = box27686_31_gram1396_run0 :=
  box27686_31_gram1396_run0_eq

def box27686_31_gram1396 : Tree 12 := .close 11 0xa094a983a073a3414031a94098109143a47143717031
private theorem box27686_31_gram1396_checked : box27686_31_gram1396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1395_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1396_run (by decide +kernel)

private def box27686_31_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1395_right.bind (run row27686Orientation.signs 32 0x52b6b2848493b573b2738273527387a184a14391b781b481874142318490819032709810b398b1987094b1849174b7938193978398739173807387a18091973190319174b19397839173817387a184a18741b39898a38493a9839783817321739843847153718741403184a03270a940981087a384938173a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram1397_run0 : Option (Grid 12) := box27686_31_gram1397_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1397_run0_eq : (box27686_31_gram1395_right.bind (run row27686Orientation.signs 32 0x52b6b2848493b573b2738273527387a184a14391b781b481874142318490819032709810b398b1987094b1849174b7938193978398739173807387a18091973190319174b19397839173817387a184a18741b39898a38493a9839783817321739843847153718741403184a03270a940981087a384938173a0738073914387a175a1a471a37143717031)) = box27686_31_gram1397_run0 := by decide +kernel

private def box27686_31_gram1397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1397_run0.bind (run row27686Orientation.signs 32 0x52b6b2848493b573b2738273527387a184a14391b781b481874142318490819032709810b398b1987094b1849174b7938193978398739173807387a18091973190319174b19397839173))).map Grid.toRows)
private def box27686_31_gram1397_run32 : Option (Grid 12) := box27686_31_gram1397_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1397_run32_eq : (box27686_31_gram1397_run0.bind (run row27686Orientation.signs 32 0x52b6b2848493b573b2738273527387a184a14391b781b481874142318490819032709810b398b1987094b1849174b7938193978398739173807387a18091973190319174b19397839173)) = box27686_31_gram1397_run32 := by decide +kernel

private def box27686_31_gram1397_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1397_run32.bind (run row27686Orientation.signs 5 0x52b6b2848493b573b273))).map Grid.toRows)
private def box27686_31_gram1397_run64 : Option (Grid 12) := box27686_31_gram1397_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1397_run64_eq : (box27686_31_gram1397_run32.bind (run row27686Orientation.signs 5 0x52b6b2848493b573b273)) = box27686_31_gram1397_run64 := by decide +kernel

private theorem box27686_31_gram1397_run : box27686_31_gram1395_right.bind (run row27686Orientation.signs 69 0x52b6b2848493b573b2738273527387a184a14391b781b481874142318490819032709810b398b1987094b1849174b7938193978398739173807387a18091973190319174b19397839173817387a184a18741b39898a38493a9839783817321739843847153718741403184a03270a940981087a384938173a0738073914387a175a1a471a37143717031) = box27686_31_gram1397_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x52b6b2848493b573b2738273527387a184a14391b781b481874142318490819032709810b398b1987094b1849174b7938193978398739173807387a18091973190319174b19397839173817387a184a18741b39898a38493a9839783817321739843847153718741403184a03270a940981087a384938173a0738073914387a175a1a471a37143717031 box27686_31_gram1397_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x52b6b2848493b573b2738273527387a184a14391b781b481874142318490819032709810b398b1987094b1849174b7938193978398739173807387a18091973190319174b19397839173 box27686_31_gram1397_run32_eq (box27686_31_gram1397_run64_eq))

def box27686_31_gram1397 : Tree 12 := .close 69 0x52b6b2848493b573b2738273527387a184a14391b781b481874142318490819032709810b398b1987094b1849174b7938193978398739173807387a18091973190319174b19397839173817387a184a18741b39898a38493a9839783817321739843847153718741403184a03270a940981087a384938173a0738073914387a175a1a471a37143717031
private theorem box27686_31_gram1397_checked : box27686_31_gram1397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1395_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1397_run (by decide +kernel)

def box27686_31_gram1395 : Tree 12 := .split 15 0x98408493984084939840849384a0a073807387a184a787a3a471a371a341 1 7 (-84797596348971) box27686_31_gram1396 box27686_31_gram1397
private theorem box27686_31_gram1395_checked : box27686_31_gram1395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1394_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1395_run box27686_31_gram1395_left_eq box27686_31_gram1395_right_eq box27686_31_gram1396_checked box27686_31_gram1397_checked

private def box27686_31_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1394_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_31_gram1398_run0 : Option (Grid 12) := box27686_31_gram1398_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1398_run0_eq : (box27686_31_gram1394_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_31_gram1398_run0 := by decide +kernel

private theorem box27686_31_gram1398_run : box27686_31_gram1394_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_31_gram1398_run0 :=
  box27686_31_gram1398_run0_eq

private def box27686_31_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1398_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram1398_left : Option (Grid 12) := box27686_31_gram1398_leftRows.map Grid.ofRows
private theorem box27686_31_gram1398_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1398_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram1398_left := by decide +kernel

private def box27686_31_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1398_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram1398_right : Option (Grid 12) := box27686_31_gram1398_rightRows.map Grid.ofRows
private theorem box27686_31_gram1398_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1398_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram1398_right := by decide +kernel

private def box27686_31_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1398_left.bind (run row27686Orientation.signs 32 0xa980a94040a940a890a480a4a094a084a983a073807387a184a18091a3419031a490917490a384938193a983978398739173a9409740917497a387a3a9837051a3414031a9409810a07380735073914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram1399_run0 : Option (Grid 12) := box27686_31_gram1399_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1399_run0_eq : (box27686_31_gram1398_left.bind (run row27686Orientation.signs 32 0xa980a94040a940a890a480a4a094a084a983a073807387a184a18091a3419031a490917490a384938193a983978398739173a9409740917497a387a3a9837051a3414031a9409810a07380735073914387a175a1a471a371537143717031)) = box27686_31_gram1399_run0 := by decide +kernel

private def box27686_31_gram1399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1399_run0.bind (run row27686Orientation.signs 15 0xa980a94040a940a890a480a4a094a084a983a073807387a184a18091a341))).map Grid.toRows)
private def box27686_31_gram1399_run32 : Option (Grid 12) := box27686_31_gram1399_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1399_run32_eq : (box27686_31_gram1399_run0.bind (run row27686Orientation.signs 15 0xa980a94040a940a890a480a4a094a084a983a073807387a184a18091a341)) = box27686_31_gram1399_run32 := by decide +kernel

private theorem box27686_31_gram1399_run : box27686_31_gram1398_left.bind (run row27686Orientation.signs 47 0xa980a94040a940a890a480a4a094a084a983a073807387a184a18091a3419031a490917490a384938193a983978398739173a9409740917497a387a3a9837051a3414031a9409810a07380735073914387a175a1a471a371537143717031) = box27686_31_gram1399_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa980a94040a940a890a480a4a094a084a983a073807387a184a18091a3419031a490917490a384938193a983978398739173a9409740917497a387a3a9837051a3414031a9409810a07380735073914387a175a1a471a371537143717031 box27686_31_gram1399_run0_eq (box27686_31_gram1399_run32_eq)

def box27686_31_gram1399 : Tree 12 := .close 47 0xa980a94040a940a890a480a4a094a084a983a073807387a184a18091a3419031a490917490a384938193a983978398739173a9409740917497a387a3a9837051a3414031a9409810a07380735073914387a175a1a471a371537143717031
private theorem box27686_31_gram1399_checked : box27686_31_gram1399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1398_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1399_run (by decide +kernel)

private def box27686_31_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1398_right.bind (run row27686Orientation.signs 32 0x817387a18741817387a18741817387a18741a94090a3b193817387a18741a94090a3817387a18741a940b398817387a1817387a1874198a390a38193a940914098a390a38493a9839873a073a051705150415031a94098409740a07380738471547153717051a34150419731403184a7a67587a3914387a175a154a1a471a371637143717031))).map Grid.toRows)
private def box27686_31_gram1400_run0 : Option (Grid 12) := box27686_31_gram1400_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1400_run0_eq : (box27686_31_gram1398_right.bind (run row27686Orientation.signs 32 0x817387a18741817387a18741817387a18741a94090a3b193817387a18741a94090a3817387a18741a940b398817387a1817387a1874198a390a38193a940914098a390a38493a9839873a073a051705150415031a94098409740a07380738471547153717051a34150419731403184a7a67587a3914387a175a154a1a471a371637143717031)) = box27686_31_gram1400_run0 := by decide +kernel

private def box27686_31_gram1400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1400_run0.bind (run row27686Orientation.signs 32 0x817387a18741817387a18741817387a18741a94090a3b193817387a18741a94090a3817387a18741a940b398817387a1817387a1874198a390a38193a940914098a390a38493))).map Grid.toRows)
private def box27686_31_gram1400_run32 : Option (Grid 12) := box27686_31_gram1400_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1400_run32_eq : (box27686_31_gram1400_run0.bind (run row27686Orientation.signs 32 0x817387a18741817387a18741817387a18741a94090a3b193817387a18741a94090a3817387a18741a940b398817387a1817387a1874198a390a38193a940914098a390a38493)) = box27686_31_gram1400_run32 := by decide +kernel

private def box27686_31_gram1400_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1400_run32.bind (run row27686Orientation.signs 3 0x817387a18741))).map Grid.toRows)
private def box27686_31_gram1400_run64 : Option (Grid 12) := box27686_31_gram1400_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1400_run64_eq : (box27686_31_gram1400_run32.bind (run row27686Orientation.signs 3 0x817387a18741)) = box27686_31_gram1400_run64 := by decide +kernel

private theorem box27686_31_gram1400_run : box27686_31_gram1398_right.bind (run row27686Orientation.signs 67 0x817387a18741817387a18741817387a18741a94090a3b193817387a18741a94090a3817387a18741a940b398817387a1817387a1874198a390a38193a940914098a390a38493a9839873a073a051705150415031a94098409740a07380738471547153717051a34150419731403184a7a67587a3914387a175a154a1a471a371637143717031) = box27686_31_gram1400_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x817387a18741817387a18741817387a18741a94090a3b193817387a18741a94090a3817387a18741a940b398817387a1817387a1874198a390a38193a940914098a390a38493a9839873a073a051705150415031a94098409740a07380738471547153717051a34150419731403184a7a67587a3914387a175a154a1a471a371637143717031 box27686_31_gram1400_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x817387a18741817387a18741817387a18741a94090a3b193817387a18741a94090a3817387a18741a940b398817387a1817387a1874198a390a38193a940914098a390a38493 box27686_31_gram1400_run32_eq (box27686_31_gram1400_run64_eq))

private def box27686_31_gram1400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1400_run64 0 0 3 7 (28094819297768) false).map Grid.toRows)
private def box27686_31_gram1400_left : Option (Grid 12) := box27686_31_gram1400_leftRows.map Grid.ofRows
private theorem box27686_31_gram1400_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1400_run64 0 0 3 7 (28094819297768) false = box27686_31_gram1400_left := by decide +kernel

private def box27686_31_gram1400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1400_run64 0 0 3 7 (28094819297768) true).map Grid.toRows)
private def box27686_31_gram1400_right : Option (Grid 12) := box27686_31_gram1400_rightRows.map Grid.ofRows
private theorem box27686_31_gram1400_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1400_run64 0 0 3 7 (28094819297768) true = box27686_31_gram1400_right := by decide +kernel

private def box27686_31_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1400_left.bind (run row27686Orientation.signs 32 0x618086b961a960a9a6b896b896a5a68595749174978398739573857391738073a65363526052ba3287a180918571874197318621a94086b9b2a8b39896a561a5b2659574917498a396a390a3a9839783b5739573a27382735273917381732173a073a653635287a1ba81b7818741a341503140313270a940b398b198b794917498a390a38493978352738173a073637287a1a37153714371874170313270))).map Grid.toRows)
private def box27686_31_gram1401_run0 : Option (Grid 12) := box27686_31_gram1401_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1401_run0_eq : (box27686_31_gram1400_left.bind (run row27686Orientation.signs 32 0x618086b961a960a9a6b896b896a5a68595749174978398739573857391738073a65363526052ba3287a180918571874197318621a94086b9b2a8b39896a561a5b2659574917498a396a390a3a9839783b5739573a27382735273917381732173a073a653635287a1ba81b7818741a341503140313270a940b398b198b794917498a390a38493978352738173a073637287a1a37153714371874170313270)) = box27686_31_gram1401_run0 := by decide +kernel

private def box27686_31_gram1401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1401_run0.bind (run row27686Orientation.signs 32 0x618086b961a960a9a6b896b896a5a68595749174978398739573857391738073a65363526052ba3287a180918571874197318621a94086b9b2a8b39896a561a5b2659574917498a396a390a3a9839783b5739573a2738273527391738173))).map Grid.toRows)
private def box27686_31_gram1401_run32 : Option (Grid 12) := box27686_31_gram1401_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1401_run32_eq : (box27686_31_gram1401_run0.bind (run row27686Orientation.signs 32 0x618086b961a960a9a6b896b896a5a68595749174978398739573857391738073a65363526052ba3287a180918571874197318621a94086b9b2a8b39896a561a5b2659574917498a396a390a3a9839783b5739573a2738273527391738173)) = box27686_31_gram1401_run32 := by decide +kernel

private def box27686_31_gram1401_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1401_run32.bind (run row27686Orientation.signs 15 0x618086b961a960a9a6b896b896a5a6859574917497839873957385739173))).map Grid.toRows)
private def box27686_31_gram1401_run64 : Option (Grid 12) := box27686_31_gram1401_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1401_run64_eq : (box27686_31_gram1401_run32.bind (run row27686Orientation.signs 15 0x618086b961a960a9a6b896b896a5a6859574917497839873957385739173)) = box27686_31_gram1401_run64 := by decide +kernel

private theorem box27686_31_gram1401_run : box27686_31_gram1400_left.bind (run row27686Orientation.signs 79 0x618086b961a960a9a6b896b896a5a68595749174978398739573857391738073a65363526052ba3287a180918571874197318621a94086b9b2a8b39896a561a5b2659574917498a396a390a3a9839783b5739573a27382735273917381732173a073a653635287a1ba81b7818741a341503140313270a940b398b198b794917498a390a38493978352738173a073637287a1a37153714371874170313270) = box27686_31_gram1401_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x618086b961a960a9a6b896b896a5a68595749174978398739573857391738073a65363526052ba3287a180918571874197318621a94086b9b2a8b39896a561a5b2659574917498a396a390a3a9839783b5739573a27382735273917381732173a073a653635287a1ba81b7818741a341503140313270a940b398b198b794917498a390a38493978352738173a073637287a1a37153714371874170313270 box27686_31_gram1401_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x618086b961a960a9a6b896b896a5a68595749174978398739573857391738073a65363526052ba3287a180918571874197318621a94086b9b2a8b39896a561a5b2659574917498a396a390a3a9839783b5739573a2738273527391738173 box27686_31_gram1401_run32_eq (box27686_31_gram1401_run64_eq))

def box27686_31_gram1401 : Tree 12 := .close 79 0x618086b961a960a9a6b896b896a5a68595749174978398739573857391738073a65363526052ba3287a180918571874197318621a94086b9b2a8b39896a561a5b2659574917498a396a390a3a9839783b5739573a27382735273917381732173a073a653635287a1ba81b7818741a341503140313270a940b398b198b794917498a390a38493978352738173a073637287a1a37153714371874170313270
private theorem box27686_31_gram1401_checked : box27686_31_gram1401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1400_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1401_run (by decide +kernel)

private def box27686_31_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1400_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b2818741b2a8b398b198b265b184917498a39783b573a273827352738173217387a1ba81b78187413270a940b398b198b794917498a3849397838173a073a37143717031))).map Grid.toRows)
private def box27686_31_gram1402_run0 : Option (Grid 12) := box27686_31_gram1402_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1402_run0_eq : (box27686_31_gram1400_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b2818741b2a8b398b198b265b184917498a39783b573a273827352738173217387a1ba81b78187413270a940b398b198b794917498a3849397838173a073a37143717031)) = box27686_31_gram1402_run0 := by decide +kernel

private def box27686_31_gram1402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1402_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b562b732b781b2818741))).map Grid.toRows)
private def box27686_31_gram1402_run32 : Option (Grid 12) := box27686_31_gram1402_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1402_run32_eq : (box27686_31_gram1402_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b562b732b781b2818741)) = box27686_31_gram1402_run32 := by decide +kernel

private theorem box27686_31_gram1402_run : box27686_31_gram1400_right.bind (run row27686Orientation.signs 41 0xb265b573b273b753b562b732b781b2818741b2a8b398b198b265b184917498a39783b573a273827352738173217387a1ba81b78187413270a940b398b198b794917498a3849397838173a073a37143717031) = box27686_31_gram1402_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb265b573b273b753b562b732b781b2818741b2a8b398b198b265b184917498a39783b573a273827352738173217387a1ba81b78187413270a940b398b198b794917498a3849397838173a073a37143717031 box27686_31_gram1402_run0_eq (box27686_31_gram1402_run32_eq)

def box27686_31_gram1402 : Tree 12 := .close 41 0xb265b573b273b753b562b732b781b2818741b2a8b398b198b265b184917498a39783b573a273827352738173217387a1ba81b78187413270a940b398b198b794917498a3849397838173a073a37143717031
private theorem box27686_31_gram1402_checked : box27686_31_gram1402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1400_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1402_run (by decide +kernel)

def box27686_31_gram1400 : Tree 12 := .split 67 0x817387a18741817387a18741817387a18741a94090a3b193817387a18741a94090a3817387a18741a940b398817387a1817387a1874198a390a38193a940914098a390a38493a9839873a073a051705150415031a94098409740a07380738471547153717051a34150419731403184a7a67587a3914387a175a154a1a471a371637143717031 3 7 (28094819297768) box27686_31_gram1401 box27686_31_gram1402
private theorem box27686_31_gram1400_checked : box27686_31_gram1400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1398_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1400_run box27686_31_gram1400_left_eq box27686_31_gram1400_right_eq box27686_31_gram1401_checked box27686_31_gram1402_checked

def box27686_31_gram1398 : Tree 12 := .split 2 0x87a3a341 1 7 (-84797596348971) box27686_31_gram1399 box27686_31_gram1400
private theorem box27686_31_gram1398_checked : box27686_31_gram1398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1394_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1398_run box27686_31_gram1398_left_eq box27686_31_gram1398_right_eq box27686_31_gram1399_checked box27686_31_gram1400_checked

def box27686_31_gram1394 : Tree 12 := .split 4 0x4031a37143717031 1 10 (108857933793623) box27686_31_gram1395 box27686_31_gram1398
private theorem box27686_31_gram1394_checked : box27686_31_gram1394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1393_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1394_run box27686_31_gram1394_left_eq box27686_31_gram1394_right_eq box27686_31_gram1395_checked box27686_31_gram1398_checked

private def box27686_31_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1393_right.bind (run row27686Orientation.signs 5 0x40318493914343717031))).map Grid.toRows)
private def box27686_31_gram1403_run0 : Option (Grid 12) := box27686_31_gram1403_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1403_run0_eq : (box27686_31_gram1393_right.bind (run row27686Orientation.signs 5 0x40318493914343717031)) = box27686_31_gram1403_run0 := by decide +kernel

private theorem box27686_31_gram1403_run : box27686_31_gram1393_right.bind (run row27686Orientation.signs 5 0x40318493914343717031) = box27686_31_gram1403_run0 :=
  box27686_31_gram1403_run0_eq

private def box27686_31_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1403_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram1403_left : Option (Grid 12) := box27686_31_gram1403_leftRows.map Grid.ofRows
private theorem box27686_31_gram1403_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1403_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1403_left := by decide +kernel

private def box27686_31_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1403_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram1403_right : Option (Grid 12) := box27686_31_gram1403_rightRows.map Grid.ofRows
private theorem box27686_31_gram1403_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1403_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1403_right := by decide +kernel

private def box27686_31_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1403_left.bind (run row27686Orientation.signs 32 0x9731719491749783917387a1819397839873917387a19731917481939783987387a197319174819397839873917387a19731981091748193978391739810917497839840849384a098408473a073807387a1a34187a3a471a371))).map Grid.toRows)
private def box27686_31_gram1404_run0 : Option (Grid 12) := box27686_31_gram1404_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1404_run0_eq : (box27686_31_gram1403_left.bind (run row27686Orientation.signs 32 0x9731719491749783917387a1819397839873917387a19731917481939783987387a197319174819397839873917387a19731981091748193978391739810917497839840849384a098408473a073807387a1a34187a3a471a371)) = box27686_31_gram1404_run0 := by decide +kernel

private def box27686_31_gram1404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1404_run0.bind (run row27686Orientation.signs 13 0x9731719491749783917387a1819397839873917387a197319174))).map Grid.toRows)
private def box27686_31_gram1404_run32 : Option (Grid 12) := box27686_31_gram1404_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1404_run32_eq : (box27686_31_gram1404_run0.bind (run row27686Orientation.signs 13 0x9731719491749783917387a1819397839873917387a197319174)) = box27686_31_gram1404_run32 := by decide +kernel

private theorem box27686_31_gram1404_run : box27686_31_gram1403_left.bind (run row27686Orientation.signs 45 0x9731719491749783917387a1819397839873917387a19731917481939783987387a197319174819397839873917387a19731981091748193978391739810917497839840849384a098408473a073807387a1a34187a3a471a371) = box27686_31_gram1404_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x9731719491749783917387a1819397839873917387a19731917481939783987387a197319174819397839873917387a19731981091748193978391739810917497839840849384a098408473a073807387a1a34187a3a471a371 box27686_31_gram1404_run0_eq (box27686_31_gram1404_run32_eq)

def box27686_31_gram1404 : Tree 12 := .close 45 0x9731719491749783917387a1819397839873917387a19731917481939783987387a197319174819397839873917387a19731981091748193978391739810917497839840849384a098408473a073807387a1a34187a3a471a371
private theorem box27686_31_gram1404_checked : box27686_31_gram1404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1403_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1404_run (by decide +kernel)

private def box27686_31_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1403_right.bind (run row27686Orientation.signs 4 0x87a3a34187a1a471))).map Grid.toRows)
private def box27686_31_gram1405_run0 : Option (Grid 12) := box27686_31_gram1405_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1405_run0_eq : (box27686_31_gram1403_right.bind (run row27686Orientation.signs 4 0x87a3a34187a1a471)) = box27686_31_gram1405_run0 := by decide +kernel

private theorem box27686_31_gram1405_run : box27686_31_gram1403_right.bind (run row27686Orientation.signs 4 0x87a3a34187a1a471) = box27686_31_gram1405_run0 :=
  box27686_31_gram1405_run0_eq

private def box27686_31_gram1405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1405_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram1405_left : Option (Grid 12) := box27686_31_gram1405_leftRows.map Grid.ofRows
private theorem box27686_31_gram1405_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1405_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram1405_left := by decide +kernel

private def box27686_31_gram1405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1405_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram1405_right : Option (Grid 12) := box27686_31_gram1405_rightRows.map Grid.ofRows
private theorem box27686_31_gram1405_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1405_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram1405_right := by decide +kernel

private def box27686_31_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1405_left.bind (run row27686Orientation.signs 29 0x10a991a490a4a094a0848493a983a0738073987184717051a341403184a0a940974087a38473a07380735073914375a1a471a371437197317031))).map Grid.toRows)
private def box27686_31_gram1406_run0 : Option (Grid 12) := box27686_31_gram1406_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1406_run0_eq : (box27686_31_gram1405_left.bind (run row27686Orientation.signs 29 0x10a991a490a4a094a0848493a983a0738073987184717051a341403184a0a940974087a38473a07380735073914375a1a471a371437197317031)) = box27686_31_gram1406_run0 := by decide +kernel

private theorem box27686_31_gram1406_run : box27686_31_gram1405_left.bind (run row27686Orientation.signs 29 0x10a991a490a4a094a0848493a983a0738073987184717051a341403184a0a940974087a38473a07380735073914375a1a471a371437197317031) = box27686_31_gram1406_run0 :=
  box27686_31_gram1406_run0_eq

def box27686_31_gram1406 : Tree 12 := .close 29 0x10a991a490a4a094a0848493a983a0738073987184717051a341403184a0a940974087a38473a07380735073914375a1a471a371437197317031
private theorem box27686_31_gram1406_checked : box27686_31_gram1406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1405_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1406_run (by decide +kernel)

private def box27686_31_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1405_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b732b781b28187413270b398b198b2657094819398738273527391732173b571973190313270b198b184917481939783987387a184a1b7818741b198b19381939173b3989174b7939783987387a184938193987398409740914087a3847153717051a34150419731403184a787a380a3a073914387a175a154a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram1407_run0 : Option (Grid 12) := box27686_31_gram1407_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1407_run0_eq : (box27686_31_gram1405_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b732b781b28187413270b398b198b2657094819398738273527391732173b571973190313270b198b184917481939783987387a184a1b7818741b198b19381939173b3989174b7939783987387a184938193987398409740914087a3847153717051a34150419731403184a787a380a3a073914387a175a154a1a471a37143717031)) = box27686_31_gram1407_run0 := by decide +kernel

private def box27686_31_gram1407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1407_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b732b781b28187413270b398b198b2657094819398738273527391732173b571973190313270b198b184917481939783987387a184a1b7818741b198b19381939173))).map Grid.toRows)
private def box27686_31_gram1407_run32 : Option (Grid 12) := box27686_31_gram1407_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1407_run32_eq : (box27686_31_gram1407_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b732b781b28187413270b398b198b2657094819398738273527391732173b571973190313270b198b184917481939783987387a184a1b7818741b198b19381939173)) = box27686_31_gram1407_run32 := by decide +kernel

private def box27686_31_gram1407_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1407_run32.bind (run row27686Orientation.signs 7 0xb265b573b2735273b753b562b732))).map Grid.toRows)
private def box27686_31_gram1407_run64 : Option (Grid 12) := box27686_31_gram1407_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1407_run64_eq : (box27686_31_gram1407_run32.bind (run row27686Orientation.signs 7 0xb265b573b2735273b753b562b732)) = box27686_31_gram1407_run64 := by decide +kernel

private theorem box27686_31_gram1407_run : box27686_31_gram1405_right.bind (run row27686Orientation.signs 71 0xb265b573b2735273b753b562b732b781b28187413270b398b198b2657094819398738273527391732173b571973190313270b198b184917481939783987387a184a1b7818741b198b19381939173b3989174b7939783987387a184938193987398409740914087a3847153717051a34150419731403184a787a380a3a073914387a175a154a1a471a37143717031) = box27686_31_gram1407_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xb265b573b2735273b753b562b732b781b28187413270b398b198b2657094819398738273527391732173b571973190313270b198b184917481939783987387a184a1b7818741b198b19381939173b3989174b7939783987387a184938193987398409740914087a3847153717051a34150419731403184a787a380a3a073914387a175a154a1a471a37143717031 box27686_31_gram1407_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xb265b573b2735273b753b562b732b781b28187413270b398b198b2657094819398738273527391732173b571973190313270b198b184917481939783987387a184a1b7818741b198b19381939173 box27686_31_gram1407_run32_eq (box27686_31_gram1407_run64_eq))

def box27686_31_gram1407 : Tree 12 := .close 71 0xb265b573b2735273b753b562b732b781b28187413270b398b198b2657094819398738273527391732173b571973190313270b198b184917481939783987387a184a1b7818741b198b19381939173b3989174b7939783987387a184938193987398409740914087a3847153717051a34150419731403184a787a380a3a073914387a175a154a1a471a37143717031
private theorem box27686_31_gram1407_checked : box27686_31_gram1407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1405_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1407_run (by decide +kernel)

def box27686_31_gram1405 : Tree 12 := .split 4 0x87a3a34187a1a471 1 7 (-84797596348971) box27686_31_gram1406 box27686_31_gram1407
private theorem box27686_31_gram1405_checked : box27686_31_gram1405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1403_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1405_run box27686_31_gram1405_left_eq box27686_31_gram1405_right_eq box27686_31_gram1406_checked box27686_31_gram1407_checked

def box27686_31_gram1403 : Tree 12 := .split 5 0x40318493914343717031 1 10 (108857933793623) box27686_31_gram1404 box27686_31_gram1405
private theorem box27686_31_gram1403_checked : box27686_31_gram1403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1393_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1403_run box27686_31_gram1403_left_eq box27686_31_gram1403_right_eq box27686_31_gram1404_checked box27686_31_gram1405_checked

def box27686_31_gram1393 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (33953014083306) box27686_31_gram1394 box27686_31_gram1403
private theorem box27686_31_gram1393_checked : box27686_31_gram1393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1385_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1393_run box27686_31_gram1393_left_eq box27686_31_gram1393_right_eq box27686_31_gram1394_checked box27686_31_gram1403_checked

def box27686_31_gram1385 : Tree 12 := .split 2 0xa941a471 1 7 (-95671894793167) box27686_31_gram1386 box27686_31_gram1393
private theorem box27686_31_gram1385_checked : box27686_31_gram1385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1379_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1385_run box27686_31_gram1385_left_eq box27686_31_gram1385_right_eq box27686_31_gram1386_checked box27686_31_gram1393_checked

def box27686_31_gram1379 : Tree 12 := .split 0 0x0 1 10 (97653386698533) box27686_31_gram1380 box27686_31_gram1385
theorem box27686_31_gram1379_checked : box27686_31_gram1379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1378_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1379_run box27686_31_gram1379_left_eq box27686_31_gram1379_right_eq box27686_31_gram1380_checked box27686_31_gram1385_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
