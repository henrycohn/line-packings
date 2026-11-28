module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram1253_run : box27686_29_gram1252_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1252_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1252_left

private def box27686_29_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1252_left 0 0 1 10 (96827986068339) false).map Grid.toRows)
private def box27686_29_gram1253_left : Option (Grid 12) := box27686_29_gram1253_leftRows.map Grid.ofRows
private theorem box27686_29_gram1253_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1252_left 0 0 1 10 (96827986068339) false = box27686_29_gram1253_left := by decide +kernel

private def box27686_29_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1252_left 0 0 1 10 (96827986068339) true).map Grid.toRows)
private def box27686_29_gram1253_right : Option (Grid 12) := box27686_29_gram1253_rightRows.map Grid.ofRows
private theorem box27686_29_gram1253_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1252_left 0 0 1 10 (96827986068339) true = box27686_29_gram1253_right := by decide +kernel

private theorem box27686_29_gram1254_run : box27686_29_gram1253_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1253_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1253_left

private def box27686_29_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1253_left 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram1254_left : Option (Grid 12) := box27686_29_gram1254_leftRows.map Grid.ofRows
private theorem box27686_29_gram1254_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1253_left 0 0 1 7 (-95511602917857) false = box27686_29_gram1254_left := by decide +kernel

private def box27686_29_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1253_left 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram1254_right : Option (Grid 12) := box27686_29_gram1254_rightRows.map Grid.ofRows
private theorem box27686_29_gram1254_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1253_left 0 0 1 7 (-95511602917857) true = box27686_29_gram1254_right := by decide +kernel

private def box27686_29_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1254_left.bind (run row27686Orientation.signs 23 0xa781874184908190981071949174978384719180984084a7807387a187a3a341403184934371435154a1a4717031))).map Grid.toRows)
private def box27686_29_gram1255_run0 : Option (Grid 12) := box27686_29_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1255_run0_eq : (box27686_29_gram1254_left.bind (run row27686Orientation.signs 23 0xa781874184908190981071949174978384719180984084a7807387a187a3a341403184934371435154a1a4717031)) = box27686_29_gram1255_run0 := by decide +kernel

private theorem box27686_29_gram1255_run : box27686_29_gram1254_left.bind (run row27686Orientation.signs 23 0xa781874184908190981071949174978384719180984084a7807387a187a3a341403184934371435154a1a4717031) = box27686_29_gram1255_run0 :=
  box27686_29_gram1255_run0_eq

def box27686_29_gram1255 : Tree 12 := .close 23 0xa781874184908190981071949174978384719180984084a7807387a187a3a341403184934371435154a1a4717031
private theorem box27686_29_gram1255_checked : box27686_29_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1254_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1255_run (by decide +kernel)

private def box27686_29_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1254_right.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
private def box27686_29_gram1256_run0 : Option (Grid 12) := box27686_29_gram1256_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1256_run0_eq : (box27686_29_gram1254_right.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_29_gram1256_run0 := by decide +kernel

private theorem box27686_29_gram1256_run : box27686_29_gram1254_right.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_29_gram1256_run0 :=
  box27686_29_gram1256_run0_eq

private def box27686_29_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1256_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
private def box27686_29_gram1256_left : Option (Grid 12) := box27686_29_gram1256_leftRows.map Grid.ofRows
private theorem box27686_29_gram1256_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1256_run0 0 0 3 7 (33128308897353) false = box27686_29_gram1256_left := by decide +kernel

private def box27686_29_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1256_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
private def box27686_29_gram1256_right : Option (Grid 12) := box27686_29_gram1256_rightRows.map Grid.ofRows
private theorem box27686_29_gram1256_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1256_run0 0 0 3 7 (33128308897353) true = box27686_29_gram1256_right := by decide +kernel

private def box27686_29_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1256_left.bind (run row27686Orientation.signs 24 0x71a8879381939873917397319174978387a1981091749783817387a1981081738073914387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_29_gram1257_run0 : Option (Grid 12) := box27686_29_gram1257_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1257_run0_eq : (box27686_29_gram1256_left.bind (run row27686Orientation.signs 24 0x71a8879381939873917397319174978387a1981091749783817387a1981081738073914387a14371437587a3a3717031)) = box27686_29_gram1257_run0 := by decide +kernel

private theorem box27686_29_gram1257_run : box27686_29_gram1256_left.bind (run row27686Orientation.signs 24 0x71a8879381939873917397319174978387a1981091749783817387a1981081738073914387a14371437587a3a3717031) = box27686_29_gram1257_run0 :=
  box27686_29_gram1257_run0_eq

def box27686_29_gram1257 : Tree 12 := .close 24 0x71a8879381939873917397319174978387a1981091749783817387a1981081738073914387a14371437587a3a3717031
private theorem box27686_29_gram1257_checked : box27686_29_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1256_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1257_run (by decide +kernel)

private def box27686_29_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1256_right.bind (run row27686Orientation.signs 19 0x71a8879381939873917387a197318190917497839810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1258_run0 : Option (Grid 12) := box27686_29_gram1258_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1258_run0_eq : (box27686_29_gram1256_right.bind (run row27686Orientation.signs 19 0x71a8879381939873917387a197318190917497839810917497839830807387a187a3a3717031)) = box27686_29_gram1258_run0 := by decide +kernel

private theorem box27686_29_gram1258_run : box27686_29_gram1256_right.bind (run row27686Orientation.signs 19 0x71a8879381939873917387a197318190917497839810917497839830807387a187a3a3717031) = box27686_29_gram1258_run0 :=
  box27686_29_gram1258_run0_eq

def box27686_29_gram1258 : Tree 12 := .close 19 0x71a8879381939873917387a197318190917497839810917497839830807387a187a3a3717031
private theorem box27686_29_gram1258_checked : box27686_29_gram1258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1256_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1258_run (by decide +kernel)

def box27686_29_gram1256 : Tree 12 := .split 2 0x547175a1 3 7 (33128308897353) box27686_29_gram1257 box27686_29_gram1258
private theorem box27686_29_gram1256_checked : box27686_29_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1254_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1256_run box27686_29_gram1256_left_eq box27686_29_gram1256_right_eq box27686_29_gram1257_checked box27686_29_gram1258_checked

def box27686_29_gram1254 : Tree 12 := .split 0 0x0 1 7 (-95511602917857) box27686_29_gram1255 box27686_29_gram1256
private theorem box27686_29_gram1254_checked : box27686_29_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1253_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1254_run box27686_29_gram1254_left_eq box27686_29_gram1254_right_eq box27686_29_gram1255_checked box27686_29_gram1256_checked

private def box27686_29_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1253_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_29_gram1259_run0 : Option (Grid 12) := box27686_29_gram1259_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1259_run0_eq : (box27686_29_gram1253_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_29_gram1259_run0 := by decide +kernel

private theorem box27686_29_gram1259_run : box27686_29_gram1253_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_29_gram1259_run0 :=
  box27686_29_gram1259_run0_eq

private def box27686_29_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1259_run0 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram1259_left : Option (Grid 12) := box27686_29_gram1259_leftRows.map Grid.ofRows
private theorem box27686_29_gram1259_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1259_run0 0 0 1 7 (-95511602917857) false = box27686_29_gram1259_left := by decide +kernel

private def box27686_29_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1259_run0 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram1259_right : Option (Grid 12) := box27686_29_gram1259_rightRows.map Grid.ofRows
private theorem box27686_29_gram1259_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1259_run0 0 0 1 7 (-95511602917857) true = box27686_29_gram1259_right := by decide +kernel

private def box27686_29_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1259_left.bind (run row27686Orientation.signs 7 0xa051504140314371435154a1a471))).map Grid.toRows)
private def box27686_29_gram1260_run0 : Option (Grid 12) := box27686_29_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1260_run0_eq : (box27686_29_gram1259_left.bind (run row27686Orientation.signs 7 0xa051504140314371435154a1a471)) = box27686_29_gram1260_run0 := by decide +kernel

private theorem box27686_29_gram1260_run : box27686_29_gram1259_left.bind (run row27686Orientation.signs 7 0xa051504140314371435154a1a471) = box27686_29_gram1260_run0 :=
  box27686_29_gram1260_run0_eq

private def box27686_29_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1260_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
private def box27686_29_gram1260_left : Option (Grid 12) := box27686_29_gram1260_leftRows.map Grid.ofRows
private theorem box27686_29_gram1260_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1260_run0 0 0 3 7 (33128308897353) false = box27686_29_gram1260_left := by decide +kernel

private def box27686_29_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1260_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
private def box27686_29_gram1260_right : Option (Grid 12) := box27686_29_gram1260_rightRows.map Grid.ofRows
private theorem box27686_29_gram1260_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1260_run0 0 0 3 7 (33128308897353) true = box27686_29_gram1260_right := by decide +kernel

private def box27686_29_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1260_left.bind (run row27686Orientation.signs 19 0x8493984084939840849398408430849380739871974087a39741a34140319173914343717031))).map Grid.toRows)
private def box27686_29_gram1261_run0 : Option (Grid 12) := box27686_29_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1261_run0_eq : (box27686_29_gram1260_left.bind (run row27686Orientation.signs 19 0x8493984084939840849398408430849380739871974087a39741a34140319173914343717031)) = box27686_29_gram1261_run0 := by decide +kernel

private theorem box27686_29_gram1261_run : box27686_29_gram1260_left.bind (run row27686Orientation.signs 19 0x8493984084939840849398408430849380739871974087a39741a34140319173914343717031) = box27686_29_gram1261_run0 :=
  box27686_29_gram1261_run0_eq

private def box27686_29_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1261_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1261_left : Option (Grid 12) := box27686_29_gram1261_leftRows.map Grid.ofRows
private theorem box27686_29_gram1261_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1261_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1261_left := by decide +kernel

private def box27686_29_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1261_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1261_right : Option (Grid 12) := box27686_29_gram1261_rightRows.map Grid.ofRows
private theorem box27686_29_gram1261_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1261_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1261_right := by decide +kernel

private def box27686_29_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1261_left.bind (run row27686Orientation.signs 11 0x90a4a094a9839873a073a34198408473807387a1a471))).map Grid.toRows)
private def box27686_29_gram1262_run0 : Option (Grid 12) := box27686_29_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1262_run0_eq : (box27686_29_gram1261_left.bind (run row27686Orientation.signs 11 0x90a4a094a9839873a073a34198408473807387a1a471)) = box27686_29_gram1262_run0 := by decide +kernel

private theorem box27686_29_gram1262_run : box27686_29_gram1261_left.bind (run row27686Orientation.signs 11 0x90a4a094a9839873a073a34198408473807387a1a471) = box27686_29_gram1262_run0 :=
  box27686_29_gram1262_run0_eq

def box27686_29_gram1262 : Tree 12 := .close 11 0x90a4a094a9839873a073a34198408473807387a1a471
private theorem box27686_29_gram1262_checked : box27686_29_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1261_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1262_run (by decide +kernel)

private def box27686_29_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1261_right.bind (run row27686Orientation.signs 24 0x91749783917387a181939783987391739810917497a387a3a983a34198a09870a94087a3a983a073a471a051a3419840))).map Grid.toRows)
private def box27686_29_gram1263_run0 : Option (Grid 12) := box27686_29_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1263_run0_eq : (box27686_29_gram1261_right.bind (run row27686Orientation.signs 24 0x91749783917387a181939783987391739810917497a387a3a983a34198a09870a94087a3a983a073a471a051a3419840)) = box27686_29_gram1263_run0 := by decide +kernel

private theorem box27686_29_gram1263_run : box27686_29_gram1261_right.bind (run row27686Orientation.signs 24 0x91749783917387a181939783987391739810917497a387a3a983a34198a09870a94087a3a983a073a471a051a3419840) = box27686_29_gram1263_run0 :=
  box27686_29_gram1263_run0_eq

def box27686_29_gram1263 : Tree 12 := .close 24 0x91749783917387a181939783987391739810917497a387a3a983a34198a09870a94087a3a983a073a471a051a3419840
private theorem box27686_29_gram1263_checked : box27686_29_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1261_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1263_run (by decide +kernel)

def box27686_29_gram1261 : Tree 12 := .split 19 0x8493984084939840849398408430849380739871974087a39741a34140319173914343717031 1 10 (108078129635756) box27686_29_gram1262 box27686_29_gram1263
private theorem box27686_29_gram1261_checked : box27686_29_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1260_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1261_run box27686_29_gram1261_left_eq box27686_29_gram1261_right_eq box27686_29_gram1262_checked box27686_29_gram1263_checked

private def box27686_29_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1260_right.bind (run row27686Orientation.signs 32 0x71a8879381939173973191749783987387a181939173917497839873874198a084a084908493a98380739871a940974084a787a3a073a341973140319173914343717031))).map Grid.toRows)
private def box27686_29_gram1264_run0 : Option (Grid 12) := box27686_29_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1264_run0_eq : (box27686_29_gram1260_right.bind (run row27686Orientation.signs 32 0x71a8879381939173973191749783987387a181939173917497839873874198a084a084908493a98380739871a940974084a787a3a073a341973140319173914343717031)) = box27686_29_gram1264_run0 := by decide +kernel

private def box27686_29_gram1264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1264_run0.bind (run row27686Orientation.signs 2 0x71a88793))).map Grid.toRows)
private def box27686_29_gram1264_run32 : Option (Grid 12) := box27686_29_gram1264_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1264_run32_eq : (box27686_29_gram1264_run0.bind (run row27686Orientation.signs 2 0x71a88793)) = box27686_29_gram1264_run32 := by decide +kernel

private theorem box27686_29_gram1264_run : box27686_29_gram1260_right.bind (run row27686Orientation.signs 34 0x71a8879381939173973191749783987387a181939173917497839873874198a084a084908493a98380739871a940974084a787a3a073a341973140319173914343717031) = box27686_29_gram1264_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x71a8879381939173973191749783987387a181939173917497839873874198a084a084908493a98380739871a940974084a787a3a073a341973140319173914343717031 box27686_29_gram1264_run0_eq (box27686_29_gram1264_run32_eq)

def box27686_29_gram1264 : Tree 12 := .close 34 0x71a8879381939173973191749783987387a181939173917497839873874198a084a084908493a98380739871a940974084a787a3a073a341973140319173914343717031
private theorem box27686_29_gram1264_checked : box27686_29_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1260_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1264_run (by decide +kernel)

def box27686_29_gram1260 : Tree 12 := .split 7 0xa051504140314371435154a1a471 3 7 (33128308897353) box27686_29_gram1261 box27686_29_gram1264
private theorem box27686_29_gram1260_checked : box27686_29_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1259_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1260_run box27686_29_gram1260_left_eq box27686_29_gram1260_right_eq box27686_29_gram1261_checked box27686_29_gram1264_checked

private def box27686_29_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1259_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031))).map Grid.toRows)
private def box27686_29_gram1265_run0 : Option (Grid 12) := box27686_29_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1265_run0_eq : (box27686_29_gram1259_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031)) = box27686_29_gram1265_run0 := by decide +kernel

private theorem box27686_29_gram1265_run : box27686_29_gram1259_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031) = box27686_29_gram1265_run0 :=
  box27686_29_gram1265_run0_eq

private def box27686_29_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1265_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
private def box27686_29_gram1265_left : Option (Grid 12) := box27686_29_gram1265_leftRows.map Grid.ofRows
private theorem box27686_29_gram1265_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1265_run0 0 0 3 7 (33128308897353) false = box27686_29_gram1265_left := by decide +kernel

private def box27686_29_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1265_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
private def box27686_29_gram1265_right : Option (Grid 12) := box27686_29_gram1265_rightRows.map Grid.ofRows
private theorem box27686_29_gram1265_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1265_run0 0 0 3 7 (33128308897353) true = box27686_29_gram1265_right := by decide +kernel

private def box27686_29_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1265_left.bind (run row27686Orientation.signs 9 0x87a3a341403192308493a371437170313270))).map Grid.toRows)
private def box27686_29_gram1266_run0 : Option (Grid 12) := box27686_29_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1266_run0_eq : (box27686_29_gram1265_left.bind (run row27686Orientation.signs 9 0x87a3a341403192308493a371437170313270)) = box27686_29_gram1266_run0 := by decide +kernel

private theorem box27686_29_gram1266_run : box27686_29_gram1265_left.bind (run row27686Orientation.signs 9 0x87a3a341403192308493a371437170313270) = box27686_29_gram1266_run0 :=
  box27686_29_gram1266_run0_eq

private def box27686_29_gram1266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1266_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1266_left : Option (Grid 12) := box27686_29_gram1266_leftRows.map Grid.ofRows
private theorem box27686_29_gram1266_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1266_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1266_left := by decide +kernel

private def box27686_29_gram1266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1266_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1266_right : Option (Grid 12) := box27686_29_gram1266_rightRows.map Grid.ofRows
private theorem box27686_29_gram1266_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1266_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1266_right := by decide +kernel

private def box27686_29_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1266_left.bind (run row27686Orientation.signs 32 0x9187917487939783987387a1973171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a19731917481939783987387a197319174819397839873917387a19731981091749783817387a1981091749783817387a198408493817387a1984084738173807387a1))).map Grid.toRows)
private def box27686_29_gram1267_run0 : Option (Grid 12) := box27686_29_gram1267_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1267_run0_eq : (box27686_29_gram1266_left.bind (run row27686Orientation.signs 32 0x9187917487939783987387a1973171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a19731917481939783987387a197319174819397839873917387a19731981091749783817387a1981091749783817387a198408493817387a1984084738173807387a1)) = box27686_29_gram1267_run0 := by decide +kernel

private def box27686_29_gram1267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1267_run0.bind (run row27686Orientation.signs 29 0x9187917487939783987387a1973171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a19731))).map Grid.toRows)
private def box27686_29_gram1267_run32 : Option (Grid 12) := box27686_29_gram1267_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1267_run32_eq : (box27686_29_gram1267_run0.bind (run row27686Orientation.signs 29 0x9187917487939783987387a1973171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a19731)) = box27686_29_gram1267_run32 := by decide +kernel

private theorem box27686_29_gram1267_run : box27686_29_gram1266_left.bind (run row27686Orientation.signs 61 0x9187917487939783987387a1973171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a19731917481939783987387a197319174819397839873917387a19731981091749783817387a1981091749783817387a198408493817387a1984084738173807387a1) = box27686_29_gram1267_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x9187917487939783987387a1973171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a19731917481939783987387a197319174819397839873917387a19731981091749783817387a1981091749783817387a198408493817387a1984084738173807387a1 box27686_29_gram1267_run0_eq (box27686_29_gram1267_run32_eq)

def box27686_29_gram1267 : Tree 12 := .close 61 0x9187917487939783987387a1973171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a19731917481939783987387a197319174819397839873917387a19731981091749783817387a1981091749783817387a198408493817387a1984084738173807387a1
private theorem box27686_29_gram1267_checked : box27686_29_gram1267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1266_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1267_run (by decide +kernel)

private def box27686_29_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1266_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_29_gram1268_run0 : Option (Grid 12) := box27686_29_gram1268_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1268_run0_eq : (box27686_29_gram1266_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_29_gram1268_run0 := by decide +kernel

private theorem box27686_29_gram1268_run : box27686_29_gram1266_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_29_gram1268_run0 :=
  box27686_29_gram1268_run0_eq

private def box27686_29_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1268_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram1268_left : Option (Grid 12) := box27686_29_gram1268_leftRows.map Grid.ofRows
private theorem box27686_29_gram1268_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1268_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram1268_left := by decide +kernel

private def box27686_29_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1268_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram1268_right : Option (Grid 12) := box27686_29_gram1268_rightRows.map Grid.ofRows
private theorem box27686_29_gram1268_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1268_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram1268_right := by decide +kernel

private def box27686_29_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1268_left.bind (run row27686Orientation.signs 25 0xa983a341a490a370a94090a4a09490a3a983a0737051a34150414031a9409810a0738073914387a175a154a1a47143717031))).map Grid.toRows)
private def box27686_29_gram1269_run0 : Option (Grid 12) := box27686_29_gram1269_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1269_run0_eq : (box27686_29_gram1268_left.bind (run row27686Orientation.signs 25 0xa983a341a490a370a94090a4a09490a3a983a0737051a34150414031a9409810a0738073914387a175a154a1a47143717031)) = box27686_29_gram1269_run0 := by decide +kernel

private theorem box27686_29_gram1269_run : box27686_29_gram1268_left.bind (run row27686Orientation.signs 25 0xa983a341a490a370a94090a4a09490a3a983a0737051a34150414031a9409810a0738073914387a175a154a1a47143717031) = box27686_29_gram1269_run0 :=
  box27686_29_gram1269_run0_eq

def box27686_29_gram1269 : Tree 12 := .close 25 0xa983a341a490a370a94090a4a09490a3a983a0737051a34150414031a9409810a0738073914387a175a154a1a47143717031
private theorem box27686_29_gram1269_checked : box27686_29_gram1269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1268_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1269_run (by decide +kernel)

private def box27686_29_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1268_right.bind (run row27686Orientation.signs 32 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840b398b785b265917492a39783b573857381738073b79287a1a0918091b7818571847187419731903192a0a9409840b265b184917492a39783b57391738173807387a1a0918091b781847187419031b398b198b794917498a397839173817387a187419783817387a18741a94090a3b193a2735273817387413270a940b39898a390a38493a9838173a073a0517051874150415031a940984087a384938173847154715371a3414031981084a787a3a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram1270_run0 : Option (Grid 12) := box27686_29_gram1270_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1270_run0_eq : (box27686_29_gram1268_right.bind (run row27686Orientation.signs 32 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840b398b785b265917492a39783b573857381738073b79287a1a0918091b7818571847187419731903192a0a9409840b265b184917492a39783b57391738173807387a1a0918091b781847187419031b398b198b794917498a397839173817387a187419783817387a18741a94090a3b193a2735273817387413270a940b39898a390a38493a9838173a073a0517051874150415031a940984087a384938173847154715371a3414031981084a787a3a0738073914387a175a1a471a37143717031)) = box27686_29_gram1270_run0 := by decide +kernel

private def box27686_29_gram1270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1270_run0.bind (run row27686Orientation.signs 32 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840b398b785b265917492a39783b573857381738073b79287a1a0918091b7818571847187419731903192a0a9409840b265b184917492a39783b57391738173807387a1a0918091b781847187419031b398b198b794917498a397839173817387a187419783817387a18741a94090a3b193a2735273817387413270a940b39898a3))).map Grid.toRows)
private def box27686_29_gram1270_run32 : Option (Grid 12) := box27686_29_gram1270_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1270_run32_eq : (box27686_29_gram1270_run0.bind (run row27686Orientation.signs 32 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840b398b785b265917492a39783b573857381738073b79287a1a0918091b7818571847187419731903192a0a9409840b265b184917492a39783b57391738173807387a1a0918091b781847187419031b398b198b794917498a397839173817387a187419783817387a18741a94090a3b193a2735273817387413270a940b39898a3)) = box27686_29_gram1270_run32 := by decide +kernel

private def box27686_29_gram1270_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1270_run32.bind (run row27686Orientation.signs 32 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840b398b785b265917492a39783b573857381738073b79287a1a0918091b7818571847187419731903192a0a9409840b265b184917492a39783b573917381738073))).map Grid.toRows)
private def box27686_29_gram1270_run64 : Option (Grid 12) := box27686_29_gram1270_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1270_run64_eq : (box27686_29_gram1270_run32.bind (run row27686Orientation.signs 32 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840b398b785b265917492a39783b573857381738073b79287a1a0918091b7818571847187419731903192a0a9409840b265b184917492a39783b573917381738073)) = box27686_29_gram1270_run64 := by decide +kernel

private def box27686_29_gram1270_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1270_run64.bind (run row27686Orientation.signs 25 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840))).map Grid.toRows)
private def box27686_29_gram1270_run96 : Option (Grid 12) := box27686_29_gram1270_run96Rows.map Grid.ofRows
private theorem box27686_29_gram1270_run96_eq : (box27686_29_gram1270_run64.bind (run row27686Orientation.signs 25 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840)) = box27686_29_gram1270_run96 := by decide +kernel

private theorem box27686_29_gram1270_run : box27686_29_gram1268_right.bind (run row27686Orientation.signs 121 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840b398b785b265917492a39783b573857381738073b79287a1a0918091b7818571847187419731903192a0a9409840b265b184917492a39783b57391738173807387a1a0918091b781847187419031b398b198b794917498a397839173817387a187419783817387a18741a94090a3b193a2735273817387413270a940b39898a390a38493a9838173a073a0517051874150415031a940984087a384938173847154715371a3414031981084a787a3a0738073914387a175a1a471a37143717031) = box27686_29_gram1270_run96 :=
  run_from_eq row27686Orientation.signs 32 89 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840b398b785b265917492a39783b573857381738073b79287a1a0918091b7818571847187419731903192a0a9409840b265b184917492a39783b57391738173807387a1a0918091b781847187419031b398b198b794917498a397839173817387a187419783817387a18741a94090a3b193a2735273817387413270a940b39898a390a38493a9838173a073a0517051874150415031a940984087a384938173847154715371a3414031981084a787a3a0738073914387a175a1a471a37143717031 box27686_29_gram1270_run0_eq (run_from_eq row27686Orientation.signs 32 57 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840b398b785b265917492a39783b573857381738073b79287a1a0918091b7818571847187419731903192a0a9409840b265b184917492a39783b57391738173807387a1a0918091b781847187419031b398b198b794917498a397839173817387a187419783817387a18741a94090a3b193a2735273817387413270a940b39898a3 box27686_29_gram1270_run32_eq (run_from_eq row27686Orientation.signs 32 25 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840b398b785b265917492a39783b573857381738073b79287a1a0918091b7818571847187419731903192a0a9409840b265b184917492a39783b573917381738073 box27686_29_gram1270_run64_eq (box27686_29_gram1270_run96_eq)))

def box27686_29_gram1270 : Tree 12 := .close 121 0x735252b6b573b273b792973192a0a940b398b785b265917492a39783b5738573b273b79287a1a091857187419731a9409840b398b785b265917492a39783b573857381738073b79287a1a0918091b7818571847187419731903192a0a9409840b265b184917492a39783b57391738173807387a1a0918091b781847187419031b398b198b794917498a397839173817387a187419783817387a18741a94090a3b193a2735273817387413270a940b39898a390a38493a9838173a073a0517051874150415031a940984087a384938173847154715371a3414031981084a787a3a0738073914387a175a1a471a37143717031
private theorem box27686_29_gram1270_checked : box27686_29_gram1270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1268_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1270_run (by decide +kernel)

def box27686_29_gram1268 : Tree 12 := .split 2 0x87a3a341 1 7 (-84480856542188) box27686_29_gram1269 box27686_29_gram1270
private theorem box27686_29_gram1268_checked : box27686_29_gram1268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1266_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1268_run box27686_29_gram1268_left_eq box27686_29_gram1268_right_eq box27686_29_gram1269_checked box27686_29_gram1270_checked

def box27686_29_gram1266 : Tree 12 := .split 9 0x87a3a341403192308493a371437170313270 1 10 (108078129635756) box27686_29_gram1267 box27686_29_gram1268
private theorem box27686_29_gram1266_checked : box27686_29_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1265_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1266_run box27686_29_gram1266_left_eq box27686_29_gram1266_right_eq box27686_29_gram1267_checked box27686_29_gram1268_checked

private def box27686_29_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1265_right.bind (run row27686Orientation.signs 4 0x4031a37143717031))).map Grid.toRows)
private def box27686_29_gram1271_run0 : Option (Grid 12) := box27686_29_gram1271_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1271_run0_eq : (box27686_29_gram1265_right.bind (run row27686Orientation.signs 4 0x4031a37143717031)) = box27686_29_gram1271_run0 := by decide +kernel

private theorem box27686_29_gram1271_run : box27686_29_gram1265_right.bind (run row27686Orientation.signs 4 0x4031a37143717031) = box27686_29_gram1271_run0 :=
  box27686_29_gram1271_run0_eq

private def box27686_29_gram1271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1271_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1271_left : Option (Grid 12) := box27686_29_gram1271_leftRows.map Grid.ofRows
private theorem box27686_29_gram1271_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1271_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1271_left := by decide +kernel

private def box27686_29_gram1271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1271_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1271_right : Option (Grid 12) := box27686_29_gram1271_rightRows.map Grid.ofRows
private theorem box27686_29_gram1271_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1271_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1271_right := by decide +kernel

private def box27686_29_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1271_left.bind (run row27686Orientation.signs 31 0x7193978387a181909810719491749783807387a18091903181939873917397319810917497839840849384a098308473a073807387a1a34187a3a471a371))).map Grid.toRows)
private def box27686_29_gram1272_run0 : Option (Grid 12) := box27686_29_gram1272_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1272_run0_eq : (box27686_29_gram1271_left.bind (run row27686Orientation.signs 31 0x7193978387a181909810719491749783807387a18091903181939873917397319810917497839840849384a098308473a073807387a1a34187a3a471a371)) = box27686_29_gram1272_run0 := by decide +kernel

private theorem box27686_29_gram1272_run : box27686_29_gram1271_left.bind (run row27686Orientation.signs 31 0x7193978387a181909810719491749783807387a18091903181939873917397319810917497839840849384a098308473a073807387a1a34187a3a471a371) = box27686_29_gram1272_run0 :=
  box27686_29_gram1272_run0_eq

def box27686_29_gram1272 : Tree 12 := .close 31 0x7193978387a181909810719491749783807387a18091903181939873917397319810917497839840849384a098308473a073807387a1a34187a3a471a371
private theorem box27686_29_gram1272_checked : box27686_29_gram1272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1271_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1272_run (by decide +kernel)

private def box27686_29_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1271_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_29_gram1273_run0 : Option (Grid 12) := box27686_29_gram1273_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1273_run0_eq : (box27686_29_gram1271_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_29_gram1273_run0 := by decide +kernel

private theorem box27686_29_gram1273_run : box27686_29_gram1271_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_29_gram1273_run0 :=
  box27686_29_gram1273_run0_eq

private def box27686_29_gram1273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1273_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram1273_left : Option (Grid 12) := box27686_29_gram1273_leftRows.map Grid.ofRows
private theorem box27686_29_gram1273_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1273_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram1273_left := by decide +kernel

private def box27686_29_gram1273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1273_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram1273_right : Option (Grid 12) := box27686_29_gram1273_rightRows.map Grid.ofRows
private theorem box27686_29_gram1273_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1273_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram1273_right := by decide +kernel

private def box27686_29_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1273_left.bind (run row27686Orientation.signs 13 0xa094a983a073a341a9409810a0738073914387a1a47143717031))).map Grid.toRows)
private def box27686_29_gram1274_run0 : Option (Grid 12) := box27686_29_gram1274_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1274_run0_eq : (box27686_29_gram1273_left.bind (run row27686Orientation.signs 13 0xa094a983a073a341a9409810a0738073914387a1a47143717031)) = box27686_29_gram1274_run0 := by decide +kernel

private theorem box27686_29_gram1274_run : box27686_29_gram1273_left.bind (run row27686Orientation.signs 13 0xa094a983a073a341a9409810a0738073914387a1a47143717031) = box27686_29_gram1274_run0 :=
  box27686_29_gram1274_run0_eq

def box27686_29_gram1274 : Tree 12 := .close 13 0xa094a983a073a341a9409810a0738073914387a1a47143717031
private theorem box27686_29_gram1274_checked : box27686_29_gram1274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1273_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1274_run (by decide +kernel)

private def box27686_29_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1273_right.bind (run row27686Orientation.signs 32 0xb25353b2b562b281b571819032709810b398b19852b6b2657094b1849174819397839873b573b27382739173807387a184a18091b781874197319031b398b198b1849174819397839873917387a1847197319174b793b19381939783987352739173217387a132709740b398917484938193978398737051504198409740914087a38471547153717051a34150419731403184a08473a0738073914387a175a154a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram1275_run0 : Option (Grid 12) := box27686_29_gram1275_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1275_run0_eq : (box27686_29_gram1273_right.bind (run row27686Orientation.signs 32 0xb25353b2b562b281b571819032709810b398b19852b6b2657094b1849174819397839873b573b27382739173807387a184a18091b781874197319031b398b198b1849174819397839873917387a1847197319174b793b19381939783987352739173217387a132709740b398917484938193978398737051504198409740914087a38471547153717051a34150419731403184a08473a0738073914387a175a154a1a471a37143717031)) = box27686_29_gram1275_run0 := by decide +kernel

private def box27686_29_gram1275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1275_run0.bind (run row27686Orientation.signs 32 0xb25353b2b562b281b571819032709810b398b19852b6b2657094b1849174819397839873b573b27382739173807387a184a18091b781874197319031b398b198b1849174819397839873917387a1847197319174b793b19381939783987352739173217387a132709740))).map Grid.toRows)
private def box27686_29_gram1275_run32 : Option (Grid 12) := box27686_29_gram1275_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1275_run32_eq : (box27686_29_gram1275_run0.bind (run row27686Orientation.signs 32 0xb25353b2b562b281b571819032709810b398b19852b6b2657094b1849174819397839873b573b27382739173807387a184a18091b781874197319031b398b198b1849174819397839873917387a1847197319174b793b19381939783987352739173217387a132709740)) = box27686_29_gram1275_run32 := by decide +kernel

private def box27686_29_gram1275_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1275_run32.bind (run row27686Orientation.signs 21 0xb25353b2b562b281b571819032709810b398b19852b6b2657094b1849174819397839873b573b2738273))).map Grid.toRows)
private def box27686_29_gram1275_run64 : Option (Grid 12) := box27686_29_gram1275_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1275_run64_eq : (box27686_29_gram1275_run32.bind (run row27686Orientation.signs 21 0xb25353b2b562b281b571819032709810b398b19852b6b2657094b1849174819397839873b573b2738273)) = box27686_29_gram1275_run64 := by decide +kernel

private theorem box27686_29_gram1275_run : box27686_29_gram1273_right.bind (run row27686Orientation.signs 85 0xb25353b2b562b281b571819032709810b398b19852b6b2657094b1849174819397839873b573b27382739173807387a184a18091b781874197319031b398b198b1849174819397839873917387a1847197319174b793b19381939783987352739173217387a132709740b398917484938193978398737051504198409740914087a38471547153717051a34150419731403184a08473a0738073914387a175a154a1a471a37143717031) = box27686_29_gram1275_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0xb25353b2b562b281b571819032709810b398b19852b6b2657094b1849174819397839873b573b27382739173807387a184a18091b781874197319031b398b198b1849174819397839873917387a1847197319174b793b19381939783987352739173217387a132709740b398917484938193978398737051504198409740914087a38471547153717051a34150419731403184a08473a0738073914387a175a154a1a471a37143717031 box27686_29_gram1275_run0_eq (run_from_eq row27686Orientation.signs 32 21 0xb25353b2b562b281b571819032709810b398b19852b6b2657094b1849174819397839873b573b27382739173807387a184a18091b781874197319031b398b198b1849174819397839873917387a1847197319174b793b19381939783987352739173217387a132709740 box27686_29_gram1275_run32_eq (box27686_29_gram1275_run64_eq))

def box27686_29_gram1275 : Tree 12 := .close 85 0xb25353b2b562b281b571819032709810b398b19852b6b2657094b1849174819397839873b573b27382739173807387a184a18091b781874197319031b398b198b1849174819397839873917387a1847197319174b793b19381939783987352739173217387a132709740b398917484938193978398737051504198409740914087a38471547153717051a34150419731403184a08473a0738073914387a175a154a1a471a37143717031
private theorem box27686_29_gram1275_checked : box27686_29_gram1275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1273_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1275_run (by decide +kernel)

def box27686_29_gram1273 : Tree 12 := .split 2 0x87a3a341 1 7 (-84480856542188) box27686_29_gram1274 box27686_29_gram1275
private theorem box27686_29_gram1273_checked : box27686_29_gram1273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1271_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1273_run box27686_29_gram1273_left_eq box27686_29_gram1273_right_eq box27686_29_gram1274_checked box27686_29_gram1275_checked

def box27686_29_gram1271 : Tree 12 := .split 4 0x4031a37143717031 1 10 (108078129635756) box27686_29_gram1272 box27686_29_gram1273
private theorem box27686_29_gram1271_checked : box27686_29_gram1271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1265_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1271_run box27686_29_gram1271_left_eq box27686_29_gram1271_right_eq box27686_29_gram1272_checked box27686_29_gram1273_checked

def box27686_29_gram1265 : Tree 12 := .split 4 0x43a7a471a3717031 3 7 (33128308897353) box27686_29_gram1266 box27686_29_gram1271
private theorem box27686_29_gram1265_checked : box27686_29_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1259_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1265_run box27686_29_gram1265_left_eq box27686_29_gram1265_right_eq box27686_29_gram1266_checked box27686_29_gram1271_checked

def box27686_29_gram1259 : Tree 12 := .split 2 0xa941a471 1 7 (-95511602917857) box27686_29_gram1260 box27686_29_gram1265
private theorem box27686_29_gram1259_checked : box27686_29_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1253_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1259_run box27686_29_gram1259_left_eq box27686_29_gram1259_right_eq box27686_29_gram1260_checked box27686_29_gram1265_checked

def box27686_29_gram1253 : Tree 12 := .split 0 0x0 1 10 (96827986068339) box27686_29_gram1254 box27686_29_gram1259
theorem box27686_29_gram1253_checked : box27686_29_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1252_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1253_run box27686_29_gram1253_left_eq box27686_29_gram1253_right_eq box27686_29_gram1254_checked box27686_29_gram1259_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
