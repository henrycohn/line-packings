module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram561_left.bind (run row27686Orientation.signs 7 0x9230a94195419143a47143717031))).map Grid.toRows)
private def box27686_3_gram562_run0 : Option (Grid 12) := box27686_3_gram562_run0Rows.map Grid.ofRows
private theorem box27686_3_gram562_run0_eq : (box27686_3_gram561_left.bind (run row27686Orientation.signs 7 0x9230a94195419143a47143717031)) = box27686_3_gram562_run0 := by decide +kernel

private theorem box27686_3_gram562_run : box27686_3_gram561_left.bind (run row27686Orientation.signs 7 0x9230a94195419143a47143717031) = box27686_3_gram562_run0 :=
  box27686_3_gram562_run0_eq

private def box27686_3_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram562_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram562_left : Option (Grid 12) := box27686_3_gram562_leftRows.map Grid.ofRows
private theorem box27686_3_gram562_left_eq : splitChild? row27686Orientation.signs box27686_3_gram562_run0 0 0 1 10 (133535555458154) false = box27686_3_gram562_left := by decide +kernel

private def box27686_3_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram562_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram562_right : Option (Grid 12) := box27686_3_gram562_rightRows.map Grid.ofRows
private theorem box27686_3_gram562_right_eq : splitChild? row27686Orientation.signs box27686_3_gram562_run0 0 0 1 10 (133535555458154) true = box27686_3_gram562_right := by decide +kernel

private def box27686_3_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram562_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_3_gram563_run0 : Option (Grid 12) := box27686_3_gram563_run0Rows.map Grid.ofRows
private theorem box27686_3_gram563_run0_eq : (box27686_3_gram562_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_3_gram563_run0 := by decide +kernel

private theorem box27686_3_gram563_run : box27686_3_gram562_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_3_gram563_run0 :=
  box27686_3_gram563_run0_eq

private def box27686_3_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram563_run0 0 0 3 7 (22773149462196) false).map Grid.toRows)
private def box27686_3_gram563_left : Option (Grid 12) := box27686_3_gram563_leftRows.map Grid.ofRows
private theorem box27686_3_gram563_left_eq : splitChild? row27686Orientation.signs box27686_3_gram563_run0 0 0 3 7 (22773149462196) false = box27686_3_gram563_left := by decide +kernel

private def box27686_3_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram563_run0 0 0 3 7 (22773149462196) true).map Grid.toRows)
private def box27686_3_gram563_right : Option (Grid 12) := box27686_3_gram563_rightRows.map Grid.ofRows
private theorem box27686_3_gram563_right_eq : splitChild? row27686Orientation.signs box27686_3_gram563_run0 0 0 3 7 (22773149462196) true = box27686_3_gram563_right := by decide +kernel

private theorem box27686_3_gram564_run : box27686_3_gram563_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram563_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram563_left

private def box27686_3_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram563_left 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram564_left : Option (Grid 12) := box27686_3_gram564_leftRows.map Grid.ofRows
private theorem box27686_3_gram564_left_eq : splitChild? row27686Orientation.signs box27686_3_gram563_left 0 0 1 7 (-98039955711044) false = box27686_3_gram564_left := by decide +kernel

private def box27686_3_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram563_left 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram564_right : Option (Grid 12) := box27686_3_gram564_rightRows.map Grid.ofRows
private theorem box27686_3_gram564_right_eq : splitChild? row27686Orientation.signs box27686_3_gram563_left 0 0 1 7 (-98039955711044) true = box27686_3_gram564_right := by decide +kernel

private def box27686_3_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram564_left.bind (run row27686Orientation.signs 10 0xa094a983981080a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_3_gram565_run0 : Option (Grid 12) := box27686_3_gram565_run0Rows.map Grid.ofRows
private theorem box27686_3_gram565_run0_eq : (box27686_3_gram564_left.bind (run row27686Orientation.signs 10 0xa094a983981080a3a0739143a471a37143717031)) = box27686_3_gram565_run0 := by decide +kernel

private theorem box27686_3_gram565_run : box27686_3_gram564_left.bind (run row27686Orientation.signs 10 0xa094a983981080a3a0739143a471a37143717031) = box27686_3_gram565_run0 :=
  box27686_3_gram565_run0_eq

def box27686_3_gram565 : Tree 12 := .close 10 0xa094a983981080a3a0739143a471a37143717031
private theorem box27686_3_gram565_checked : box27686_3_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram564_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram565_run (by decide +kernel)

private def box27686_3_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram564_right.bind (run row27686Orientation.signs 17 0x80a4a0948493a9839873a0738073809198719731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_3_gram566_run0 : Option (Grid 12) := box27686_3_gram566_run0Rows.map Grid.ofRows
private theorem box27686_3_gram566_run0_eq : (box27686_3_gram564_right.bind (run row27686Orientation.signs 17 0x80a4a0948493a9839873a0738073809198719731403187a39143a471a37143717031)) = box27686_3_gram566_run0 := by decide +kernel

private theorem box27686_3_gram566_run : box27686_3_gram564_right.bind (run row27686Orientation.signs 17 0x80a4a0948493a9839873a0738073809198719731403187a39143a471a37143717031) = box27686_3_gram566_run0 :=
  box27686_3_gram566_run0_eq

def box27686_3_gram566 : Tree 12 := .close 17 0x80a4a0948493a9839873a0738073809198719731403187a39143a471a37143717031
private theorem box27686_3_gram566_checked : box27686_3_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram564_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram566_run (by decide +kernel)

def box27686_3_gram564 : Tree 12 := .split 0 0x0 1 7 (-98039955711044) box27686_3_gram565 box27686_3_gram566
private theorem box27686_3_gram564_checked : box27686_3_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram563_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram564_run box27686_3_gram564_left_eq box27686_3_gram564_right_eq box27686_3_gram565_checked box27686_3_gram566_checked

private def box27686_3_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram563_right.bind (run row27686Orientation.signs 32 0x81a771948793819397839873917387a197318190981091749783807387a187a3a341a490a94098408493a98384a0984084a584938573807387a3a073a051a34140315073a37143717031))).map Grid.toRows)
private def box27686_3_gram567_run0 : Option (Grid 12) := box27686_3_gram567_run0Rows.map Grid.ofRows
private theorem box27686_3_gram567_run0_eq : (box27686_3_gram563_right.bind (run row27686Orientation.signs 32 0x81a771948793819397839873917387a197318190981091749783807387a187a3a341a490a94098408493a98384a0984084a584938573807387a3a073a051a34140315073a37143717031)) = box27686_3_gram567_run0 := by decide +kernel

private def box27686_3_gram567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram567_run0.bind (run row27686Orientation.signs 5 0x81a77194879381939783))).map Grid.toRows)
private def box27686_3_gram567_run32 : Option (Grid 12) := box27686_3_gram567_run32Rows.map Grid.ofRows
private theorem box27686_3_gram567_run32_eq : (box27686_3_gram567_run0.bind (run row27686Orientation.signs 5 0x81a77194879381939783)) = box27686_3_gram567_run32 := by decide +kernel

private theorem box27686_3_gram567_run : box27686_3_gram563_right.bind (run row27686Orientation.signs 37 0x81a771948793819397839873917387a197318190981091749783807387a187a3a341a490a94098408493a98384a0984084a584938573807387a3a073a051a34140315073a37143717031) = box27686_3_gram567_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x81a771948793819397839873917387a197318190981091749783807387a187a3a341a490a94098408493a98384a0984084a584938573807387a3a073a051a34140315073a37143717031 box27686_3_gram567_run0_eq (box27686_3_gram567_run32_eq)

def box27686_3_gram567 : Tree 12 := .close 37 0x81a771948793819397839873917387a197318190981091749783807387a187a3a341a490a94098408493a98384a0984084a584938573807387a3a073a051a34140315073a37143717031
private theorem box27686_3_gram567_checked : box27686_3_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram563_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram567_run (by decide +kernel)

def box27686_3_gram563 : Tree 12 := .split 3 0x75a154a1a471 3 7 (22773149462196) box27686_3_gram564 box27686_3_gram567
private theorem box27686_3_gram563_checked : box27686_3_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram562_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram563_run box27686_3_gram563_left_eq box27686_3_gram563_right_eq box27686_3_gram564_checked box27686_3_gram567_checked

private def box27686_3_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram562_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_3_gram568_run0 : Option (Grid 12) := box27686_3_gram568_run0Rows.map Grid.ofRows
private theorem box27686_3_gram568_run0_eq : (box27686_3_gram562_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_3_gram568_run0 := by decide +kernel

private theorem box27686_3_gram568_run : box27686_3_gram562_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_3_gram568_run0 :=
  box27686_3_gram568_run0_eq

private def box27686_3_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram568_run0 0 0 3 7 (22773149462196) false).map Grid.toRows)
private def box27686_3_gram568_left : Option (Grid 12) := box27686_3_gram568_leftRows.map Grid.ofRows
private theorem box27686_3_gram568_left_eq : splitChild? row27686Orientation.signs box27686_3_gram568_run0 0 0 3 7 (22773149462196) false = box27686_3_gram568_left := by decide +kernel

private def box27686_3_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram568_run0 0 0 3 7 (22773149462196) true).map Grid.toRows)
private def box27686_3_gram568_right : Option (Grid 12) := box27686_3_gram568_rightRows.map Grid.ofRows
private theorem box27686_3_gram568_right_eq : splitChild? row27686Orientation.signs box27686_3_gram568_run0 0 0 3 7 (22773149462196) true = box27686_3_gram568_right := by decide +kernel

private def box27686_3_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram568_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_3_gram569_run0 : Option (Grid 12) := box27686_3_gram569_run0Rows.map Grid.ofRows
private theorem box27686_3_gram569_run0_eq : (box27686_3_gram568_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_3_gram569_run0 := by decide +kernel

private theorem box27686_3_gram569_run : box27686_3_gram568_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_3_gram569_run0 :=
  box27686_3_gram569_run0_eq

private def box27686_3_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram569_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram569_left : Option (Grid 12) := box27686_3_gram569_leftRows.map Grid.ofRows
private theorem box27686_3_gram569_left_eq : splitChild? row27686Orientation.signs box27686_3_gram569_run0 0 0 1 10 (145367422040525) false = box27686_3_gram569_left := by decide +kernel

private def box27686_3_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram569_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram569_right : Option (Grid 12) := box27686_3_gram569_rightRows.map Grid.ofRows
private theorem box27686_3_gram569_right_eq : splitChild? row27686Orientation.signs box27686_3_gram569_run0 0 0 1 10 (145367422040525) true = box27686_3_gram569_right := by decide +kernel

private def box27686_3_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram569_left.bind (run row27686Orientation.signs 8 0x8573a34187a375a1a471a371a051a341))).map Grid.toRows)
private def box27686_3_gram570_run0 : Option (Grid 12) := box27686_3_gram570_run0Rows.map Grid.ofRows
private theorem box27686_3_gram570_run0_eq : (box27686_3_gram569_left.bind (run row27686Orientation.signs 8 0x8573a34187a375a1a471a371a051a341)) = box27686_3_gram570_run0 := by decide +kernel

private theorem box27686_3_gram570_run : box27686_3_gram569_left.bind (run row27686Orientation.signs 8 0x8573a34187a375a1a471a371a051a341) = box27686_3_gram570_run0 :=
  box27686_3_gram570_run0_eq

private def box27686_3_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram570_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram570_left : Option (Grid 12) := box27686_3_gram570_leftRows.map Grid.ofRows
private theorem box27686_3_gram570_left_eq : splitChild? row27686Orientation.signs box27686_3_gram570_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram570_left := by decide +kernel

private def box27686_3_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram570_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram570_right : Option (Grid 12) := box27686_3_gram570_rightRows.map Grid.ofRows
private theorem box27686_3_gram570_right_eq : splitChild? row27686Orientation.signs box27686_3_gram570_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram570_right := by decide +kernel

private def box27686_3_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram570_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a940a983a07380739853954354a1a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram571_run0 : Option (Grid 12) := box27686_3_gram571_run0Rows.map Grid.ofRows
private theorem box27686_3_gram571_run0_eq : (box27686_3_gram570_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a940a983a07380739853954354a1a471a371537143717031)) = box27686_3_gram571_run0 := by decide +kernel

private theorem box27686_3_gram571_run : box27686_3_gram570_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a940a983a07380739853954354a1a471a371537143717031) = box27686_3_gram571_run0 :=
  box27686_3_gram571_run0_eq

def box27686_3_gram571 : Tree 12 := .close 16 0xa983a34198a0a490a940a983a07380739853954354a1a471a371537143717031
private theorem box27686_3_gram571_checked : box27686_3_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram570_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram571_run (by decide +kernel)

private def box27686_3_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram570_right.bind (run row27686Orientation.signs 24 0xa094a08490a38493a983a07380738091a341403198a0a940984087a380a38493a9838473a0739143a471a37143717031))).map Grid.toRows)
private def box27686_3_gram572_run0 : Option (Grid 12) := box27686_3_gram572_run0Rows.map Grid.ofRows
private theorem box27686_3_gram572_run0_eq : (box27686_3_gram570_right.bind (run row27686Orientation.signs 24 0xa094a08490a38493a983a07380738091a341403198a0a940984087a380a38493a9838473a0739143a471a37143717031)) = box27686_3_gram572_run0 := by decide +kernel

private theorem box27686_3_gram572_run : box27686_3_gram570_right.bind (run row27686Orientation.signs 24 0xa094a08490a38493a983a07380738091a341403198a0a940984087a380a38493a9838473a0739143a471a37143717031) = box27686_3_gram572_run0 :=
  box27686_3_gram572_run0_eq

def box27686_3_gram572 : Tree 12 := .close 24 0xa094a08490a38493a983a07380738091a341403198a0a940984087a380a38493a9838473a0739143a471a37143717031
private theorem box27686_3_gram572_checked : box27686_3_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram570_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram572_run (by decide +kernel)

def box27686_3_gram570 : Tree 12 := .split 8 0x8573a34187a375a1a471a371a051a341 1 7 (-98039955711044) box27686_3_gram571 box27686_3_gram572
private theorem box27686_3_gram570_checked : box27686_3_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram569_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram570_run box27686_3_gram570_left_eq box27686_3_gram570_right_eq box27686_3_gram571_checked box27686_3_gram572_checked

private def box27686_3_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram569_right.bind (run row27686Orientation.signs 15 0x9840849398408493807384a798a387a3a341a94087a175a1a471a051a041))).map Grid.toRows)
private def box27686_3_gram573_run0 : Option (Grid 12) := box27686_3_gram573_run0Rows.map Grid.ofRows
private theorem box27686_3_gram573_run0_eq : (box27686_3_gram569_right.bind (run row27686Orientation.signs 15 0x9840849398408493807384a798a387a3a341a94087a175a1a471a051a041)) = box27686_3_gram573_run0 := by decide +kernel

private theorem box27686_3_gram573_run : box27686_3_gram569_right.bind (run row27686Orientation.signs 15 0x9840849398408493807384a798a387a3a341a94087a175a1a471a051a041) = box27686_3_gram573_run0 :=
  box27686_3_gram573_run0_eq

private def box27686_3_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram573_run0 0 0 1 7 (-98039955711044) false).map Grid.toRows)
private def box27686_3_gram573_left : Option (Grid 12) := box27686_3_gram573_leftRows.map Grid.ofRows
private theorem box27686_3_gram573_left_eq : splitChild? row27686Orientation.signs box27686_3_gram573_run0 0 0 1 7 (-98039955711044) false = box27686_3_gram573_left := by decide +kernel

private def box27686_3_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram573_run0 0 0 1 7 (-98039955711044) true).map Grid.toRows)
private def box27686_3_gram573_right : Option (Grid 12) := box27686_3_gram573_rightRows.map Grid.ofRows
private theorem box27686_3_gram573_right_eq : splitChild? row27686Orientation.signs box27686_3_gram573_run0 0 0 1 7 (-98039955711044) true = box27686_3_gram573_right := by decide +kernel

private def box27686_3_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram573_left.bind (run row27686Orientation.signs 32 0x75b3b7a3b793ba73b763b7926352ba32763292a032a0a940974063b9b3a9b398a09490a3a9839873a27352736372a341a04140313270a9409840974084a797a387a38493a073807375a1a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram574_run0 : Option (Grid 12) := box27686_3_gram574_run0Rows.map Grid.ofRows
private theorem box27686_3_gram574_run0_eq : (box27686_3_gram573_left.bind (run row27686Orientation.signs 32 0x75b3b7a3b793ba73b763b7926352ba32763292a032a0a940974063b9b3a9b398a09490a3a9839873a27352736372a341a04140313270a9409840974084a797a387a38493a073807375a1a471a371537143717031)) = box27686_3_gram574_run0 := by decide +kernel

private def box27686_3_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram574_run0.bind (run row27686Orientation.signs 10 0x75b3b7a3b793ba73b763b7926352ba32763292a0))).map Grid.toRows)
private def box27686_3_gram574_run32 : Option (Grid 12) := box27686_3_gram574_run32Rows.map Grid.ofRows
private theorem box27686_3_gram574_run32_eq : (box27686_3_gram574_run0.bind (run row27686Orientation.signs 10 0x75b3b7a3b793ba73b763b7926352ba32763292a0)) = box27686_3_gram574_run32 := by decide +kernel

private theorem box27686_3_gram574_run : box27686_3_gram573_left.bind (run row27686Orientation.signs 42 0x75b3b7a3b793ba73b763b7926352ba32763292a032a0a940974063b9b3a9b398a09490a3a9839873a27352736372a341a04140313270a9409840974084a797a387a38493a073807375a1a471a371537143717031) = box27686_3_gram574_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x75b3b7a3b793ba73b763b7926352ba32763292a032a0a940974063b9b3a9b398a09490a3a9839873a27352736372a341a04140313270a9409840974084a797a387a38493a073807375a1a471a371537143717031 box27686_3_gram574_run0_eq (box27686_3_gram574_run32_eq)

def box27686_3_gram574 : Tree 12 := .close 42 0x75b3b7a3b793ba73b763b7926352ba32763292a032a0a940974063b9b3a9b398a09490a3a9839873a27352736372a341a04140313270a9409840974084a797a387a38493a073807375a1a471a371537143717031
private theorem box27686_3_gram574_checked : box27686_3_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram573_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram574_run (by decide +kernel)

private def box27686_3_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram573_right.bind (run row27686Orientation.signs 32 0x96b898b696a595629671a621862192a0a940914086b961a5917497a392a390a3a983987395738273817376929672a05187415031a62192a0a940974084a797a387a392a390a387938493a983a27352732173765363725371a051a3415031403132709840974084a761a5a67597a387a390a38493a983a073807387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram575_run0 : Option (Grid 12) := box27686_3_gram575_run0Rows.map Grid.ofRows
private theorem box27686_3_gram575_run0_eq : (box27686_3_gram573_right.bind (run row27686Orientation.signs 32 0x96b898b696a595629671a621862192a0a940914086b961a5917497a392a390a3a983987395738273817376929672a05187415031a62192a0a940974084a797a387a392a390a387938493a983a27352732173765363725371a051a3415031403132709840974084a761a5a67597a387a390a38493a983a073807387a175a1a471a371537143717031)) = box27686_3_gram575_run0 := by decide +kernel

private def box27686_3_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram575_run0.bind (run row27686Orientation.signs 32 0x96b898b696a595629671a621862192a0a940914086b961a5917497a392a390a3a983987395738273817376929672a05187415031a62192a0a940974084a797a387a392a390a38793))).map Grid.toRows)
private def box27686_3_gram575_run32 : Option (Grid 12) := box27686_3_gram575_run32Rows.map Grid.ofRows
private theorem box27686_3_gram575_run32_eq : (box27686_3_gram575_run0.bind (run row27686Orientation.signs 32 0x96b898b696a595629671a621862192a0a940914086b961a5917497a392a390a3a983987395738273817376929672a05187415031a62192a0a940974084a797a387a392a390a38793)) = box27686_3_gram575_run32 := by decide +kernel

private def box27686_3_gram575_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram575_run32.bind (run row27686Orientation.signs 4 0x96b898b696a59562))).map Grid.toRows)
private def box27686_3_gram575_run64 : Option (Grid 12) := box27686_3_gram575_run64Rows.map Grid.ofRows
private theorem box27686_3_gram575_run64_eq : (box27686_3_gram575_run32.bind (run row27686Orientation.signs 4 0x96b898b696a59562)) = box27686_3_gram575_run64 := by decide +kernel

private theorem box27686_3_gram575_run : box27686_3_gram573_right.bind (run row27686Orientation.signs 68 0x96b898b696a595629671a621862192a0a940914086b961a5917497a392a390a3a983987395738273817376929672a05187415031a62192a0a940974084a797a387a392a390a387938493a983a27352732173765363725371a051a3415031403132709840974084a761a5a67597a387a390a38493a983a073807387a175a1a471a371537143717031) = box27686_3_gram575_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x96b898b696a595629671a621862192a0a940914086b961a5917497a392a390a3a983987395738273817376929672a05187415031a62192a0a940974084a797a387a392a390a387938493a983a27352732173765363725371a051a3415031403132709840974084a761a5a67597a387a390a38493a983a073807387a175a1a471a371537143717031 box27686_3_gram575_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x96b898b696a595629671a621862192a0a940914086b961a5917497a392a390a3a983987395738273817376929672a05187415031a62192a0a940974084a797a387a392a390a38793 box27686_3_gram575_run32_eq (box27686_3_gram575_run64_eq))

def box27686_3_gram575 : Tree 12 := .close 68 0x96b898b696a595629671a621862192a0a940914086b961a5917497a392a390a3a983987395738273817376929672a05187415031a62192a0a940974084a797a387a392a390a387938493a983a27352732173765363725371a051a3415031403132709840974084a761a5a67597a387a390a38493a983a073807387a175a1a471a371537143717031
private theorem box27686_3_gram575_checked : box27686_3_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram573_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram575_run (by decide +kernel)

def box27686_3_gram573 : Tree 12 := .split 15 0x9840849398408493807384a798a387a3a341a94087a175a1a471a051a041 1 7 (-98039955711044) box27686_3_gram574 box27686_3_gram575
private theorem box27686_3_gram573_checked : box27686_3_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram569_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram573_run box27686_3_gram573_left_eq box27686_3_gram573_right_eq box27686_3_gram574_checked box27686_3_gram575_checked

def box27686_3_gram569 : Tree 12 := .split 2 0x40314371 1 10 (145367422040525) box27686_3_gram570 box27686_3_gram573
private theorem box27686_3_gram569_checked : box27686_3_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram568_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram569_run box27686_3_gram569_left_eq box27686_3_gram569_right_eq box27686_3_gram570_checked box27686_3_gram573_checked

private def box27686_3_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram568_right.bind (run row27686Orientation.signs 10 0xa9409140a073a341403132709143637143717031))).map Grid.toRows)
private def box27686_3_gram576_run0 : Option (Grid 12) := box27686_3_gram576_run0Rows.map Grid.ofRows
private theorem box27686_3_gram576_run0_eq : (box27686_3_gram568_right.bind (run row27686Orientation.signs 10 0xa9409140a073a341403132709143637143717031)) = box27686_3_gram576_run0 := by decide +kernel

private theorem box27686_3_gram576_run : box27686_3_gram568_right.bind (run row27686Orientation.signs 10 0xa9409140a073a341403132709143637143717031) = box27686_3_gram576_run0 :=
  box27686_3_gram576_run0_eq

private def box27686_3_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram576_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram576_left : Option (Grid 12) := box27686_3_gram576_leftRows.map Grid.ofRows
private theorem box27686_3_gram576_left_eq : splitChild? row27686Orientation.signs box27686_3_gram576_run0 0 0 1 10 (145367422040525) false = box27686_3_gram576_left := by decide +kernel

private def box27686_3_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram576_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram576_right : Option (Grid 12) := box27686_3_gram576_rightRows.map Grid.ofRows
private theorem box27686_3_gram576_right_eq : splitChild? row27686Orientation.signs box27686_3_gram576_run0 0 0 1 10 (145367422040525) true = box27686_3_gram576_right := by decide +kernel

private def box27686_3_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram576_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273a34132a0a490b3a943a7a983b783a273a073a34132a0a490a940b398b79490a38793a9839873a27398a0a940984087a380a38493a983a0739871a341974084a797a387a375a1a471a051a341))).map Grid.toRows)
private def box27686_3_gram577_run0 : Option (Grid 12) := box27686_3_gram577_run0Rows.map Grid.ofRows
private theorem box27686_3_gram577_run0_eq : (box27686_3_gram576_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273a34132a0a490b3a943a7a983b783a273a073a34132a0a490a940b398b79490a38793a9839873a27398a0a940984087a380a38493a983a0739871a341974084a797a387a375a1a471a051a341)) = box27686_3_gram577_run0 := by decide +kernel

private def box27686_3_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram577_run0.bind (run row27686Orientation.signs 11 0x52b6b2a3b573a2735273a34132a0a490b3a943a7a983))).map Grid.toRows)
private def box27686_3_gram577_run32 : Option (Grid 12) := box27686_3_gram577_run32Rows.map Grid.ofRows
private theorem box27686_3_gram577_run32_eq : (box27686_3_gram577_run0.bind (run row27686Orientation.signs 11 0x52b6b2a3b573a2735273a34132a0a490b3a943a7a983)) = box27686_3_gram577_run32 := by decide +kernel

private theorem box27686_3_gram577_run : box27686_3_gram576_left.bind (run row27686Orientation.signs 43 0x52b6b2a3b573a2735273a34132a0a490b3a943a7a983b783a273a073a34132a0a490a940b398b79490a38793a9839873a27398a0a940984087a380a38493a983a0739871a341974084a797a387a375a1a471a051a341) = box27686_3_gram577_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b2a3b573a2735273a34132a0a490b3a943a7a983b783a273a073a34132a0a490a940b398b79490a38793a9839873a27398a0a940984087a380a38493a983a0739871a341974084a797a387a375a1a471a051a341 box27686_3_gram577_run0_eq (box27686_3_gram577_run32_eq)

def box27686_3_gram577 : Tree 12 := .close 43 0x52b6b2a3b573a2735273a34132a0a490b3a943a7a983b783a273a073a34132a0a490a940b398b79490a38793a9839873a27398a0a940984087a380a38493a983a0739871a341974084a797a387a375a1a471a051a341
private theorem box27686_3_gram577_checked : box27686_3_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram576_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram577_run (by decide +kernel)

private def box27686_3_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram576_right.bind (run row27686Orientation.signs 32 0xa39696a563a5a695a96595a3a693a983a382956296718261a65186b996b861a592a3a69386b996b896718621632161a576a28261a651a621862161a59873a2738273527321736351a62132a0984084a761a587938493a983a273a62192a032a0984084a761a587938493a983a27321738073a62132a0a940984084a787938493a2732173a051503132a0984084a787a384939573a273a07380735371a34132a0974061a598a397a387a3a27375a1a471a051a341a041))).map Grid.toRows)
private def box27686_3_gram578_run0 : Option (Grid 12) := box27686_3_gram578_run0Rows.map Grid.ofRows
private theorem box27686_3_gram578_run0_eq : (box27686_3_gram576_right.bind (run row27686Orientation.signs 32 0xa39696a563a5a695a96595a3a693a983a382956296718261a65186b996b861a592a3a69386b996b896718621632161a576a28261a651a621862161a59873a2738273527321736351a62132a0984084a761a587938493a983a273a62192a032a0984084a761a587938493a983a27321738073a62132a0a940984084a787938493a2732173a051503132a0984084a787a384939573a273a07380735371a34132a0974061a598a397a387a3a27375a1a471a051a341a041)) = box27686_3_gram578_run0 := by decide +kernel

private def box27686_3_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram578_run0.bind (run row27686Orientation.signs 32 0xa39696a563a5a695a96595a3a693a983a382956296718261a65186b996b861a592a3a69386b996b896718621632161a576a28261a651a621862161a59873a2738273527321736351a62132a0984084a761a587938493a983a273a62192a032a0984084a761a587938493a983a27321738073a62132a0))).map Grid.toRows)
private def box27686_3_gram578_run32 : Option (Grid 12) := box27686_3_gram578_run32Rows.map Grid.ofRows
private theorem box27686_3_gram578_run32_eq : (box27686_3_gram578_run0.bind (run row27686Orientation.signs 32 0xa39696a563a5a695a96595a3a693a983a382956296718261a65186b996b861a592a3a69386b996b896718621632161a576a28261a651a621862161a59873a2738273527321736351a62132a0984084a761a587938493a983a273a62192a032a0984084a761a587938493a983a27321738073a62132a0)) = box27686_3_gram578_run32 := by decide +kernel

private def box27686_3_gram578_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram578_run32.bind (run row27686Orientation.signs 27 0xa39696a563a5a695a96595a3a693a983a382956296718261a65186b996b861a592a3a69386b996b896718621632161a576a28261a651))).map Grid.toRows)
private def box27686_3_gram578_run64 : Option (Grid 12) := box27686_3_gram578_run64Rows.map Grid.ofRows
private theorem box27686_3_gram578_run64_eq : (box27686_3_gram578_run32.bind (run row27686Orientation.signs 27 0xa39696a563a5a695a96595a3a693a983a382956296718261a65186b996b861a592a3a69386b996b896718621632161a576a28261a651)) = box27686_3_gram578_run64 := by decide +kernel

private theorem box27686_3_gram578_run : box27686_3_gram576_right.bind (run row27686Orientation.signs 91 0xa39696a563a5a695a96595a3a693a983a382956296718261a65186b996b861a592a3a69386b996b896718621632161a576a28261a651a621862161a59873a2738273527321736351a62132a0984084a761a587938493a983a273a62192a032a0984084a761a587938493a983a27321738073a62132a0a940984084a787938493a2732173a051503132a0984084a787a384939573a273a07380735371a34132a0974061a598a397a387a3a27375a1a471a051a341a041) = box27686_3_gram578_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0xa39696a563a5a695a96595a3a693a983a382956296718261a65186b996b861a592a3a69386b996b896718621632161a576a28261a651a621862161a59873a2738273527321736351a62132a0984084a761a587938493a983a273a62192a032a0984084a761a587938493a983a27321738073a62132a0a940984084a787938493a2732173a051503132a0984084a787a384939573a273a07380735371a34132a0974061a598a397a387a3a27375a1a471a051a341a041 box27686_3_gram578_run0_eq (run_from_eq row27686Orientation.signs 32 27 0xa39696a563a5a695a96595a3a693a983a382956296718261a65186b996b861a592a3a69386b996b896718621632161a576a28261a651a621862161a59873a2738273527321736351a62132a0984084a761a587938493a983a273a62192a032a0984084a761a587938493a983a27321738073a62132a0 box27686_3_gram578_run32_eq (box27686_3_gram578_run64_eq))

def box27686_3_gram578 : Tree 12 := .close 91 0xa39696a563a5a695a96595a3a693a983a382956296718261a65186b996b861a592a3a69386b996b896718621632161a576a28261a651a621862161a59873a2738273527321736351a62132a0984084a761a587938493a983a273a62192a032a0984084a761a587938493a983a27321738073a62132a0a940984084a787938493a2732173a051503132a0984084a787a384939573a273a07380735371a34132a0974061a598a397a387a3a27375a1a471a051a341a041
private theorem box27686_3_gram578_checked : box27686_3_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram576_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram578_run (by decide +kernel)

def box27686_3_gram576 : Tree 12 := .split 10 0xa9409140a073a341403132709143637143717031 1 10 (145367422040525) box27686_3_gram577 box27686_3_gram578
private theorem box27686_3_gram576_checked : box27686_3_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram568_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram576_run box27686_3_gram576_left_eq box27686_3_gram576_right_eq box27686_3_gram577_checked box27686_3_gram578_checked

def box27686_3_gram568 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (22773149462196) box27686_3_gram569 box27686_3_gram576
private theorem box27686_3_gram568_checked : box27686_3_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram562_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram568_run box27686_3_gram568_left_eq box27686_3_gram568_right_eq box27686_3_gram569_checked box27686_3_gram576_checked

def box27686_3_gram562 : Tree 12 := .split 7 0x9230a94195419143a47143717031 1 10 (133535555458154) box27686_3_gram563 box27686_3_gram568
theorem box27686_3_gram562_checked : box27686_3_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram561_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram562_run box27686_3_gram562_left_eq box27686_3_gram562_right_eq box27686_3_gram563_checked box27686_3_gram568_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
