module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram1071_run : box27686_26_gram1070_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1070_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1070_left

private def box27686_26_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1070_left 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram1071_left : Option (Grid 12) := box27686_26_gram1071_leftRows.map Grid.ofRows
private theorem box27686_26_gram1071_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1070_left 0 0 1 10 (95592158019744) false = box27686_26_gram1071_left := by decide +kernel

private def box27686_26_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1070_left 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram1071_right : Option (Grid 12) := box27686_26_gram1071_rightRows.map Grid.ofRows
private theorem box27686_26_gram1071_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1070_left 0 0 1 10 (95592158019744) true = box27686_26_gram1071_right := by decide +kernel

private theorem box27686_26_gram1072_run : box27686_26_gram1071_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1071_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1071_left

private def box27686_26_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1071_left 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram1072_left : Option (Grid 12) := box27686_26_gram1072_leftRows.map Grid.ofRows
private theorem box27686_26_gram1072_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1071_left 0 0 1 7 (-95266550921493) false = box27686_26_gram1072_left := by decide +kernel

private def box27686_26_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1071_left 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram1072_right : Option (Grid 12) := box27686_26_gram1072_rightRows.map Grid.ofRows
private theorem box27686_26_gram1072_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1071_left 0 0 1 7 (-95266550921493) true = box27686_26_gram1072_right := by decide +kernel

private def box27686_26_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1072_left.bind (run row27686Orientation.signs 19 0x9810809491748493978384a18471984084a7807387a187a3a34184934371435154a1a4717031))).map Grid.toRows)
private def box27686_26_gram1073_run0 : Option (Grid 12) := box27686_26_gram1073_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1073_run0_eq : (box27686_26_gram1072_left.bind (run row27686Orientation.signs 19 0x9810809491748493978384a18471984084a7807387a187a3a34184934371435154a1a4717031)) = box27686_26_gram1073_run0 := by decide +kernel

private theorem box27686_26_gram1073_run : box27686_26_gram1072_left.bind (run row27686Orientation.signs 19 0x9810809491748493978384a18471984084a7807387a187a3a34184934371435154a1a4717031) = box27686_26_gram1073_run0 :=
  box27686_26_gram1073_run0_eq

def box27686_26_gram1073 : Tree 12 := .close 19 0x9810809491748493978384a18471984084a7807387a187a3a34184934371435154a1a4717031
private theorem box27686_26_gram1073_checked : box27686_26_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1072_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1073_run (by decide +kernel)

private def box27686_26_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1072_right.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
private def box27686_26_gram1074_run0 : Option (Grid 12) := box27686_26_gram1074_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1074_run0_eq : (box27686_26_gram1072_right.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_26_gram1074_run0 := by decide +kernel

private theorem box27686_26_gram1074_run : box27686_26_gram1072_right.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_26_gram1074_run0 :=
  box27686_26_gram1074_run0_eq

private def box27686_26_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1074_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
private def box27686_26_gram1074_left : Option (Grid 12) := box27686_26_gram1074_leftRows.map Grid.ofRows
private theorem box27686_26_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1074_run0 0 0 3 7 (31898843939491) false = box27686_26_gram1074_left := by decide +kernel

private def box27686_26_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1074_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
private def box27686_26_gram1074_right : Option (Grid 12) := box27686_26_gram1074_rightRows.map Grid.ofRows
private theorem box27686_26_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1074_run0 0 0 3 7 (31898843939491) true = box27686_26_gram1074_right := by decide +kernel

private def box27686_26_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1074_left.bind (run row27686Orientation.signs 28 0xa981a97197318190918098107194917497839173807387a18091981091749783817387a1981081738073914387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_26_gram1075_run0 : Option (Grid 12) := box27686_26_gram1075_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1075_run0_eq : (box27686_26_gram1074_left.bind (run row27686Orientation.signs 28 0xa981a97197318190918098107194917497839173807387a18091981091749783817387a1981081738073914387a14371437587a3a3717031)) = box27686_26_gram1075_run0 := by decide +kernel

private theorem box27686_26_gram1075_run : box27686_26_gram1074_left.bind (run row27686Orientation.signs 28 0xa981a97197318190918098107194917497839173807387a18091981091749783817387a1981081738073914387a14371437587a3a3717031) = box27686_26_gram1075_run0 :=
  box27686_26_gram1075_run0_eq

def box27686_26_gram1075 : Tree 12 := .close 28 0xa981a97197318190918098107194917497839173807387a18091981091749783817387a1981081738073914387a14371437587a3a3717031
private theorem box27686_26_gram1075_checked : box27686_26_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1074_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1075_run (by decide +kernel)

private def box27686_26_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1074_right.bind (run row27686Orientation.signs 19 0x981091749783807387a1819098109174978398408473807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_26_gram1076_run0 : Option (Grid 12) := box27686_26_gram1076_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1076_run0_eq : (box27686_26_gram1074_right.bind (run row27686Orientation.signs 19 0x981091749783807387a1819098109174978398408473807387a1403187a38493a37143717031)) = box27686_26_gram1076_run0 := by decide +kernel

private theorem box27686_26_gram1076_run : box27686_26_gram1074_right.bind (run row27686Orientation.signs 19 0x981091749783807387a1819098109174978398408473807387a1403187a38493a37143717031) = box27686_26_gram1076_run0 :=
  box27686_26_gram1076_run0_eq

def box27686_26_gram1076 : Tree 12 := .close 19 0x981091749783807387a1819098109174978398408473807387a1403187a38493a37143717031
private theorem box27686_26_gram1076_checked : box27686_26_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1074_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1076_run (by decide +kernel)

def box27686_26_gram1074 : Tree 12 := .split 3 0x4375547175a1 3 7 (31898843939491) box27686_26_gram1075 box27686_26_gram1076
private theorem box27686_26_gram1074_checked : box27686_26_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1072_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1074_run box27686_26_gram1074_left_eq box27686_26_gram1074_right_eq box27686_26_gram1075_checked box27686_26_gram1076_checked

def box27686_26_gram1072 : Tree 12 := .split 0 0x0 1 7 (-95266550921493) box27686_26_gram1073 box27686_26_gram1074
private theorem box27686_26_gram1072_checked : box27686_26_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1071_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1072_run box27686_26_gram1072_left_eq box27686_26_gram1072_right_eq box27686_26_gram1073_checked box27686_26_gram1074_checked

private def box27686_26_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1071_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_26_gram1077_run0 : Option (Grid 12) := box27686_26_gram1077_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1077_run0_eq : (box27686_26_gram1071_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_26_gram1077_run0 := by decide +kernel

private theorem box27686_26_gram1077_run : box27686_26_gram1071_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_26_gram1077_run0 :=
  box27686_26_gram1077_run0_eq

private def box27686_26_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1077_run0 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram1077_left : Option (Grid 12) := box27686_26_gram1077_leftRows.map Grid.ofRows
private theorem box27686_26_gram1077_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1077_run0 0 0 1 7 (-95266550921493) false = box27686_26_gram1077_left := by decide +kernel

private def box27686_26_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1077_run0 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram1077_right : Option (Grid 12) := box27686_26_gram1077_rightRows.map Grid.ofRows
private theorem box27686_26_gram1077_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1077_run0 0 0 1 7 (-95266550921493) true = box27686_26_gram1077_right := by decide +kernel

private def box27686_26_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1077_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
private def box27686_26_gram1078_run0 : Option (Grid 12) := box27686_26_gram1078_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1078_run0_eq : (box27686_26_gram1077_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_26_gram1078_run0 := by decide +kernel

private theorem box27686_26_gram1078_run : box27686_26_gram1077_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_26_gram1078_run0 :=
  box27686_26_gram1078_run0_eq

private def box27686_26_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1078_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
private def box27686_26_gram1078_left : Option (Grid 12) := box27686_26_gram1078_leftRows.map Grid.ofRows
private theorem box27686_26_gram1078_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1078_run0 0 0 3 7 (31898843939491) false = box27686_26_gram1078_left := by decide +kernel

private def box27686_26_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1078_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
private def box27686_26_gram1078_right : Option (Grid 12) := box27686_26_gram1078_rightRows.map Grid.ofRows
private theorem box27686_26_gram1078_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1078_run0 0 0 3 7 (31898843939491) true = box27686_26_gram1078_right := by decide +kernel

private def box27686_26_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1078_left.bind (run row27686Orientation.signs 16 0x849398408430849380739871974087a39741a341403191735073914343717031))).map Grid.toRows)
private def box27686_26_gram1079_run0 : Option (Grid 12) := box27686_26_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1079_run0_eq : (box27686_26_gram1078_left.bind (run row27686Orientation.signs 16 0x849398408430849380739871974087a39741a341403191735073914343717031)) = box27686_26_gram1079_run0 := by decide +kernel

private theorem box27686_26_gram1079_run : box27686_26_gram1078_left.bind (run row27686Orientation.signs 16 0x849398408430849380739871974087a39741a341403191735073914343717031) = box27686_26_gram1079_run0 :=
  box27686_26_gram1079_run0_eq

private def box27686_26_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1079_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram1079_left : Option (Grid 12) := box27686_26_gram1079_leftRows.map Grid.ofRows
private theorem box27686_26_gram1079_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1079_run0 0 0 1 10 (106910469005980) false = box27686_26_gram1079_left := by decide +kernel

private def box27686_26_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1079_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram1079_right : Option (Grid 12) := box27686_26_gram1079_rightRows.map Grid.ofRows
private theorem box27686_26_gram1079_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1079_run0 0 0 1 10 (106910469005980) true = box27686_26_gram1079_right := by decide +kernel

private def box27686_26_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1079_left.bind (run row27686Orientation.signs 11 0xa094a983a073a34198a0a940a983807387a1a471a051))).map Grid.toRows)
private def box27686_26_gram1080_run0 : Option (Grid 12) := box27686_26_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1080_run0_eq : (box27686_26_gram1079_left.bind (run row27686Orientation.signs 11 0xa094a983a073a34198a0a940a983807387a1a471a051)) = box27686_26_gram1080_run0 := by decide +kernel

private theorem box27686_26_gram1080_run : box27686_26_gram1079_left.bind (run row27686Orientation.signs 11 0xa094a983a073a34198a0a940a983807387a1a471a051) = box27686_26_gram1080_run0 :=
  box27686_26_gram1080_run0_eq

def box27686_26_gram1080 : Tree 12 := .close 11 0xa094a983a073a34198a0a940a983807387a1a471a051
private theorem box27686_26_gram1080_checked : box27686_26_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1079_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1080_run (by decide +kernel)

private def box27686_26_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1079_right.bind (run row27686Orientation.signs 28 0xa980a94080a990a4a094a9839873a0738073a091a341a490917497a387a38793a983a34198a0a940984084a787a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_26_gram1081_run0 : Option (Grid 12) := box27686_26_gram1081_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1081_run0_eq : (box27686_26_gram1079_right.bind (run row27686Orientation.signs 28 0xa980a94080a990a4a094a9839873a0738073a091a341a490917497a387a38793a983a34198a0a940984084a787a3a983a073a471a051a341)) = box27686_26_gram1081_run0 := by decide +kernel

private theorem box27686_26_gram1081_run : box27686_26_gram1079_right.bind (run row27686Orientation.signs 28 0xa980a94080a990a4a094a9839873a0738073a091a341a490917497a387a38793a983a34198a0a940984084a787a3a983a073a471a051a341) = box27686_26_gram1081_run0 :=
  box27686_26_gram1081_run0_eq

def box27686_26_gram1081 : Tree 12 := .close 28 0xa980a94080a990a4a094a9839873a0738073a091a341a490917497a387a38793a983a34198a0a940984084a787a3a983a073a471a051a341
private theorem box27686_26_gram1081_checked : box27686_26_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1079_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1081_run (by decide +kernel)

def box27686_26_gram1079 : Tree 12 := .split 16 0x849398408430849380739871974087a39741a341403191735073914343717031 1 10 (106910469005980) box27686_26_gram1080 box27686_26_gram1081
private theorem box27686_26_gram1079_checked : box27686_26_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1078_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1079_run box27686_26_gram1079_left_eq box27686_26_gram1079_right_eq box27686_26_gram1080_checked box27686_26_gram1081_checked

private def box27686_26_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1078_right.bind (run row27686Orientation.signs 21 0x71a8879381939873917397319174978398a09830807387a1a94087a3a983a073a051a341507343717031))).map Grid.toRows)
private def box27686_26_gram1082_run0 : Option (Grid 12) := box27686_26_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1082_run0_eq : (box27686_26_gram1078_right.bind (run row27686Orientation.signs 21 0x71a8879381939873917397319174978398a09830807387a1a94087a3a983a073a051a341507343717031)) = box27686_26_gram1082_run0 := by decide +kernel

private theorem box27686_26_gram1082_run : box27686_26_gram1078_right.bind (run row27686Orientation.signs 21 0x71a8879381939873917397319174978398a09830807387a1a94087a3a983a073a051a341507343717031) = box27686_26_gram1082_run0 :=
  box27686_26_gram1082_run0_eq

def box27686_26_gram1082 : Tree 12 := .close 21 0x71a8879381939873917397319174978398a09830807387a1a94087a3a983a073a051a341507343717031
private theorem box27686_26_gram1082_checked : box27686_26_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1078_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1082_run (by decide +kernel)

def box27686_26_gram1078 : Tree 12 := .split 4 0x435175a154a1a471 3 7 (31898843939491) box27686_26_gram1079 box27686_26_gram1082
private theorem box27686_26_gram1078_checked : box27686_26_gram1078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1077_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1078_run box27686_26_gram1078_left_eq box27686_26_gram1078_right_eq box27686_26_gram1079_checked box27686_26_gram1082_checked

private def box27686_26_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1077_right.bind (run row27686Orientation.signs 8 0x9541a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_26_gram1083_run0 : Option (Grid 12) := box27686_26_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1083_run0_eq : (box27686_26_gram1077_right.bind (run row27686Orientation.signs 8 0x9541a34191434371437575a154a1a471)) = box27686_26_gram1083_run0 := by decide +kernel

private theorem box27686_26_gram1083_run : box27686_26_gram1077_right.bind (run row27686Orientation.signs 8 0x9541a34191434371437575a154a1a471) = box27686_26_gram1083_run0 :=
  box27686_26_gram1083_run0_eq

private def box27686_26_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1083_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
private def box27686_26_gram1083_left : Option (Grid 12) := box27686_26_gram1083_leftRows.map Grid.ofRows
private theorem box27686_26_gram1083_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1083_run0 0 0 3 7 (31898843939491) false = box27686_26_gram1083_left := by decide +kernel

private def box27686_26_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1083_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
private def box27686_26_gram1083_right : Option (Grid 12) := box27686_26_gram1083_rightRows.map Grid.ofRows
private theorem box27686_26_gram1083_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1083_run0 0 0 3 7 (31898843939491) true = box27686_26_gram1083_right := by decide +kernel

private def box27686_26_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1083_left.bind (run row27686Orientation.signs 7 0x87a3a34140319143a37143717031))).map Grid.toRows)
private def box27686_26_gram1084_run0 : Option (Grid 12) := box27686_26_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1084_run0_eq : (box27686_26_gram1083_left.bind (run row27686Orientation.signs 7 0x87a3a34140319143a37143717031)) = box27686_26_gram1084_run0 := by decide +kernel

private theorem box27686_26_gram1084_run : box27686_26_gram1083_left.bind (run row27686Orientation.signs 7 0x87a3a34140319143a37143717031) = box27686_26_gram1084_run0 :=
  box27686_26_gram1084_run0_eq

private def box27686_26_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1084_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram1084_left : Option (Grid 12) := box27686_26_gram1084_leftRows.map Grid.ofRows
private theorem box27686_26_gram1084_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1084_run0 0 0 1 10 (106910469005980) false = box27686_26_gram1084_left := by decide +kernel

private def box27686_26_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1084_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram1084_right : Option (Grid 12) := box27686_26_gram1084_rightRows.map Grid.ofRows
private theorem box27686_26_gram1084_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1084_run0 0 0 1 10 (106910469005980) true = box27686_26_gram1084_right := by decide +kernel

private def box27686_26_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1084_left.bind (run row27686Orientation.signs 32 0x97819731819091809810719491749783807387a181939873917380919731903191749783917387a1981091749783817387a198a0a9409810a9838173a073807387a1a471a371))).map Grid.toRows)
private def box27686_26_gram1085_run0 : Option (Grid 12) := box27686_26_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1085_run0_eq : (box27686_26_gram1084_left.bind (run row27686Orientation.signs 32 0x97819731819091809810719491749783807387a181939873917380919731903191749783917387a1981091749783817387a198a0a9409810a9838173a073807387a1a471a371)) = box27686_26_gram1085_run0 := by decide +kernel

private def box27686_26_gram1085_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1085_run0.bind (run row27686Orientation.signs 3 0x978197318190))).map Grid.toRows)
private def box27686_26_gram1085_run32 : Option (Grid 12) := box27686_26_gram1085_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1085_run32_eq : (box27686_26_gram1085_run0.bind (run row27686Orientation.signs 3 0x978197318190)) = box27686_26_gram1085_run32 := by decide +kernel

private theorem box27686_26_gram1085_run : box27686_26_gram1084_left.bind (run row27686Orientation.signs 35 0x97819731819091809810719491749783807387a181939873917380919731903191749783917387a1981091749783817387a198a0a9409810a9838173a073807387a1a471a371) = box27686_26_gram1085_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x97819731819091809810719491749783807387a181939873917380919731903191749783917387a1981091749783817387a198a0a9409810a9838173a073807387a1a471a371 box27686_26_gram1085_run0_eq (box27686_26_gram1085_run32_eq)

def box27686_26_gram1085 : Tree 12 := .close 35 0x97819731819091809810719491749783807387a181939873917380919731903191749783917387a1981091749783817387a198a0a9409810a9838173a073807387a1a471a371
private theorem box27686_26_gram1085_checked : box27686_26_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1084_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1085_run (by decide +kernel)

private def box27686_26_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1084_right.bind (run row27686Orientation.signs 11 0x9840849398539543537185738473807387a175a154a1))).map Grid.toRows)
private def box27686_26_gram1086_run0 : Option (Grid 12) := box27686_26_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1086_run0_eq : (box27686_26_gram1084_right.bind (run row27686Orientation.signs 11 0x9840849398539543537185738473807387a175a154a1)) = box27686_26_gram1086_run0 := by decide +kernel

private theorem box27686_26_gram1086_run : box27686_26_gram1084_right.bind (run row27686Orientation.signs 11 0x9840849398539543537185738473807387a175a154a1) = box27686_26_gram1086_run0 :=
  box27686_26_gram1086_run0_eq

private def box27686_26_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1086_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1086_left : Option (Grid 12) := box27686_26_gram1086_leftRows.map Grid.ofRows
private theorem box27686_26_gram1086_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1086_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1086_left := by decide +kernel

private def box27686_26_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1086_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1086_right : Option (Grid 12) := box27686_26_gram1086_rightRows.map Grid.ofRows
private theorem box27686_26_gram1086_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1086_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1086_right := by decide +kernel

private def box27686_26_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1086_left.bind (run row27686Orientation.signs 26 0xa09890a480a4a09498a38493a983a073807398438471a3414031a940981087a384938473a0738073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1087_run0 : Option (Grid 12) := box27686_26_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1087_run0_eq : (box27686_26_gram1086_left.bind (run row27686Orientation.signs 26 0xa09890a480a4a09498a38493a983a073807398438471a3414031a940981087a384938473a0738073914387a1a471a37143717031)) = box27686_26_gram1087_run0 := by decide +kernel

private theorem box27686_26_gram1087_run : box27686_26_gram1086_left.bind (run row27686Orientation.signs 26 0xa09890a480a4a09498a38493a983a073807398438471a3414031a940981087a384938473a0738073914387a1a471a37143717031) = box27686_26_gram1087_run0 :=
  box27686_26_gram1087_run0_eq

def box27686_26_gram1087 : Tree 12 := .close 26 0xa09890a480a4a09498a38493a983a073807398438471a3414031a940981087a384938473a0738073914387a1a471a37143717031
private theorem box27686_26_gram1087_checked : box27686_26_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1086_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1087_run (by decide +kernel)

private def box27686_26_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1086_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b7813270b2a8b398b19852b6b2657094917497839873b573b273827387a1ba81b781874197319031b398b198b794b184917498a3b193978352739173817387a184a187413270a940b39898a390a38493a9839783a2738173a073a05170518741504150313270a940984087a384938173a073847154715371a3414031981084a587a385738073914387a175a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram1088_run0 : Option (Grid 12) := box27686_26_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1088_run0_eq : (box27686_26_gram1086_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b7813270b2a8b398b19852b6b2657094917497839873b573b273827387a1ba81b781874197319031b398b198b794b184917498a3b193978352739173817387a184a187413270a940b39898a390a38493a9839783a2738173a073a05170518741504150313270a940984087a384938173a073847154715371a3414031981084a587a385738073914387a175a154a1a471a371537143717031)) = box27686_26_gram1088_run0 := by decide +kernel

private def box27686_26_gram1088_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1088_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b7813270b2a8b398b19852b6b2657094917497839873b573b273827387a1ba81b781874197319031b398b198b794b184917498a3b193978352739173817387a184a187413270a940b39898a390a38493a9839783a2738173))).map Grid.toRows)
private def box27686_26_gram1088_run32 : Option (Grid 12) := box27686_26_gram1088_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1088_run32_eq : (box27686_26_gram1088_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b7813270b2a8b398b19852b6b2657094917497839873b573b273827387a1ba81b781874197319031b398b198b794b184917498a3b193978352739173817387a184a187413270a940b39898a390a38493a9839783a2738173)) = box27686_26_gram1088_run32 := by decide +kernel

private def box27686_26_gram1088_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1088_run32.bind (run row27686Orientation.signs 17 0xb265b573b273b753b732b7813270b2a8b398b19852b6b2657094917497839873b573))).map Grid.toRows)
private def box27686_26_gram1088_run64 : Option (Grid 12) := box27686_26_gram1088_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1088_run64_eq : (box27686_26_gram1088_run32.bind (run row27686Orientation.signs 17 0xb265b573b273b753b732b7813270b2a8b398b19852b6b2657094917497839873b573)) = box27686_26_gram1088_run64 := by decide +kernel

private theorem box27686_26_gram1088_run : box27686_26_gram1086_right.bind (run row27686Orientation.signs 81 0xb265b573b273b753b732b7813270b2a8b398b19852b6b2657094917497839873b573b273827387a1ba81b781874197319031b398b198b794b184917498a3b193978352739173817387a184a187413270a940b39898a390a38493a9839783a2738173a073a05170518741504150313270a940984087a384938173a073847154715371a3414031981084a587a385738073914387a175a154a1a471a371537143717031) = box27686_26_gram1088_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xb265b573b273b753b732b7813270b2a8b398b19852b6b2657094917497839873b573b273827387a1ba81b781874197319031b398b198b794b184917498a3b193978352739173817387a184a187413270a940b39898a390a38493a9839783a2738173a073a05170518741504150313270a940984087a384938173a073847154715371a3414031981084a587a385738073914387a175a154a1a471a371537143717031 box27686_26_gram1088_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xb265b573b273b753b732b7813270b2a8b398b19852b6b2657094917497839873b573b273827387a1ba81b781874197319031b398b198b794b184917498a3b193978352739173817387a184a187413270a940b39898a390a38493a9839783a2738173 box27686_26_gram1088_run32_eq (box27686_26_gram1088_run64_eq))

def box27686_26_gram1088 : Tree 12 := .close 81 0xb265b573b273b753b732b7813270b2a8b398b19852b6b2657094917497839873b573b273827387a1ba81b781874197319031b398b198b794b184917498a3b193978352739173817387a184a187413270a940b39898a390a38493a9839783a2738173a073a05170518741504150313270a940984087a384938173a073847154715371a3414031981084a587a385738073914387a175a154a1a471a371537143717031
private theorem box27686_26_gram1088_checked : box27686_26_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1086_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1088_run (by decide +kernel)

def box27686_26_gram1086 : Tree 12 := .split 11 0x9840849398539543537185738473807387a175a154a1 1 7 (-84002507784966) box27686_26_gram1087 box27686_26_gram1088
private theorem box27686_26_gram1086_checked : box27686_26_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1084_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1086_run box27686_26_gram1086_left_eq box27686_26_gram1086_right_eq box27686_26_gram1087_checked box27686_26_gram1088_checked

def box27686_26_gram1084 : Tree 12 := .split 7 0x87a3a34140319143a37143717031 1 10 (106910469005980) box27686_26_gram1085 box27686_26_gram1086
private theorem box27686_26_gram1084_checked : box27686_26_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1083_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1084_run box27686_26_gram1084_left_eq box27686_26_gram1084_right_eq box27686_26_gram1085_checked box27686_26_gram1086_checked

private def box27686_26_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1083_right.bind (run row27686Orientation.signs 5 0x403187a3a37143717031))).map Grid.toRows)
private def box27686_26_gram1089_run0 : Option (Grid 12) := box27686_26_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1089_run0_eq : (box27686_26_gram1083_right.bind (run row27686Orientation.signs 5 0x403187a3a37143717031)) = box27686_26_gram1089_run0 := by decide +kernel

private theorem box27686_26_gram1089_run : box27686_26_gram1083_right.bind (run row27686Orientation.signs 5 0x403187a3a37143717031) = box27686_26_gram1089_run0 :=
  box27686_26_gram1089_run0_eq

private def box27686_26_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1089_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram1089_left : Option (Grid 12) := box27686_26_gram1089_leftRows.map Grid.ofRows
private theorem box27686_26_gram1089_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1089_run0 0 0 1 10 (106910469005980) false = box27686_26_gram1089_left := by decide +kernel

private def box27686_26_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1089_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram1089_right : Option (Grid 12) := box27686_26_gram1089_rightRows.map Grid.ofRows
private theorem box27686_26_gram1089_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1089_run0 0 0 1 10 (106910469005980) true = box27686_26_gram1089_right := by decide +kernel

private def box27686_26_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1089_left.bind (run row27686Orientation.signs 30 0xa981a971973181907194917497839173807387a1819397839173984091748493978384a1847198a084a0a9409830a9838473a073807387a1a471a371))).map Grid.toRows)
private def box27686_26_gram1090_run0 : Option (Grid 12) := box27686_26_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1090_run0_eq : (box27686_26_gram1089_left.bind (run row27686Orientation.signs 30 0xa981a971973181907194917497839173807387a1819397839173984091748493978384a1847198a084a0a9409830a9838473a073807387a1a471a371)) = box27686_26_gram1090_run0 := by decide +kernel

private theorem box27686_26_gram1090_run : box27686_26_gram1089_left.bind (run row27686Orientation.signs 30 0xa981a971973181907194917497839173807387a1819397839173984091748493978384a1847198a084a0a9409830a9838473a073807387a1a471a371) = box27686_26_gram1090_run0 :=
  box27686_26_gram1090_run0_eq

def box27686_26_gram1090 : Tree 12 := .close 30 0xa981a971973181907194917497839173807387a1819397839173984091748493978384a1847198a084a0a9409830a9838473a073807387a1a471a371
private theorem box27686_26_gram1090_checked : box27686_26_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1089_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1090_run (by decide +kernel)

private def box27686_26_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1089_right.bind (run row27686Orientation.signs 8 0x9840849398308473807387a187a3a341))).map Grid.toRows)
private def box27686_26_gram1091_run0 : Option (Grid 12) := box27686_26_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1091_run0_eq : (box27686_26_gram1089_right.bind (run row27686Orientation.signs 8 0x9840849398308473807387a187a3a341)) = box27686_26_gram1091_run0 := by decide +kernel

private theorem box27686_26_gram1091_run : box27686_26_gram1089_right.bind (run row27686Orientation.signs 8 0x9840849398308473807387a187a3a341) = box27686_26_gram1091_run0 :=
  box27686_26_gram1091_run0_eq

private def box27686_26_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1091_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1091_left : Option (Grid 12) := box27686_26_gram1091_leftRows.map Grid.ofRows
private theorem box27686_26_gram1091_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1091_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1091_left := by decide +kernel

private def box27686_26_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1091_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1091_right : Option (Grid 12) := box27686_26_gram1091_rightRows.map Grid.ofRows
private theorem box27686_26_gram1091_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1091_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1091_right := by decide +kernel

private def box27686_26_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1091_left.bind (run row27686Orientation.signs 12 0xa094a983a0737051a34150419810914375a154a1a4714371))).map Grid.toRows)
private def box27686_26_gram1092_run0 : Option (Grid 12) := box27686_26_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1092_run0_eq : (box27686_26_gram1091_left.bind (run row27686Orientation.signs 12 0xa094a983a0737051a34150419810914375a154a1a4714371)) = box27686_26_gram1092_run0 := by decide +kernel

private theorem box27686_26_gram1092_run : box27686_26_gram1091_left.bind (run row27686Orientation.signs 12 0xa094a983a0737051a34150419810914375a154a1a4714371) = box27686_26_gram1092_run0 :=
  box27686_26_gram1092_run0_eq

def box27686_26_gram1092 : Tree 12 := .close 12 0xa094a983a0737051a34150419810914375a154a1a4714371
private theorem box27686_26_gram1092_checked : box27686_26_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1091_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1092_run (by decide +kernel)

private def box27686_26_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1091_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273527384a1b781b481874142313270b398b19884a7b785b7947094b1849174819397839873b57385739173217387a1b78185718741903132709740b1989174b793b193819397839173705187415041b398917498a387a38493a98397839843847154715371a341403184a0a940981087a38493a0738073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1093_run0 : Option (Grid 12) := box27686_26_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1093_run0_eq : (box27686_26_gram1091_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273527384a1b781b481874142313270b398b19884a7b785b7947094b1849174819397839873b57385739173217387a1b78185718741903132709740b1989174b793b193819397839173705187415041b398917498a387a38493a98397839843847154715371a341403184a0a940981087a38493a0738073914375a1a471a37143717031)) = box27686_26_gram1093_run0 := by decide +kernel

private def box27686_26_gram1093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1093_run0.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273527384a1b781b481874142313270b398b19884a7b785b7947094b1849174819397839873b57385739173217387a1b78185718741903132709740b1989174b793b193))).map Grid.toRows)
private def box27686_26_gram1093_run32 : Option (Grid 12) := box27686_26_gram1093_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1093_run32_eq : (box27686_26_gram1093_run0.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273527384a1b781b481874142313270b398b19884a7b785b7947094b1849174819397839873b57385739173217387a1b78185718741903132709740b1989174b793b193)) = box27686_26_gram1093_run32 := by decide +kernel

private def box27686_26_gram1093_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1093_run32.bind (run row27686Orientation.signs 6 0x52b6b284b573b27382735273))).map Grid.toRows)
private def box27686_26_gram1093_run64 : Option (Grid 12) := box27686_26_gram1093_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1093_run64_eq : (box27686_26_gram1093_run32.bind (run row27686Orientation.signs 6 0x52b6b284b573b27382735273)) = box27686_26_gram1093_run64 := by decide +kernel

private theorem box27686_26_gram1093_run : box27686_26_gram1091_right.bind (run row27686Orientation.signs 70 0x52b6b284b573b2738273527384a1b781b481874142313270b398b19884a7b785b7947094b1849174819397839873b57385739173217387a1b78185718741903132709740b1989174b793b193819397839173705187415041b398917498a387a38493a98397839843847154715371a341403184a0a940981087a38493a0738073914375a1a471a37143717031) = box27686_26_gram1093_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x52b6b284b573b2738273527384a1b781b481874142313270b398b19884a7b785b7947094b1849174819397839873b57385739173217387a1b78185718741903132709740b1989174b793b193819397839173705187415041b398917498a387a38493a98397839843847154715371a341403184a0a940981087a38493a0738073914375a1a471a37143717031 box27686_26_gram1093_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x52b6b284b573b2738273527384a1b781b481874142313270b398b19884a7b785b7947094b1849174819397839873b57385739173217387a1b78185718741903132709740b1989174b793b193 box27686_26_gram1093_run32_eq (box27686_26_gram1093_run64_eq))

def box27686_26_gram1093 : Tree 12 := .close 70 0x52b6b284b573b2738273527384a1b781b481874142313270b398b19884a7b785b7947094b1849174819397839873b57385739173217387a1b78185718741903132709740b1989174b793b193819397839173705187415041b398917498a387a38493a98397839843847154715371a341403184a0a940981087a38493a0738073914375a1a471a37143717031
private theorem box27686_26_gram1093_checked : box27686_26_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1091_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1093_run (by decide +kernel)

def box27686_26_gram1091 : Tree 12 := .split 8 0x9840849398308473807387a187a3a341 1 7 (-84002507784966) box27686_26_gram1092 box27686_26_gram1093
private theorem box27686_26_gram1091_checked : box27686_26_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1089_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1091_run box27686_26_gram1091_left_eq box27686_26_gram1091_right_eq box27686_26_gram1092_checked box27686_26_gram1093_checked

def box27686_26_gram1089 : Tree 12 := .split 5 0x403187a3a37143717031 1 10 (106910469005980) box27686_26_gram1090 box27686_26_gram1091
private theorem box27686_26_gram1089_checked : box27686_26_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1083_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1089_run box27686_26_gram1089_left_eq box27686_26_gram1089_right_eq box27686_26_gram1090_checked box27686_26_gram1091_checked

def box27686_26_gram1083 : Tree 12 := .split 8 0x9541a34191434371437575a154a1a471 3 7 (31898843939491) box27686_26_gram1084 box27686_26_gram1089
private theorem box27686_26_gram1083_checked : box27686_26_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1077_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1083_run box27686_26_gram1083_left_eq box27686_26_gram1083_right_eq box27686_26_gram1084_checked box27686_26_gram1089_checked

def box27686_26_gram1077 : Tree 12 := .split 2 0xa941a471 1 7 (-95266550921493) box27686_26_gram1078 box27686_26_gram1083
private theorem box27686_26_gram1077_checked : box27686_26_gram1077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1071_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1077_run box27686_26_gram1077_left_eq box27686_26_gram1077_right_eq box27686_26_gram1078_checked box27686_26_gram1083_checked

def box27686_26_gram1071 : Tree 12 := .split 0 0x0 1 10 (95592158019744) box27686_26_gram1072 box27686_26_gram1077
theorem box27686_26_gram1071_checked : box27686_26_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1070_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1071_run box27686_26_gram1071_left_eq box27686_26_gram1071_right_eq box27686_26_gram1072_checked box27686_26_gram1077_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
