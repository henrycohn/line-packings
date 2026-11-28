module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1031_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031))).map Grid.toRows)
private def box27686_18_gram1032_run0 : Option (Grid 12) := box27686_18_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1032_run0_eq : (box27686_18_gram1031_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031)) = box27686_18_gram1032_run0 := by decide +kernel

private theorem box27686_18_gram1032_run : box27686_18_gram1031_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031) = box27686_18_gram1032_run0 :=
  box27686_18_gram1032_run0_eq

private def box27686_18_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1032_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram1032_left : Option (Grid 12) := box27686_18_gram1032_leftRows.map Grid.ofRows
private theorem box27686_18_gram1032_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1032_run0 0 0 1 10 (138304980232201) false = box27686_18_gram1032_left := by decide +kernel

private def box27686_18_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1032_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram1032_right : Option (Grid 12) := box27686_18_gram1032_rightRows.map Grid.ofRows
private theorem box27686_18_gram1032_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1032_run0 0 0 1 10 (138304980232201) true = box27686_18_gram1032_right := by decide +kernel

private def box27686_18_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1032_left.bind (run row27686Orientation.signs 4 0xa051a341507375a1))).map Grid.toRows)
private def box27686_18_gram1033_run0 : Option (Grid 12) := box27686_18_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1033_run0_eq : (box27686_18_gram1032_left.bind (run row27686Orientation.signs 4 0xa051a341507375a1)) = box27686_18_gram1033_run0 := by decide +kernel

private theorem box27686_18_gram1033_run : box27686_18_gram1032_left.bind (run row27686Orientation.signs 4 0xa051a341507375a1) = box27686_18_gram1033_run0 :=
  box27686_18_gram1033_run0_eq

private def box27686_18_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1033_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram1033_left : Option (Grid 12) := box27686_18_gram1033_leftRows.map Grid.ofRows
private theorem box27686_18_gram1033_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1033_run0 0 0 3 7 (28664644672305) false = box27686_18_gram1033_left := by decide +kernel

private def box27686_18_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1033_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram1033_right : Option (Grid 12) := box27686_18_gram1033_rightRows.map Grid.ofRows
private theorem box27686_18_gram1033_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1033_run0 0 0 3 7 (28664644672305) true = box27686_18_gram1033_right := by decide +kernel

private def box27686_18_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1033_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_18_gram1034_run0 : Option (Grid 12) := box27686_18_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1034_run0_eq : (box27686_18_gram1033_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_18_gram1034_run0 := by decide +kernel

private theorem box27686_18_gram1034_run : box27686_18_gram1033_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_18_gram1034_run0 :=
  box27686_18_gram1034_run0_eq

private def box27686_18_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1034_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram1034_left : Option (Grid 12) := box27686_18_gram1034_leftRows.map Grid.ofRows
private theorem box27686_18_gram1034_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1034_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram1034_left := by decide +kernel

private def box27686_18_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1034_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram1034_right : Option (Grid 12) := box27686_18_gram1034_rightRows.map Grid.ofRows
private theorem box27686_18_gram1034_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1034_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram1034_right := by decide +kernel

private def box27686_18_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1034_left.bind (run row27686Orientation.signs 22 0x40a990a4a0848493a9839873a073907380739871a3414031a940974087a391739143a471a371437197417031))).map Grid.toRows)
private def box27686_18_gram1035_run0 : Option (Grid 12) := box27686_18_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1035_run0_eq : (box27686_18_gram1034_left.bind (run row27686Orientation.signs 22 0x40a990a4a0848493a9839873a073907380739871a3414031a940974087a391739143a471a371437197417031)) = box27686_18_gram1035_run0 := by decide +kernel

private theorem box27686_18_gram1035_run : box27686_18_gram1034_left.bind (run row27686Orientation.signs 22 0x40a990a4a0848493a9839873a073907380739871a3414031a940974087a391739143a471a371437197417031) = box27686_18_gram1035_run0 :=
  box27686_18_gram1035_run0_eq

def box27686_18_gram1035 : Tree 12 := .close 22 0x40a990a4a0848493a9839873a073907380739871a3414031a940974087a391739143a471a371437197417031
private theorem box27686_18_gram1035_checked : box27686_18_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1034_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1035_run (by decide +kernel)

private def box27686_18_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1034_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b398b26552b69873b573b273b792ba8192a0a9409740b7a8b398b198b265a084917487a392a3a98397839873b573a27390738073ba81b7818471a341a4909740b7a8b398b198a084917487a38793a98397839873817390738073ba818471a341a4909740b198a08487a3b193a98391738173a073907380738471a341a490b39887938493a9839783987390739840974097a387a38493a983847392735273a073807398715371a34140313270a940974087a3914375a1a471a371437197317031))).map Grid.toRows)
private def box27686_18_gram1036_run0 : Option (Grid 12) := box27686_18_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1036_run0_eq : (box27686_18_gram1034_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b398b26552b69873b573b273b792ba8192a0a9409740b7a8b398b198b265a084917487a392a3a98397839873b573a27390738073ba81b7818471a341a4909740b7a8b398b198a084917487a38793a98397839873817390738073ba818471a341a4909740b198a08487a3b193a98391738173a073907380738471a341a490b39887938493a9839783987390739840974097a387a38493a983847392735273a073807398715371a34140313270a940974087a3914375a1a471a371437197317031)) = box27686_18_gram1036_run0 := by decide +kernel

private def box27686_18_gram1036_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1036_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b398b26552b69873b573b273b792ba8192a0a9409740b7a8b398b198b265a084917487a392a3a98397839873b573a27390738073ba81b7818471a341a4909740b7a8b398b198a084917487a38793a98397839873817390738073ba818471a341a4909740b198a08487a3b193a98391738173a073907380738471a341a490b398))).map Grid.toRows)
private def box27686_18_gram1036_run32 : Option (Grid 12) := box27686_18_gram1036_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1036_run32_eq : (box27686_18_gram1036_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b398b26552b69873b573b273b792ba8192a0a9409740b7a8b398b198b265a084917487a392a3a98397839873b573a27390738073ba81b7818471a341a4909740b7a8b398b198a084917487a38793a98397839873817390738073ba818471a341a4909740b198a08487a3b193a98391738173a073907380738471a341a490b398)) = box27686_18_gram1036_run32 := by decide +kernel

private def box27686_18_gram1036_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1036_run32.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b398b26552b69873b573b273b792ba8192a0a9409740b7a8b398b198b265a084917487a392a3a98397839873b573a27390738073ba81b7818471a341a4909740))).map Grid.toRows)
private def box27686_18_gram1036_run64 : Option (Grid 12) := box27686_18_gram1036_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1036_run64_eq : (box27686_18_gram1036_run32.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b398b26552b69873b573b273b792ba8192a0a9409740b7a8b398b198b265a084917487a392a3a98397839873b573a27390738073ba81b7818471a341a4909740)) = box27686_18_gram1036_run64 := by decide +kernel

private def box27686_18_gram1036_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1036_run64.bind (run row27686Orientation.signs 5 0x52b6b573b273b732b7a8))).map Grid.toRows)
private def box27686_18_gram1036_run96 : Option (Grid 12) := box27686_18_gram1036_run96Rows.map Grid.ofRows
private theorem box27686_18_gram1036_run96_eq : (box27686_18_gram1036_run64.bind (run row27686Orientation.signs 5 0x52b6b573b273b732b7a8)) = box27686_18_gram1036_run96 := by decide +kernel

private theorem box27686_18_gram1036_run : box27686_18_gram1034_right.bind (run row27686Orientation.signs 101 0x52b6b573b273b732b7a8b398b26552b69873b573b273b792ba8192a0a9409740b7a8b398b198b265a084917487a392a3a98397839873b573a27390738073ba81b7818471a341a4909740b7a8b398b198a084917487a38793a98397839873817390738073ba818471a341a4909740b198a08487a3b193a98391738173a073907380738471a341a490b39887938493a9839783987390739840974097a387a38493a983847392735273a073807398715371a34140313270a940974087a3914375a1a471a371437197317031) = box27686_18_gram1036_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0x52b6b573b273b732b7a8b398b26552b69873b573b273b792ba8192a0a9409740b7a8b398b198b265a084917487a392a3a98397839873b573a27390738073ba81b7818471a341a4909740b7a8b398b198a084917487a38793a98397839873817390738073ba818471a341a4909740b198a08487a3b193a98391738173a073907380738471a341a490b39887938493a9839783987390739840974097a387a38493a983847392735273a073807398715371a34140313270a940974087a3914375a1a471a371437197317031 box27686_18_gram1036_run0_eq (run_from_eq row27686Orientation.signs 32 37 0x52b6b573b273b732b7a8b398b26552b69873b573b273b792ba8192a0a9409740b7a8b398b198b265a084917487a392a3a98397839873b573a27390738073ba81b7818471a341a4909740b7a8b398b198a084917487a38793a98397839873817390738073ba818471a341a4909740b198a08487a3b193a98391738173a073907380738471a341a490b398 box27686_18_gram1036_run32_eq (run_from_eq row27686Orientation.signs 32 5 0x52b6b573b273b732b7a8b398b26552b69873b573b273b792ba8192a0a9409740b7a8b398b198b265a084917487a392a3a98397839873b573a27390738073ba81b7818471a341a4909740 box27686_18_gram1036_run64_eq (box27686_18_gram1036_run96_eq)))

def box27686_18_gram1036 : Tree 12 := .close 101 0x52b6b573b273b732b7a8b398b26552b69873b573b273b792ba8192a0a9409740b7a8b398b198b265a084917487a392a3a98397839873b573a27390738073ba81b7818471a341a4909740b7a8b398b198a084917487a38793a98397839873817390738073ba818471a341a4909740b198a08487a3b193a98391738173a073907380738471a341a490b39887938493a9839783987390739840974097a387a38493a983847392735273a073807398715371a34140313270a940974087a3914375a1a471a371437197317031
private theorem box27686_18_gram1036_checked : box27686_18_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1034_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1036_run (by decide +kernel)

def box27686_18_gram1034 : Tree 12 := .split 3 0x403191434371 1 7 (-103808708221116) box27686_18_gram1035 box27686_18_gram1036
private theorem box27686_18_gram1034_checked : box27686_18_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1033_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1034_run box27686_18_gram1034_left_eq box27686_18_gram1034_right_eq box27686_18_gram1035_checked box27686_18_gram1036_checked

private def box27686_18_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1033_right.bind (run row27686Orientation.signs 5 0xa3419731403191434371))).map Grid.toRows)
private def box27686_18_gram1037_run0 : Option (Grid 12) := box27686_18_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1037_run0_eq : (box27686_18_gram1033_right.bind (run row27686Orientation.signs 5 0xa3419731403191434371)) = box27686_18_gram1037_run0 := by decide +kernel

private theorem box27686_18_gram1037_run : box27686_18_gram1033_right.bind (run row27686Orientation.signs 5 0xa3419731403191434371) = box27686_18_gram1037_run0 :=
  box27686_18_gram1037_run0_eq

private def box27686_18_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1037_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram1037_left : Option (Grid 12) := box27686_18_gram1037_leftRows.map Grid.ofRows
private theorem box27686_18_gram1037_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1037_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram1037_left := by decide +kernel

private def box27686_18_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1037_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram1037_right : Option (Grid 12) := box27686_18_gram1037_rightRows.map Grid.ofRows
private theorem box27686_18_gram1037_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1037_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram1037_right := by decide +kernel

private def box27686_18_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1037_left.bind (run row27686Orientation.signs 14 0xa094a9839073a34140319870974087a380a3a073a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1038_run0 : Option (Grid 12) := box27686_18_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1038_run0_eq : (box27686_18_gram1037_left.bind (run row27686Orientation.signs 14 0xa094a9839073a34140319870974087a380a3a073a471a37143717031)) = box27686_18_gram1038_run0 := by decide +kernel

private theorem box27686_18_gram1038_run : box27686_18_gram1037_left.bind (run row27686Orientation.signs 14 0xa094a9839073a34140319870974087a380a3a073a471a37143717031) = box27686_18_gram1038_run0 :=
  box27686_18_gram1038_run0_eq

def box27686_18_gram1038 : Tree 12 := .close 14 0xa094a9839073a34140319870974087a380a3a073a471a37143717031
private theorem box27686_18_gram1038_checked : box27686_18_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1037_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1038_run (by decide +kernel)

private def box27686_18_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1037_right.bind (run row27686Orientation.signs 32 0xa094a084a983807387a1a0919031a490a387917487a3879381939783987391739073a341a490974084a797a387a387938493a9839871a3414031a940974087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1039_run0 : Option (Grid 12) := box27686_18_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1039_run0_eq : (box27686_18_gram1037_right.bind (run row27686Orientation.signs 32 0xa094a084a983807387a1a0919031a490a387917487a3879381939783987391739073a341a490974084a797a387a387938493a9839871a3414031a940974087a3a0739143a471a37143717031)) = box27686_18_gram1039_run0 := by decide +kernel

private def box27686_18_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1039_run0.bind (run row27686Orientation.signs 6 0xa094a084a983807387a1a091))).map Grid.toRows)
private def box27686_18_gram1039_run32 : Option (Grid 12) := box27686_18_gram1039_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1039_run32_eq : (box27686_18_gram1039_run0.bind (run row27686Orientation.signs 6 0xa094a084a983807387a1a091)) = box27686_18_gram1039_run32 := by decide +kernel

private theorem box27686_18_gram1039_run : box27686_18_gram1037_right.bind (run row27686Orientation.signs 38 0xa094a084a983807387a1a0919031a490a387917487a3879381939783987391739073a341a490974084a797a387a387938493a9839871a3414031a940974087a3a0739143a471a37143717031) = box27686_18_gram1039_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa094a084a983807387a1a0919031a490a387917487a3879381939783987391739073a341a490974084a797a387a387938493a9839871a3414031a940974087a3a0739143a471a37143717031 box27686_18_gram1039_run0_eq (box27686_18_gram1039_run32_eq)

def box27686_18_gram1039 : Tree 12 := .close 38 0xa094a084a983807387a1a0919031a490a387917487a3879381939783987391739073a341a490974084a797a387a387938493a9839871a3414031a940974087a3a0739143a471a37143717031
private theorem box27686_18_gram1039_checked : box27686_18_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1037_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1039_run (by decide +kernel)

def box27686_18_gram1037 : Tree 12 := .split 5 0xa3419731403191434371 1 7 (-103808708221116) box27686_18_gram1038 box27686_18_gram1039
private theorem box27686_18_gram1037_checked : box27686_18_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1033_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1037_run box27686_18_gram1037_left_eq box27686_18_gram1037_right_eq box27686_18_gram1038_checked box27686_18_gram1039_checked

def box27686_18_gram1033 : Tree 12 := .split 4 0xa051a341507375a1 3 7 (28664644672305) box27686_18_gram1034 box27686_18_gram1037
private theorem box27686_18_gram1033_checked : box27686_18_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1032_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1033_run box27686_18_gram1033_left_eq box27686_18_gram1033_right_eq box27686_18_gram1034_checked box27686_18_gram1037_checked

private def box27686_18_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1032_right.bind (run row27686Orientation.signs 7 0xa940a0519541507375a1a471a341))).map Grid.toRows)
private def box27686_18_gram1040_run0 : Option (Grid 12) := box27686_18_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1040_run0_eq : (box27686_18_gram1032_right.bind (run row27686Orientation.signs 7 0xa940a0519541507375a1a471a341)) = box27686_18_gram1040_run0 := by decide +kernel

private theorem box27686_18_gram1040_run : box27686_18_gram1032_right.bind (run row27686Orientation.signs 7 0xa940a0519541507375a1a471a341) = box27686_18_gram1040_run0 :=
  box27686_18_gram1040_run0_eq

private def box27686_18_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1040_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram1040_left : Option (Grid 12) := box27686_18_gram1040_leftRows.map Grid.ofRows
private theorem box27686_18_gram1040_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1040_run0 0 0 3 7 (28664644672305) false = box27686_18_gram1040_left := by decide +kernel

private def box27686_18_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1040_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram1040_right : Option (Grid 12) := box27686_18_gram1040_rightRows.map Grid.ofRows
private theorem box27686_18_gram1040_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1040_run0 0 0 3 7 (28664644672305) true = box27686_18_gram1040_right := by decide +kernel

private def box27686_18_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1040_left.bind (run row27686Orientation.signs 3 0x403143717031))).map Grid.toRows)
private def box27686_18_gram1041_run0 : Option (Grid 12) := box27686_18_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1041_run0_eq : (box27686_18_gram1040_left.bind (run row27686Orientation.signs 3 0x403143717031)) = box27686_18_gram1041_run0 := by decide +kernel

private theorem box27686_18_gram1041_run : box27686_18_gram1040_left.bind (run row27686Orientation.signs 3 0x403143717031) = box27686_18_gram1041_run0 :=
  box27686_18_gram1041_run0_eq

private def box27686_18_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1041_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1041_left : Option (Grid 12) := box27686_18_gram1041_leftRows.map Grid.ofRows
private theorem box27686_18_gram1041_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1041_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1041_left := by decide +kernel

private def box27686_18_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1041_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1041_right : Option (Grid 12) := box27686_18_gram1041_rightRows.map Grid.ofRows
private theorem box27686_18_gram1041_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1041_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1041_right := by decide +kernel

private def box27686_18_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1041_left.bind (run row27686Orientation.signs 12 0x849398408493807384a798a387a3a341a94097a3a471a051))).map Grid.toRows)
private def box27686_18_gram1042_run0 : Option (Grid 12) := box27686_18_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1042_run0_eq : (box27686_18_gram1041_left.bind (run row27686Orientation.signs 12 0x849398408493807384a798a387a3a341a94097a3a471a051)) = box27686_18_gram1042_run0 := by decide +kernel

private theorem box27686_18_gram1042_run : box27686_18_gram1041_left.bind (run row27686Orientation.signs 12 0x849398408493807384a798a387a3a341a94097a3a471a051) = box27686_18_gram1042_run0 :=
  box27686_18_gram1042_run0_eq

private def box27686_18_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1042_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram1042_left : Option (Grid 12) := box27686_18_gram1042_leftRows.map Grid.ofRows
private theorem box27686_18_gram1042_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1042_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram1042_left := by decide +kernel

private def box27686_18_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1042_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram1042_right : Option (Grid 12) := box27686_18_gram1042_rightRows.map Grid.ofRows
private theorem box27686_18_gram1042_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1042_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram1042_right := by decide +kernel

private def box27686_18_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1042_left.bind (run row27686Orientation.signs 21 0xa09490a3a9839873a073a341403198a0a9409840974084a787a3a983a0738073a471a371437170319840))).map Grid.toRows)
private def box27686_18_gram1043_run0 : Option (Grid 12) := box27686_18_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1043_run0_eq : (box27686_18_gram1042_left.bind (run row27686Orientation.signs 21 0xa09490a3a9839873a073a341403198a0a9409840974084a787a3a983a0738073a471a371437170319840)) = box27686_18_gram1043_run0 := by decide +kernel

private theorem box27686_18_gram1043_run : box27686_18_gram1042_left.bind (run row27686Orientation.signs 21 0xa09490a3a9839873a073a341403198a0a9409840974084a787a3a983a0738073a471a371437170319840) = box27686_18_gram1043_run0 :=
  box27686_18_gram1043_run0_eq

def box27686_18_gram1043 : Tree 12 := .close 21 0xa09490a3a9839873a073a341403198a0a9409840974084a787a3a983a0738073a471a371437170319840
private theorem box27686_18_gram1043_checked : box27686_18_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1042_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1043_run (by decide +kernel)

private def box27686_18_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1042_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792b3a9b265b573b79292a0a9409740b3a9b398b79497a392a390a3a9839873a0515031a9409840974084a787a390a3a983a273927352735371a34140313270a07375a1a47143717031))).map Grid.toRows)
private def box27686_18_gram1044_run0 : Option (Grid 12) := box27686_18_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1044_run0_eq : (box27686_18_gram1042_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792b3a9b265b573b79292a0a9409740b3a9b398b79497a392a390a3a9839873a0515031a9409840974084a787a390a3a983a273927352735371a34140313270a07375a1a47143717031)) = box27686_18_gram1044_run0 := by decide +kernel

private def box27686_18_gram1044_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1044_run0.bind (run row27686Orientation.signs 8 0x52b6b2a3b573b792b3a9b265b573b792))).map Grid.toRows)
private def box27686_18_gram1044_run32 : Option (Grid 12) := box27686_18_gram1044_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1044_run32_eq : (box27686_18_gram1044_run0.bind (run row27686Orientation.signs 8 0x52b6b2a3b573b792b3a9b265b573b792)) = box27686_18_gram1044_run32 := by decide +kernel

private theorem box27686_18_gram1044_run : box27686_18_gram1042_right.bind (run row27686Orientation.signs 40 0x52b6b2a3b573b792b3a9b265b573b79292a0a9409740b3a9b398b79497a392a390a3a9839873a0515031a9409840974084a787a390a3a983a273927352735371a34140313270a07375a1a47143717031) = box27686_18_gram1044_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b2a3b573b792b3a9b265b573b79292a0a9409740b3a9b398b79497a392a390a3a9839873a0515031a9409840974084a787a390a3a983a273927352735371a34140313270a07375a1a47143717031 box27686_18_gram1044_run0_eq (box27686_18_gram1044_run32_eq)

def box27686_18_gram1044 : Tree 12 := .close 40 0x52b6b2a3b573b792b3a9b265b573b79292a0a9409740b3a9b398b79497a392a390a3a9839873a0515031a9409840974084a787a390a3a983a273927352735371a34140313270a07375a1a47143717031
private theorem box27686_18_gram1044_checked : box27686_18_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1042_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1044_run (by decide +kernel)

def box27686_18_gram1042 : Tree 12 := .split 12 0x849398408493807384a798a387a3a341a94097a3a471a051 1 7 (-103808708221116) box27686_18_gram1043 box27686_18_gram1044
private theorem box27686_18_gram1042_checked : box27686_18_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1041_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1042_run box27686_18_gram1042_left_eq box27686_18_gram1042_right_eq box27686_18_gram1043_checked box27686_18_gram1044_checked

private def box27686_18_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1041_right.bind (run row27686Orientation.signs 6 0x84a798a397a387a3a471a341))).map Grid.toRows)
private def box27686_18_gram1045_run0 : Option (Grid 12) := box27686_18_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1045_run0_eq : (box27686_18_gram1041_right.bind (run row27686Orientation.signs 6 0x84a798a397a387a3a471a341)) = box27686_18_gram1045_run0 := by decide +kernel

private theorem box27686_18_gram1045_run : box27686_18_gram1041_right.bind (run row27686Orientation.signs 6 0x84a798a397a387a3a471a341) = box27686_18_gram1045_run0 :=
  box27686_18_gram1045_run0_eq

private def box27686_18_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1045_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram1045_left : Option (Grid 12) := box27686_18_gram1045_leftRows.map Grid.ofRows
private theorem box27686_18_gram1045_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1045_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram1045_left := by decide +kernel

private def box27686_18_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1045_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram1045_right : Option (Grid 12) := box27686_18_gram1045_rightRows.map Grid.ofRows
private theorem box27686_18_gram1045_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1045_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram1045_right := by decide +kernel

private def box27686_18_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1045_left.bind (run row27686Orientation.signs 20 0xa27332a0a27332a0974087a3a273a051a341403132a098408493a273a0738073a471847143717031))).map Grid.toRows)
private def box27686_18_gram1046_run0 : Option (Grid 12) := box27686_18_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1046_run0_eq : (box27686_18_gram1045_left.bind (run row27686Orientation.signs 20 0xa27332a0a27332a0974087a3a273a051a341403132a098408493a273a0738073a471847143717031)) = box27686_18_gram1046_run0 := by decide +kernel

private theorem box27686_18_gram1046_run : box27686_18_gram1045_left.bind (run row27686Orientation.signs 20 0xa27332a0a27332a0974087a3a273a051a341403132a098408493a273a0738073a471847143717031) = box27686_18_gram1046_run0 :=
  box27686_18_gram1046_run0_eq

private def box27686_18_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1046_run0 0 0 3 7 (22710215352903) false).map Grid.toRows)
private def box27686_18_gram1046_left : Option (Grid 12) := box27686_18_gram1046_leftRows.map Grid.ofRows
private theorem box27686_18_gram1046_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1046_run0 0 0 3 7 (22710215352903) false = box27686_18_gram1046_left := by decide +kernel

private def box27686_18_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1046_run0 0 0 3 7 (22710215352903) true).map Grid.toRows)
private def box27686_18_gram1046_right : Option (Grid 12) := box27686_18_gram1046_rightRows.map Grid.ofRows
private theorem box27686_18_gram1046_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1046_run0 0 0 3 7 (22710215352903) true = box27686_18_gram1046_right := by decide +kernel

private def box27686_18_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1046_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573ba81b781b3a9b7a8b398b1988793b193ba83a9839873a27352739173a3413270a9409740b39887a39873a073907343717031))).map Grid.toRows)
private def box27686_18_gram1047_run0 : Option (Grid 12) := box27686_18_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1047_run0_eq : (box27686_18_gram1046_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573ba81b781b3a9b7a8b398b1988793b193ba83a9839873a27352739173a3413270a9409740b39887a39873a073907343717031)) = box27686_18_gram1047_run0 := by decide +kernel

private theorem box27686_18_gram1047_run : box27686_18_gram1046_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573ba81b781b3a9b7a8b398b1988793b193ba83a9839873a27352739173a3413270a9409740b39887a39873a073907343717031) = box27686_18_gram1047_run0 :=
  box27686_18_gram1047_run0_eq

def box27686_18_gram1047 : Tree 12 := .close 28 0x52b6b2a3b573ba81b781b3a9b7a8b398b1988793b193ba83a9839873a27352739173a3413270a9409740b39887a39873a073907343717031
private theorem box27686_18_gram1047_checked : box27686_18_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1046_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1047_run (by decide +kernel)

private def box27686_18_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1046_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5a675ba65b2a3b573a273a62132a0b3a9b7a861a587a375a38793ba83a983b783a2732173a0735371a341a62132a0a9409740b39861a5a67575a387939873a2732173a073907353714371703132a0))).map Grid.toRows)
private def box27686_18_gram1048_run0 : Option (Grid 12) := box27686_18_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1048_run0_eq : (box27686_18_gram1046_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5a675ba65b2a3b573a273a62132a0b3a9b7a861a587a375a38793ba83a983b783a2732173a0735371a341a62132a0a9409740b39861a5a67575a387939873a2732173a073907353714371703132a0)) = box27686_18_gram1048_run0 := by decide +kernel

private def box27686_18_gram1048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1048_run0.bind (run row27686Orientation.signs 10 0x21b6b1a561a5a675ba65b2a3b573a273a62132a0))).map Grid.toRows)
private def box27686_18_gram1048_run32 : Option (Grid 12) := box27686_18_gram1048_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1048_run32_eq : (box27686_18_gram1048_run0.bind (run row27686Orientation.signs 10 0x21b6b1a561a5a675ba65b2a3b573a273a62132a0)) = box27686_18_gram1048_run32 := by decide +kernel

private theorem box27686_18_gram1048_run : box27686_18_gram1046_right.bind (run row27686Orientation.signs 42 0x21b6b1a561a5a675ba65b2a3b573a273a62132a0b3a9b7a861a587a375a38793ba83a983b783a2732173a0735371a341a62132a0a9409740b39861a5a67575a387939873a2732173a073907353714371703132a0) = box27686_18_gram1048_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x21b6b1a561a5a675ba65b2a3b573a273a62132a0b3a9b7a861a587a375a38793ba83a983b783a2732173a0735371a341a62132a0a9409740b39861a5a67575a387939873a2732173a073907353714371703132a0 box27686_18_gram1048_run0_eq (box27686_18_gram1048_run32_eq)

def box27686_18_gram1048 : Tree 12 := .close 42 0x21b6b1a561a5a675ba65b2a3b573a273a62132a0b3a9b7a861a587a375a38793ba83a983b783a2732173a0735371a341a62132a0a9409740b39861a5a67575a387939873a2732173a073907353714371703132a0
private theorem box27686_18_gram1048_checked : box27686_18_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1046_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1048_run (by decide +kernel)

def box27686_18_gram1046 : Tree 12 := .split 20 0xa27332a0a27332a0974087a3a273a051a341403132a098408493a273a0738073a471847143717031 3 7 (22710215352903) box27686_18_gram1047 box27686_18_gram1048
private theorem box27686_18_gram1046_checked : box27686_18_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1045_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1046_run box27686_18_gram1046_left_eq box27686_18_gram1046_right_eq box27686_18_gram1047_checked box27686_18_gram1048_checked

private def box27686_18_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1045_right.bind (run row27686Orientation.signs 14 0x5371a051a3414031984061a5a6758493807375a1a471847143717031))).map Grid.toRows)
private def box27686_18_gram1049_run0 : Option (Grid 12) := box27686_18_gram1049_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1049_run0_eq : (box27686_18_gram1045_right.bind (run row27686Orientation.signs 14 0x5371a051a3414031984061a5a6758493807375a1a471847143717031)) = box27686_18_gram1049_run0 := by decide +kernel

private theorem box27686_18_gram1049_run : box27686_18_gram1045_right.bind (run row27686Orientation.signs 14 0x5371a051a3414031984061a5a6758493807375a1a471847143717031) = box27686_18_gram1049_run0 :=
  box27686_18_gram1049_run0_eq

private def box27686_18_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1049_run0 0 0 3 7 (22710215352903) false).map Grid.toRows)
private def box27686_18_gram1049_left : Option (Grid 12) := box27686_18_gram1049_leftRows.map Grid.ofRows
private theorem box27686_18_gram1049_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1049_run0 0 0 3 7 (22710215352903) false = box27686_18_gram1049_left := by decide +kernel

private def box27686_18_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1049_run0 0 0 3 7 (22710215352903) true).map Grid.toRows)
private def box27686_18_gram1049_right : Option (Grid 12) := box27686_18_gram1049_rightRows.map Grid.ofRows
private theorem box27686_18_gram1049_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1049_run0 0 0 3 7 (22710215352903) true = box27686_18_gram1049_right := by decide +kernel

private def box27686_18_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1049_left.bind (run row27686Orientation.signs 32 0x63a9a9b896b898b6ba65b5739671a651a621862176216321a9409740914096b8b7a861a590a3ba8376a2a6218621b39861a5b7839873827391738173a6536352a9409740b39887a390a387939873a27352732173a0736372a34140313270a940974043717031))).map Grid.toRows)
private def box27686_18_gram1050_run0 : Option (Grid 12) := box27686_18_gram1050_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1050_run0_eq : (box27686_18_gram1049_left.bind (run row27686Orientation.signs 32 0x63a9a9b896b898b6ba65b5739671a651a621862176216321a9409740914096b8b7a861a590a3ba8376a2a6218621b39861a5b7839873827391738173a6536352a9409740b39887a390a387939873a27352732173a0736372a34140313270a940974043717031)) = box27686_18_gram1050_run0 := by decide +kernel

private def box27686_18_gram1050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1050_run0.bind (run row27686Orientation.signs 19 0x63a9a9b896b898b6ba65b5739671a651a621862176216321a9409740914096b8b7a861a590a3))).map Grid.toRows)
private def box27686_18_gram1050_run32 : Option (Grid 12) := box27686_18_gram1050_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1050_run32_eq : (box27686_18_gram1050_run0.bind (run row27686Orientation.signs 19 0x63a9a9b896b898b6ba65b5739671a651a621862176216321a9409740914096b8b7a861a590a3)) = box27686_18_gram1050_run32 := by decide +kernel

private theorem box27686_18_gram1050_run : box27686_18_gram1049_left.bind (run row27686Orientation.signs 51 0x63a9a9b896b898b6ba65b5739671a651a621862176216321a9409740914096b8b7a861a590a3ba8376a2a6218621b39861a5b7839873827391738173a6536352a9409740b39887a390a387939873a27352732173a0736372a34140313270a940974043717031) = box27686_18_gram1050_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63a9a9b896b898b6ba65b5739671a651a621862176216321a9409740914096b8b7a861a590a3ba8376a2a6218621b39861a5b7839873827391738173a6536352a9409740b39887a390a387939873a27352732173a0736372a34140313270a940974043717031 box27686_18_gram1050_run0_eq (box27686_18_gram1050_run32_eq)

def box27686_18_gram1050 : Tree 12 := .close 51 0x63a9a9b896b898b6ba65b5739671a651a621862176216321a9409740914096b8b7a861a590a3ba8376a2a6218621b39861a5b7839873827391738173a6536352a9409740b39887a390a387939873a27352732173a0736372a34140313270a940974043717031
private theorem box27686_18_gram1050_checked : box27686_18_gram1050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1049_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1050_run (by decide +kernel)

private def box27686_18_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1049_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621974061a58193987382739173907376a2a6219740914061a587a390a38793a2732173a3414031a6213270a9409740a2732173a073437170313270))).map Grid.toRows)
private def box27686_18_gram1051_run0 : Option (Grid 12) := box27686_18_gram1051_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1051_run0_eq : (box27686_18_gram1049_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621974061a58193987382739173907376a2a6219740914061a587a390a38793a2732173a3414031a6213270a9409740a2732173a073437170313270)) = box27686_18_gram1051_run0 := by decide +kernel

private def box27686_18_gram1051_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1051_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_18_gram1051_run32 : Option (Grid 12) := box27686_18_gram1051_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1051_run32_eq : (box27686_18_gram1051_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_18_gram1051_run32 := by decide +kernel

private theorem box27686_18_gram1051_run : box27686_18_gram1049_right.bind (run row27686Orientation.signs 35 0x86b996b898b6967186217621974061a58193987382739173907376a2a6219740914061a587a390a38793a2732173a3414031a6213270a9409740a2732173a073437170313270) = box27686_18_gram1051_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b6967186217621974061a58193987382739173907376a2a6219740914061a587a390a38793a2732173a3414031a6213270a9409740a2732173a073437170313270 box27686_18_gram1051_run0_eq (box27686_18_gram1051_run32_eq)

def box27686_18_gram1051 : Tree 12 := .close 35 0x86b996b898b6967186217621974061a58193987382739173907376a2a6219740914061a587a390a38793a2732173a3414031a6213270a9409740a2732173a073437170313270
private theorem box27686_18_gram1051_checked : box27686_18_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1049_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1051_run (by decide +kernel)

def box27686_18_gram1049 : Tree 12 := .split 14 0x5371a051a3414031984061a5a6758493807375a1a471847143717031 3 7 (22710215352903) box27686_18_gram1050 box27686_18_gram1051
private theorem box27686_18_gram1049_checked : box27686_18_gram1049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1045_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1049_run box27686_18_gram1049_left_eq box27686_18_gram1049_right_eq box27686_18_gram1050_checked box27686_18_gram1051_checked

def box27686_18_gram1045 : Tree 12 := .split 6 0x84a798a397a387a3a471a341 1 7 (-103808708221116) box27686_18_gram1046 box27686_18_gram1049
private theorem box27686_18_gram1045_checked : box27686_18_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1041_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1045_run box27686_18_gram1045_left_eq box27686_18_gram1045_right_eq box27686_18_gram1046_checked box27686_18_gram1049_checked

def box27686_18_gram1041 : Tree 12 := .split 3 0x403143717031 1 10 (149803737569230) box27686_18_gram1042 box27686_18_gram1045
private theorem box27686_18_gram1041_checked : box27686_18_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1040_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1041_run box27686_18_gram1041_left_eq box27686_18_gram1041_right_eq box27686_18_gram1042_checked box27686_18_gram1045_checked

private def box27686_18_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1040_right.bind (run row27686Orientation.signs 6 0x98a3a341a94097a3a0734371))).map Grid.toRows)
private def box27686_18_gram1052_run0 : Option (Grid 12) := box27686_18_gram1052_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1052_run0_eq : (box27686_18_gram1040_right.bind (run row27686Orientation.signs 6 0x98a3a341a94097a3a0734371)) = box27686_18_gram1052_run0 := by decide +kernel

private theorem box27686_18_gram1052_run : box27686_18_gram1040_right.bind (run row27686Orientation.signs 6 0x98a3a341a94097a3a0734371) = box27686_18_gram1052_run0 :=
  box27686_18_gram1052_run0_eq

private def box27686_18_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1052_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1052_left : Option (Grid 12) := box27686_18_gram1052_leftRows.map Grid.ofRows
private theorem box27686_18_gram1052_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1052_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1052_left := by decide +kernel

private def box27686_18_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1052_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1052_right : Option (Grid 12) := box27686_18_gram1052_rightRows.map Grid.ofRows
private theorem box27686_18_gram1052_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1052_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1052_right := by decide +kernel

private def box27686_18_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1052_left.bind (run row27686Orientation.signs 10 0x984084a787a384938073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_18_gram1053_run0 : Option (Grid 12) := box27686_18_gram1053_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1053_run0_eq : (box27686_18_gram1052_left.bind (run row27686Orientation.signs 10 0x984084a787a384938073a34187a3a471a051a341)) = box27686_18_gram1053_run0 := by decide +kernel

private theorem box27686_18_gram1053_run : box27686_18_gram1052_left.bind (run row27686Orientation.signs 10 0x984084a787a384938073a34187a3a471a051a341) = box27686_18_gram1053_run0 :=
  box27686_18_gram1053_run0_eq

private def box27686_18_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1053_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram1053_left : Option (Grid 12) := box27686_18_gram1053_leftRows.map Grid.ofRows
private theorem box27686_18_gram1053_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1053_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram1053_left := by decide +kernel

private def box27686_18_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1053_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram1053_right : Option (Grid 12) := box27686_18_gram1053_rightRows.map Grid.ofRows
private theorem box27686_18_gram1053_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1053_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram1053_right := by decide +kernel

private def box27686_18_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1053_left.bind (run row27686Orientation.signs 12 0xa094a983a341403198a0a983a0738073a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1054_run0 : Option (Grid 12) := box27686_18_gram1054_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1054_run0_eq : (box27686_18_gram1053_left.bind (run row27686Orientation.signs 12 0xa094a983a341403198a0a983a0738073a471a37143717031)) = box27686_18_gram1054_run0 := by decide +kernel

private theorem box27686_18_gram1054_run : box27686_18_gram1053_left.bind (run row27686Orientation.signs 12 0xa094a983a341403198a0a983a0738073a471a37143717031) = box27686_18_gram1054_run0 :=
  box27686_18_gram1054_run0_eq

def box27686_18_gram1054 : Tree 12 := .close 12 0xa094a983a341403198a0a983a0738073a471a37143717031
private theorem box27686_18_gram1054_checked : box27686_18_gram1054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1053_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1054_run (by decide +kernel)

private def box27686_18_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1053_right.bind (run row27686Orientation.signs 18 0x93a898a3a9839873a9409840974087a390a3a983a0738073a3414031a940a47143717031))).map Grid.toRows)
private def box27686_18_gram1055_run0 : Option (Grid 12) := box27686_18_gram1055_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1055_run0_eq : (box27686_18_gram1053_right.bind (run row27686Orientation.signs 18 0x93a898a3a9839873a9409840974087a390a3a983a0738073a3414031a940a47143717031)) = box27686_18_gram1055_run0 := by decide +kernel

private theorem box27686_18_gram1055_run : box27686_18_gram1053_right.bind (run row27686Orientation.signs 18 0x93a898a3a9839873a9409840974087a390a3a983a0738073a3414031a940a47143717031) = box27686_18_gram1055_run0 :=
  box27686_18_gram1055_run0_eq

def box27686_18_gram1055 : Tree 12 := .close 18 0x93a898a3a9839873a9409840974087a390a3a983a0738073a3414031a940a47143717031
private theorem box27686_18_gram1055_checked : box27686_18_gram1055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1053_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1055_run (by decide +kernel)

def box27686_18_gram1053 : Tree 12 := .split 10 0x984084a787a384938073a34187a3a471a051a341 1 7 (-103808708221116) box27686_18_gram1054 box27686_18_gram1055
private theorem box27686_18_gram1053_checked : box27686_18_gram1053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1052_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1053_run box27686_18_gram1053_left_eq box27686_18_gram1053_right_eq box27686_18_gram1054_checked box27686_18_gram1055_checked

private def box27686_18_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1052_right.bind (run row27686Orientation.signs 22 0x84a7a27332a0a27332a0a27332a0a27332a0a273a073a341403132a043a787a3a273a34132a0a273a471a051))).map Grid.toRows)
private def box27686_18_gram1056_run0 : Option (Grid 12) := box27686_18_gram1056_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1056_run0_eq : (box27686_18_gram1052_right.bind (run row27686Orientation.signs 22 0x84a7a27332a0a27332a0a27332a0a27332a0a273a073a341403132a043a787a3a273a34132a0a273a471a051)) = box27686_18_gram1056_run0 := by decide +kernel

private theorem box27686_18_gram1056_run : box27686_18_gram1052_right.bind (run row27686Orientation.signs 22 0x84a7a27332a0a27332a0a27332a0a27332a0a273a073a341403132a043a787a3a273a34132a0a273a471a051) = box27686_18_gram1056_run0 :=
  box27686_18_gram1056_run0_eq

private def box27686_18_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1056_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram1056_left : Option (Grid 12) := box27686_18_gram1056_leftRows.map Grid.ofRows
private theorem box27686_18_gram1056_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1056_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram1056_left := by decide +kernel

private def box27686_18_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1056_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram1056_right : Option (Grid 12) := box27686_18_gram1056_rightRows.map Grid.ofRows
private theorem box27686_18_gram1056_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1056_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram1056_right := by decide +kernel

private def box27686_18_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1056_left.bind (run row27686Orientation.signs 32 0x8162826186b996b896a561a5a67575a38193a983987395738273917321735371a341a621862182a032a0a490a940974061a5a67597a387a375a390a380a370a38193a9839873a2732173a0735371a3414031a62132a0a9409840974084a761a5a6758493a27391732173a0738073914375a1a471437132717531703132a0))).map Grid.toRows)
private def box27686_18_gram1057_run0 : Option (Grid 12) := box27686_18_gram1057_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1057_run0_eq : (box27686_18_gram1056_left.bind (run row27686Orientation.signs 32 0x8162826186b996b896a561a5a67575a38193a983987395738273917321735371a341a621862182a032a0a490a940974061a5a67597a387a375a390a380a370a38193a9839873a2732173a0735371a3414031a62132a0a9409840974084a761a5a6758493a27391732173a0738073914375a1a471437132717531703132a0)) = box27686_18_gram1057_run0 := by decide +kernel

private def box27686_18_gram1057_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1057_run0.bind (run row27686Orientation.signs 31 0x8162826186b996b896a561a5a67575a38193a983987395738273917321735371a341a621862182a032a0a490a940974061a5a67597a387a375a390a380a3))).map Grid.toRows)
private def box27686_18_gram1057_run32 : Option (Grid 12) := box27686_18_gram1057_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1057_run32_eq : (box27686_18_gram1057_run0.bind (run row27686Orientation.signs 31 0x8162826186b996b896a561a5a67575a38193a983987395738273917321735371a341a621862182a032a0a490a940974061a5a67597a387a375a390a380a3)) = box27686_18_gram1057_run32 := by decide +kernel

private theorem box27686_18_gram1057_run : box27686_18_gram1056_left.bind (run row27686Orientation.signs 63 0x8162826186b996b896a561a5a67575a38193a983987395738273917321735371a341a621862182a032a0a490a940974061a5a67597a387a375a390a380a370a38193a9839873a2732173a0735371a3414031a62132a0a9409840974084a761a5a6758493a27391732173a0738073914375a1a471437132717531703132a0) = box27686_18_gram1057_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x8162826186b996b896a561a5a67575a38193a983987395738273917321735371a341a621862182a032a0a490a940974061a5a67597a387a375a390a380a370a38193a9839873a2732173a0735371a3414031a62132a0a9409840974084a761a5a6758493a27391732173a0738073914375a1a471437132717531703132a0 box27686_18_gram1057_run0_eq (box27686_18_gram1057_run32_eq)

def box27686_18_gram1057 : Tree 12 := .close 63 0x8162826186b996b896a561a5a67575a38193a983987395738273917321735371a341a621862182a032a0a490a940974061a5a67597a387a375a390a380a370a38193a9839873a2732173a0735371a3414031a62132a0a9409840974084a761a5a6758493a27391732173a0738073914375a1a471437132717531703132a0
private theorem box27686_18_gram1057_checked : box27686_18_gram1057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1056_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1057_run (by decide +kernel)

private def box27686_18_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1056_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b896a561a59873957382739173217396719571a651a621862132a0a9409740914061a5a67575a390a381939873a273827391732173807376a25371a62132a0a9409740914061a590a3a2732173a62132a0a94061a5a67587a375a3a273a3414031984084932173a0738073a471847153714371703132a0))).map Grid.toRows)
private def box27686_18_gram1058_run0 : Option (Grid 12) := box27686_18_gram1058_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1058_run0_eq : (box27686_18_gram1056_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b896a561a59873957382739173217396719571a651a621862132a0a9409740914061a5a67575a390a381939873a273827391732173807376a25371a62132a0a9409740914061a590a3a2732173a62132a0a94061a5a67587a375a3a273a3414031984084932173a0738073a471847153714371703132a0)) = box27686_18_gram1058_run0 := by decide +kernel

private def box27686_18_gram1058_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1058_run0.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b896a561a59873957382739173217396719571a651a621862132a0a9409740914061a5a67575a390a381939873a2738273917321738073))).map Grid.toRows)
private def box27686_18_gram1058_run32 : Option (Grid 12) := box27686_18_gram1058_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1058_run32_eq : (box27686_18_gram1058_run0.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b896a561a59873957382739173217396719571a651a621862132a0a9409740914061a5a67575a390a381939873a2738273917321738073)) = box27686_18_gram1058_run32 := by decide +kernel

private def box27686_18_gram1058_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1058_run32.bind (run row27686Orientation.signs 5 0x409884a798b687329671))).map Grid.toRows)
private def box27686_18_gram1058_run64 : Option (Grid 12) := box27686_18_gram1058_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1058_run64_eq : (box27686_18_gram1058_run32.bind (run row27686Orientation.signs 5 0x409884a798b687329671)) = box27686_18_gram1058_run64 := by decide +kernel

private theorem box27686_18_gram1058_run : box27686_18_gram1056_right.bind (run row27686Orientation.signs 69 0x409884a798b68732967182618621762186b996b896a561a59873957382739173217396719571a651a621862132a0a9409740914061a5a67575a390a381939873a273827391732173807376a25371a62132a0a9409740914061a590a3a2732173a62132a0a94061a5a67587a375a3a273a3414031984084932173a0738073a471847153714371703132a0) = box27686_18_gram1058_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x409884a798b68732967182618621762186b996b896a561a59873957382739173217396719571a651a621862132a0a9409740914061a5a67575a390a381939873a273827391732173807376a25371a62132a0a9409740914061a590a3a2732173a62132a0a94061a5a67587a375a3a273a3414031984084932173a0738073a471847153714371703132a0 box27686_18_gram1058_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x409884a798b68732967182618621762186b996b896a561a59873957382739173217396719571a651a621862132a0a9409740914061a5a67575a390a381939873a2738273917321738073 box27686_18_gram1058_run32_eq (box27686_18_gram1058_run64_eq))

def box27686_18_gram1058 : Tree 12 := .close 69 0x409884a798b68732967182618621762186b996b896a561a59873957382739173217396719571a651a621862132a0a9409740914061a5a67575a390a381939873a273827391732173807376a25371a62132a0a9409740914061a590a3a2732173a62132a0a94061a5a67587a375a3a273a3414031984084932173a0738073a471847153714371703132a0
private theorem box27686_18_gram1058_checked : box27686_18_gram1058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1056_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1058_run (by decide +kernel)

def box27686_18_gram1056 : Tree 12 := .split 22 0x84a7a27332a0a27332a0a27332a0a27332a0a273a073a341403132a043a787a3a273a34132a0a273a471a051 1 7 (-103808708221116) box27686_18_gram1057 box27686_18_gram1058
private theorem box27686_18_gram1056_checked : box27686_18_gram1056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1052_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1056_run box27686_18_gram1056_left_eq box27686_18_gram1056_right_eq box27686_18_gram1057_checked box27686_18_gram1058_checked

def box27686_18_gram1052 : Tree 12 := .split 6 0x98a3a341a94097a3a0734371 1 10 (149803737569230) box27686_18_gram1053 box27686_18_gram1056
private theorem box27686_18_gram1052_checked : box27686_18_gram1052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1040_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1052_run box27686_18_gram1052_left_eq box27686_18_gram1052_right_eq box27686_18_gram1053_checked box27686_18_gram1056_checked

def box27686_18_gram1040 : Tree 12 := .split 7 0xa940a0519541507375a1a471a341 3 7 (28664644672305) box27686_18_gram1041 box27686_18_gram1052
private theorem box27686_18_gram1040_checked : box27686_18_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1032_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1040_run box27686_18_gram1040_left_eq box27686_18_gram1040_right_eq box27686_18_gram1041_checked box27686_18_gram1052_checked

def box27686_18_gram1032 : Tree 12 := .split 6 0x43714351a941a47154717031 1 10 (138304980232201) box27686_18_gram1033 box27686_18_gram1040
theorem box27686_18_gram1032_checked : box27686_18_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1031_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1032_run box27686_18_gram1032_left_eq box27686_18_gram1032_right_eq box27686_18_gram1033_checked box27686_18_gram1040_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
