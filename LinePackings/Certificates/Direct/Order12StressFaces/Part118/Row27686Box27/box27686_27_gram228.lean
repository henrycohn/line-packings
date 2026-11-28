module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram227_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_27_gram228_run0 : Option (Grid 12) := box27686_27_gram228_run0Rows.map Grid.ofRows
private theorem box27686_27_gram228_run0_eq : (box27686_27_gram227_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_27_gram228_run0 := by decide +kernel

private theorem box27686_27_gram228_run : box27686_27_gram227_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_27_gram228_run0 :=
  box27686_27_gram228_run0_eq

private def box27686_27_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram228_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram228_left : Option (Grid 12) := box27686_27_gram228_leftRows.map Grid.ofRows
private theorem box27686_27_gram228_left_eq : splitChild? row27686Orientation.signs box27686_27_gram228_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram228_left := by decide +kernel

private def box27686_27_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram228_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram228_right : Option (Grid 12) := box27686_27_gram228_rightRows.map Grid.ofRows
private theorem box27686_27_gram228_right_eq : splitChild? row27686Orientation.signs box27686_27_gram228_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram228_right := by decide +kernel

private def box27686_27_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram228_left.bind (run row27686Orientation.signs 7 0x87a3a051a341507375a1a4717031))).map Grid.toRows)
private def box27686_27_gram229_run0 : Option (Grid 12) := box27686_27_gram229_run0Rows.map Grid.ofRows
private theorem box27686_27_gram229_run0_eq : (box27686_27_gram228_left.bind (run row27686Orientation.signs 7 0x87a3a051a341507375a1a4717031)) = box27686_27_gram229_run0 := by decide +kernel

private theorem box27686_27_gram229_run : box27686_27_gram228_left.bind (run row27686Orientation.signs 7 0x87a3a051a341507375a1a4717031) = box27686_27_gram229_run0 :=
  box27686_27_gram229_run0_eq

private def box27686_27_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram229_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram229_left : Option (Grid 12) := box27686_27_gram229_leftRows.map Grid.ofRows
private theorem box27686_27_gram229_left_eq : splitChild? row27686Orientation.signs box27686_27_gram229_run0 0 0 3 7 (8754010218727) false = box27686_27_gram229_left := by decide +kernel

private def box27686_27_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram229_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram229_right : Option (Grid 12) := box27686_27_gram229_rightRows.map Grid.ofRows
private theorem box27686_27_gram229_right_eq : splitChild? row27686Orientation.signs box27686_27_gram229_run0 0 0 3 7 (8754010218727) true = box27686_27_gram229_right := by decide +kernel

private def box27686_27_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram229_left.bind (run row27686Orientation.signs 7 0x907380739740403187a343717031))).map Grid.toRows)
private def box27686_27_gram230_run0 : Option (Grid 12) := box27686_27_gram230_run0Rows.map Grid.ofRows
private theorem box27686_27_gram230_run0_eq : (box27686_27_gram229_left.bind (run row27686Orientation.signs 7 0x907380739740403187a343717031)) = box27686_27_gram230_run0 := by decide +kernel

private theorem box27686_27_gram230_run : box27686_27_gram229_left.bind (run row27686Orientation.signs 7 0x907380739740403187a343717031) = box27686_27_gram230_run0 :=
  box27686_27_gram230_run0_eq

private def box27686_27_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram230_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram230_left : Option (Grid 12) := box27686_27_gram230_leftRows.map Grid.ofRows
private theorem box27686_27_gram230_left_eq : splitChild? row27686Orientation.signs box27686_27_gram230_run0 0 0 1 10 (129890654105473) false = box27686_27_gram230_left := by decide +kernel

private def box27686_27_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram230_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram230_right : Option (Grid 12) := box27686_27_gram230_rightRows.map Grid.ofRows
private theorem box27686_27_gram230_right_eq : splitChild? row27686Orientation.signs box27686_27_gram230_run0 0 0 1 10 (129890654105473) true = box27686_27_gram230_right := by decide +kernel

private def box27686_27_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram230_left.bind (run row27686Orientation.signs 13 0xa094a983a073a341a49098708793a983a073a471a051a3419870))).map Grid.toRows)
private def box27686_27_gram231_run0 : Option (Grid 12) := box27686_27_gram231_run0Rows.map Grid.ofRows
private theorem box27686_27_gram231_run0_eq : (box27686_27_gram230_left.bind (run row27686Orientation.signs 13 0xa094a983a073a341a49098708793a983a073a471a051a3419870)) = box27686_27_gram231_run0 := by decide +kernel

private theorem box27686_27_gram231_run : box27686_27_gram230_left.bind (run row27686Orientation.signs 13 0xa094a983a073a341a49098708793a983a073a471a051a3419870) = box27686_27_gram231_run0 :=
  box27686_27_gram231_run0_eq

def box27686_27_gram231 : Tree 12 := .close 13 0xa094a983a073a341a49098708793a983a073a471a051a3419870
private theorem box27686_27_gram231_checked : box27686_27_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram231_run (by decide +kernel)

private def box27686_27_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram230_right.bind (run row27686Orientation.signs 4 0x8793987087a3a341))).map Grid.toRows)
private def box27686_27_gram232_run0 : Option (Grid 12) := box27686_27_gram232_run0Rows.map Grid.ofRows
private theorem box27686_27_gram232_run0_eq : (box27686_27_gram230_right.bind (run row27686Orientation.signs 4 0x8793987087a3a341)) = box27686_27_gram232_run0 := by decide +kernel

private theorem box27686_27_gram232_run : box27686_27_gram230_right.bind (run row27686Orientation.signs 4 0x8793987087a3a341) = box27686_27_gram232_run0 :=
  box27686_27_gram232_run0_eq

private def box27686_27_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram232_run0 0 0 1 7 (-150008271245220) false).map Grid.toRows)
private def box27686_27_gram232_left : Option (Grid 12) := box27686_27_gram232_leftRows.map Grid.ofRows
private theorem box27686_27_gram232_left_eq : splitChild? row27686Orientation.signs box27686_27_gram232_run0 0 0 1 7 (-150008271245220) false = box27686_27_gram232_left := by decide +kernel

private def box27686_27_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram232_run0 0 0 1 7 (-150008271245220) true).map Grid.toRows)
private def box27686_27_gram232_right : Option (Grid 12) := box27686_27_gram232_rightRows.map Grid.ofRows
private theorem box27686_27_gram232_right_eq : splitChild? row27686Orientation.signs box27686_27_gram232_run0 0 0 1 7 (-150008271245220) true = box27686_27_gram232_right := by decide +kernel

private def box27686_27_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram232_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_27_gram233_run0 : Option (Grid 12) := box27686_27_gram233_run0Rows.map Grid.ofRows
private theorem box27686_27_gram233_run0_eq : (box27686_27_gram232_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_27_gram233_run0 := by decide +kernel

private theorem box27686_27_gram233_run : box27686_27_gram232_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_27_gram233_run0 :=
  box27686_27_gram233_run0_eq

def box27686_27_gram233 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_27_gram233_checked : box27686_27_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram232_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram233_run (by decide +kernel)

private def box27686_27_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram232_right.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a3714371))).map Grid.toRows)
private def box27686_27_gram234_run0 : Option (Grid 12) := box27686_27_gram234_run0Rows.map Grid.ofRows
private theorem box27686_27_gram234_run0_eq : (box27686_27_gram232_right.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a3714371)) = box27686_27_gram234_run0 := by decide +kernel

private theorem box27686_27_gram234_run : box27686_27_gram232_right.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a3714371) = box27686_27_gram234_run0 :=
  box27686_27_gram234_run0_eq

def box27686_27_gram234 : Tree 12 := .close 9 0xa983a341a490a940a983a073a471a3714371
private theorem box27686_27_gram234_checked : box27686_27_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram232_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram234_run (by decide +kernel)

def box27686_27_gram232 : Tree 12 := .split 4 0x8793987087a3a341 1 7 (-150008271245220) box27686_27_gram233 box27686_27_gram234
private theorem box27686_27_gram232_checked : box27686_27_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram230_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram232_run box27686_27_gram232_left_eq box27686_27_gram232_right_eq box27686_27_gram233_checked box27686_27_gram234_checked

def box27686_27_gram230 : Tree 12 := .split 7 0x907380739740403187a343717031 1 10 (129890654105473) box27686_27_gram231 box27686_27_gram232
private theorem box27686_27_gram230_checked : box27686_27_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram229_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram230_run box27686_27_gram230_left_eq box27686_27_gram230_right_eq box27686_27_gram231_checked box27686_27_gram232_checked

private def box27686_27_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram229_right.bind (run row27686Orientation.signs 32 0x53a7a38787a575a3879385735371a3417531a490974073a885a787a38793a983a0739073a341a4909870974087a38793a983a0739073a34140319870a37097408073437175317031))).map Grid.toRows)
private def box27686_27_gram235_run0 : Option (Grid 12) := box27686_27_gram235_run0Rows.map Grid.ofRows
private theorem box27686_27_gram235_run0_eq : (box27686_27_gram229_right.bind (run row27686Orientation.signs 32 0x53a7a38787a575a3879385735371a3417531a490974073a885a787a38793a983a0739073a341a4909870974087a38793a983a0739073a34140319870a37097408073437175317031)) = box27686_27_gram235_run0 := by decide +kernel

private def box27686_27_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram235_run0.bind (run row27686Orientation.signs 4 0x53a7a38787a575a3))).map Grid.toRows)
private def box27686_27_gram235_run32 : Option (Grid 12) := box27686_27_gram235_run32Rows.map Grid.ofRows
private theorem box27686_27_gram235_run32_eq : (box27686_27_gram235_run0.bind (run row27686Orientation.signs 4 0x53a7a38787a575a3)) = box27686_27_gram235_run32 := by decide +kernel

private theorem box27686_27_gram235_run : box27686_27_gram229_right.bind (run row27686Orientation.signs 36 0x53a7a38787a575a3879385735371a3417531a490974073a885a787a38793a983a0739073a341a4909870974087a38793a983a0739073a34140319870a37097408073437175317031) = box27686_27_gram235_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x53a7a38787a575a3879385735371a3417531a490974073a885a787a38793a983a0739073a341a4909870974087a38793a983a0739073a34140319870a37097408073437175317031 box27686_27_gram235_run0_eq (box27686_27_gram235_run32_eq)

def box27686_27_gram235 : Tree 12 := .close 36 0x53a7a38787a575a3879385735371a3417531a490974073a885a787a38793a983a0739073a341a4909870974087a38793a983a0739073a34140319870a37097408073437175317031
private theorem box27686_27_gram235_checked : box27686_27_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram229_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram235_run (by decide +kernel)

def box27686_27_gram229 : Tree 12 := .split 7 0x87a3a051a341507375a1a4717031 3 7 (8754010218727) box27686_27_gram230 box27686_27_gram235
private theorem box27686_27_gram229_checked : box27686_27_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram228_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram229_run box27686_27_gram229_left_eq box27686_27_gram229_right_eq box27686_27_gram230_checked box27686_27_gram235_checked

private def box27686_27_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram228_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_27_gram236_run0 : Option (Grid 12) := box27686_27_gram236_run0Rows.map Grid.ofRows
private theorem box27686_27_gram236_run0_eq : (box27686_27_gram228_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_27_gram236_run0 := by decide +kernel

private theorem box27686_27_gram236_run : box27686_27_gram228_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_27_gram236_run0 :=
  box27686_27_gram236_run0_eq

private def box27686_27_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram236_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram236_left : Option (Grid 12) := box27686_27_gram236_leftRows.map Grid.ofRows
private theorem box27686_27_gram236_left_eq : splitChild? row27686Orientation.signs box27686_27_gram236_run0 0 0 3 7 (8754010218727) false = box27686_27_gram236_left := by decide +kernel

private def box27686_27_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram236_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram236_right : Option (Grid 12) := box27686_27_gram236_rightRows.map Grid.ofRows
private theorem box27686_27_gram236_right_eq : splitChild? row27686Orientation.signs box27686_27_gram236_run0 0 0 3 7 (8754010218727) true = box27686_27_gram236_right := by decide +kernel

private def box27686_27_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram236_left.bind (run row27686Orientation.signs 8 0x90739740907397404031507343717031))).map Grid.toRows)
private def box27686_27_gram237_run0 : Option (Grid 12) := box27686_27_gram237_run0Rows.map Grid.ofRows
private theorem box27686_27_gram237_run0_eq : (box27686_27_gram236_left.bind (run row27686Orientation.signs 8 0x90739740907397404031507343717031)) = box27686_27_gram237_run0 := by decide +kernel

private theorem box27686_27_gram237_run : box27686_27_gram236_left.bind (run row27686Orientation.signs 8 0x90739740907397404031507343717031) = box27686_27_gram237_run0 :=
  box27686_27_gram237_run0_eq

private def box27686_27_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram237_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram237_left : Option (Grid 12) := box27686_27_gram237_leftRows.map Grid.ofRows
private theorem box27686_27_gram237_left_eq : splitChild? row27686Orientation.signs box27686_27_gram237_run0 0 0 1 10 (129890654105473) false = box27686_27_gram237_left := by decide +kernel

private def box27686_27_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram237_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram237_right : Option (Grid 12) := box27686_27_gram237_rightRows.map Grid.ofRows
private theorem box27686_27_gram237_right_eq : splitChild? row27686Orientation.signs box27686_27_gram237_run0 0 0 1 10 (129890654105473) true = box27686_27_gram237_right := by decide +kernel

private def box27686_27_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram237_left.bind (run row27686Orientation.signs 32 0x40a980a790a4a0948793a983a073a341a490a9839873a0739073a341a490a9409840974084a797a387a387938493a983a0739073a341a490984097a38493a983a0738073a341a490984087938493a98380738471984084a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073987087938073987087a3a0738073a341a94087a3a471a051a341))).map Grid.toRows)
private def box27686_27_gram238_run0 : Option (Grid 12) := box27686_27_gram238_run0Rows.map Grid.ofRows
private theorem box27686_27_gram238_run0_eq : (box27686_27_gram237_left.bind (run row27686Orientation.signs 32 0x40a980a790a4a0948793a983a073a341a490a9839873a0739073a341a490a9409840974084a797a387a387938493a983a0739073a341a490984097a38493a983a0738073a341a490984087938493a98380738471984084a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073987087938073987087a3a0738073a341a94087a3a471a051a341)) = box27686_27_gram238_run0 := by decide +kernel

private def box27686_27_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram238_run0.bind (run row27686Orientation.signs 32 0x40a980a790a4a0948793a983a073a341a490a9839873a0739073a341a490a9409840974084a797a387a387938493a983a0739073a341a490984097a38493a983a0738073a341a490984087938493a983807384719840))).map Grid.toRows)
private def box27686_27_gram238_run32 : Option (Grid 12) := box27686_27_gram238_run32Rows.map Grid.ofRows
private theorem box27686_27_gram238_run32_eq : (box27686_27_gram238_run0.bind (run row27686Orientation.signs 32 0x40a980a790a4a0948793a983a073a341a490a9839873a0739073a341a490a9409840974084a797a387a387938493a983a0739073a341a490984097a38493a983a0738073a341a490984087938493a983807384719840)) = box27686_27_gram238_run32 := by decide +kernel

private def box27686_27_gram238_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram238_run32.bind (run row27686Orientation.signs 11 0x40a980a790a4a0948793a983a073a341a490a9839873))).map Grid.toRows)
private def box27686_27_gram238_run64 : Option (Grid 12) := box27686_27_gram238_run64Rows.map Grid.ofRows
private theorem box27686_27_gram238_run64_eq : (box27686_27_gram238_run32.bind (run row27686Orientation.signs 11 0x40a980a790a4a0948793a983a073a341a490a9839873)) = box27686_27_gram238_run64 := by decide +kernel

private theorem box27686_27_gram238_run : box27686_27_gram237_left.bind (run row27686Orientation.signs 75 0x40a980a790a4a0948793a983a073a341a490a9839873a0739073a341a490a9409840974084a797a387a387938493a983a0739073a341a490984097a38493a983a0738073a341a490984087938493a98380738471984084a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073987087938073987087a3a0738073a341a94087a3a471a051a341) = box27686_27_gram238_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x40a980a790a4a0948793a983a073a341a490a9839873a0739073a341a490a9409840974084a797a387a387938493a983a0739073a341a490984097a38493a983a0738073a341a490984087938493a98380738471984084a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073987087938073987087a3a0738073a341a94087a3a471a051a341 box27686_27_gram238_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x40a980a790a4a0948793a983a073a341a490a9839873a0739073a341a490a9409840974084a797a387a387938493a983a0739073a341a490984097a38493a983a0738073a341a490984087938493a983807384719840 box27686_27_gram238_run32_eq (box27686_27_gram238_run64_eq))

private def box27686_27_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram238_run64 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram238_left : Option (Grid 12) := box27686_27_gram238_leftRows.map Grid.ofRows
private theorem box27686_27_gram238_left_eq : splitChild? row27686Orientation.signs box27686_27_gram238_run64 0 0 1 7 (-129066113939666) false = box27686_27_gram238_left := by decide +kernel

private def box27686_27_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram238_run64 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram238_right : Option (Grid 12) := box27686_27_gram238_rightRows.map Grid.ofRows
private theorem box27686_27_gram238_right_eq : splitChild? row27686Orientation.signs box27686_27_gram238_run64 0 0 1 7 (-129066113939666) true = box27686_27_gram238_right := by decide +kernel

private def box27686_27_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram238_left.bind (run row27686Orientation.signs 2 0xa741a490))).map Grid.toRows)
private def box27686_27_gram239_run0 : Option (Grid 12) := box27686_27_gram239_run0Rows.map Grid.ofRows
private theorem box27686_27_gram239_run0_eq : (box27686_27_gram238_left.bind (run row27686Orientation.signs 2 0xa741a490)) = box27686_27_gram239_run0 := by decide +kernel

private theorem box27686_27_gram239_run : box27686_27_gram238_left.bind (run row27686Orientation.signs 2 0xa741a490) = box27686_27_gram239_run0 :=
  box27686_27_gram239_run0_eq

def box27686_27_gram239 : Tree 12 := .close 2 0xa741a490
private theorem box27686_27_gram239_checked : box27686_27_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram238_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram239_run (by decide +kernel)

private def box27686_27_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram238_right.bind (run row27686Orientation.signs 7 0xa083a073a3417031a490a3704310))).map Grid.toRows)
private def box27686_27_gram240_run0 : Option (Grid 12) := box27686_27_gram240_run0Rows.map Grid.ofRows
private theorem box27686_27_gram240_run0_eq : (box27686_27_gram238_right.bind (run row27686Orientation.signs 7 0xa083a073a3417031a490a3704310)) = box27686_27_gram240_run0 := by decide +kernel

private theorem box27686_27_gram240_run : box27686_27_gram238_right.bind (run row27686Orientation.signs 7 0xa083a073a3417031a490a3704310) = box27686_27_gram240_run0 :=
  box27686_27_gram240_run0_eq

def box27686_27_gram240 : Tree 12 := .close 7 0xa083a073a3417031a490a3704310
private theorem box27686_27_gram240_checked : box27686_27_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram238_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram240_run (by decide +kernel)

def box27686_27_gram238 : Tree 12 := .split 75 0x40a980a790a4a0948793a983a073a341a490a9839873a0739073a341a490a9409840974084a797a387a387938493a983a0739073a341a490984097a38493a983a0738073a341a490984087938493a98380738471984084a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073987087938073987087a3a0738073a341a94087a3a471a051a341 1 7 (-129066113939666) box27686_27_gram239 box27686_27_gram240
private theorem box27686_27_gram238_checked : box27686_27_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram237_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram238_run box27686_27_gram238_left_eq box27686_27_gram238_right_eq box27686_27_gram239_checked box27686_27_gram240_checked

private def box27686_27_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram237_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_27_gram241_run0 : Option (Grid 12) := box27686_27_gram241_run0Rows.map Grid.ofRows
private theorem box27686_27_gram241_run0_eq : (box27686_27_gram237_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_27_gram241_run0 := by decide +kernel

private theorem box27686_27_gram241_run : box27686_27_gram237_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_27_gram241_run0 :=
  box27686_27_gram241_run0_eq

private def box27686_27_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram241_run0 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram241_left : Option (Grid 12) := box27686_27_gram241_leftRows.map Grid.ofRows
private theorem box27686_27_gram241_left_eq : splitChild? row27686Orientation.signs box27686_27_gram241_run0 0 0 1 7 (-129066113939666) false = box27686_27_gram241_left := by decide +kernel

private def box27686_27_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram241_run0 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram241_right : Option (Grid 12) := box27686_27_gram241_rightRows.map Grid.ofRows
private theorem box27686_27_gram241_right_eq : splitChild? row27686Orientation.signs box27686_27_gram241_run0 0 0 1 7 (-129066113939666) true = box27686_27_gram241_right := by decide +kernel

private def box27686_27_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram241_left.bind (run row27686Orientation.signs 13 0xa094a9839073a34197409810a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_27_gram242_run0 : Option (Grid 12) := box27686_27_gram242_run0Rows.map Grid.ofRows
private theorem box27686_27_gram242_run0_eq : (box27686_27_gram241_left.bind (run row27686Orientation.signs 13 0xa094a9839073a34197409810a07380739143a471a37143717031)) = box27686_27_gram242_run0 := by decide +kernel

private theorem box27686_27_gram242_run : box27686_27_gram241_left.bind (run row27686Orientation.signs 13 0xa094a9839073a34197409810a07380739143a471a37143717031) = box27686_27_gram242_run0 :=
  box27686_27_gram242_run0_eq

def box27686_27_gram242 : Tree 12 := .close 13 0xa094a9839073a34197409810a07380739143a471a37143717031
private theorem box27686_27_gram242_checked : box27686_27_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram241_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram242_run (by decide +kernel)

private def box27686_27_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram241_right.bind (run row27686Orientation.signs 21 0xa094a0848493a9839873a073907380739840974084a787a3849380739871a34140319143a47143717031))).map Grid.toRows)
private def box27686_27_gram243_run0 : Option (Grid 12) := box27686_27_gram243_run0Rows.map Grid.ofRows
private theorem box27686_27_gram243_run0_eq : (box27686_27_gram241_right.bind (run row27686Orientation.signs 21 0xa094a0848493a9839873a073907380739840974084a787a3849380739871a34140319143a47143717031)) = box27686_27_gram243_run0 := by decide +kernel

private theorem box27686_27_gram243_run : box27686_27_gram241_right.bind (run row27686Orientation.signs 21 0xa094a0848493a9839873a073907380739840974084a787a3849380739871a34140319143a47143717031) = box27686_27_gram243_run0 :=
  box27686_27_gram243_run0_eq

def box27686_27_gram243 : Tree 12 := .close 21 0xa094a0848493a9839873a073907380739840974084a787a3849380739871a34140319143a47143717031
private theorem box27686_27_gram243_checked : box27686_27_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram241_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram243_run (by decide +kernel)

def box27686_27_gram241 : Tree 12 := .split 2 0x87a3a341 1 7 (-129066113939666) box27686_27_gram242 box27686_27_gram243
private theorem box27686_27_gram241_checked : box27686_27_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram237_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram241_run box27686_27_gram241_left_eq box27686_27_gram241_right_eq box27686_27_gram242_checked box27686_27_gram243_checked

def box27686_27_gram237 : Tree 12 := .split 8 0x90739740907397404031507343717031 1 10 (129890654105473) box27686_27_gram238 box27686_27_gram241
private theorem box27686_27_gram237_checked : box27686_27_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram236_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram237_run box27686_27_gram237_left_eq box27686_27_gram237_right_eq box27686_27_gram238_checked box27686_27_gram241_checked

private def box27686_27_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram236_right.bind (run row27686Orientation.signs 9 0x90738073974087a3a3414031507343717031))).map Grid.toRows)
private def box27686_27_gram244_run0 : Option (Grid 12) := box27686_27_gram244_run0Rows.map Grid.ofRows
private theorem box27686_27_gram244_run0_eq : (box27686_27_gram236_right.bind (run row27686Orientation.signs 9 0x90738073974087a3a3414031507343717031)) = box27686_27_gram244_run0 := by decide +kernel

private theorem box27686_27_gram244_run : box27686_27_gram236_right.bind (run row27686Orientation.signs 9 0x90738073974087a3a3414031507343717031) = box27686_27_gram244_run0 :=
  box27686_27_gram244_run0_eq

private def box27686_27_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram244_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram244_left : Option (Grid 12) := box27686_27_gram244_leftRows.map Grid.ofRows
private theorem box27686_27_gram244_left_eq : splitChild? row27686Orientation.signs box27686_27_gram244_run0 0 0 1 10 (129890654105473) false = box27686_27_gram244_left := by decide +kernel

private def box27686_27_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram244_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram244_right : Option (Grid 12) := box27686_27_gram244_rightRows.map Grid.ofRows
private theorem box27686_27_gram244_right_eq : splitChild? row27686Orientation.signs box27686_27_gram244_run0 0 0 1 10 (129890654105473) true = box27686_27_gram244_right := by decide +kernel

private def box27686_27_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram244_left.bind (run row27686Orientation.signs 12 0xa094a9839873a07387a38793a341987087a3a471a051a341))).map Grid.toRows)
private def box27686_27_gram245_run0 : Option (Grid 12) := box27686_27_gram245_run0Rows.map Grid.ofRows
private theorem box27686_27_gram245_run0_eq : (box27686_27_gram244_left.bind (run row27686Orientation.signs 12 0xa094a9839873a07387a38793a341987087a3a471a051a341)) = box27686_27_gram245_run0 := by decide +kernel

private theorem box27686_27_gram245_run : box27686_27_gram244_left.bind (run row27686Orientation.signs 12 0xa094a9839873a07387a38793a341987087a3a471a051a341) = box27686_27_gram245_run0 :=
  box27686_27_gram245_run0_eq

def box27686_27_gram245 : Tree 12 := .close 12 0xa094a9839873a07387a38793a341987087a3a471a051a341
private theorem box27686_27_gram245_checked : box27686_27_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram244_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram245_run (by decide +kernel)

private def box27686_27_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram244_right.bind (run row27686Orientation.signs 32 0x9174917397a191a4917497a3a9839173a341a490a94097a3a983a0739073a341a49097a3a9839873a073a34198a0a490a9838073a940984084a787a387938493a0738073a341987087a3a471a051a341))).map Grid.toRows)
private def box27686_27_gram246_run0 : Option (Grid 12) := box27686_27_gram246_run0Rows.map Grid.ofRows
private theorem box27686_27_gram246_run0_eq : (box27686_27_gram244_right.bind (run row27686Orientation.signs 32 0x9174917397a191a4917497a3a9839173a341a490a94097a3a983a0739073a341a49097a3a9839873a073a34198a0a490a9838073a940984084a787a387938493a0738073a341987087a3a471a051a341)) = box27686_27_gram246_run0 := by decide +kernel

private def box27686_27_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram246_run0.bind (run row27686Orientation.signs 8 0x9174917397a191a4917497a3a9839173))).map Grid.toRows)
private def box27686_27_gram246_run32 : Option (Grid 12) := box27686_27_gram246_run32Rows.map Grid.ofRows
private theorem box27686_27_gram246_run32_eq : (box27686_27_gram246_run0.bind (run row27686Orientation.signs 8 0x9174917397a191a4917497a3a9839173)) = box27686_27_gram246_run32 := by decide +kernel

private theorem box27686_27_gram246_run : box27686_27_gram244_right.bind (run row27686Orientation.signs 40 0x9174917397a191a4917497a3a9839173a341a490a94097a3a983a0739073a341a49097a3a9839873a073a34198a0a490a9838073a940984084a787a387938493a0738073a341987087a3a471a051a341) = box27686_27_gram246_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x9174917397a191a4917497a3a9839173a341a490a94097a3a983a0739073a341a49097a3a9839873a073a34198a0a490a9838073a940984084a787a387938493a0738073a341987087a3a471a051a341 box27686_27_gram246_run0_eq (box27686_27_gram246_run32_eq)

def box27686_27_gram246 : Tree 12 := .close 40 0x9174917397a191a4917497a3a9839173a341a490a94097a3a983a0739073a341a49097a3a9839873a073a34198a0a490a9838073a940984084a787a387938493a0738073a341987087a3a471a051a341
private theorem box27686_27_gram246_checked : box27686_27_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram244_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram246_run (by decide +kernel)

def box27686_27_gram244 : Tree 12 := .split 9 0x90738073974087a3a3414031507343717031 1 10 (129890654105473) box27686_27_gram245 box27686_27_gram246
private theorem box27686_27_gram244_checked : box27686_27_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram236_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram244_run box27686_27_gram244_left_eq box27686_27_gram244_right_eq box27686_27_gram245_checked box27686_27_gram246_checked

def box27686_27_gram236 : Tree 12 := .split 2 0xa4719741 3 7 (8754010218727) box27686_27_gram237 box27686_27_gram244
private theorem box27686_27_gram236_checked : box27686_27_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram228_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram236_run box27686_27_gram236_left_eq box27686_27_gram236_right_eq box27686_27_gram237_checked box27686_27_gram244_checked

def box27686_27_gram228 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139537192592443) box27686_27_gram229 box27686_27_gram236
theorem box27686_27_gram228_checked : box27686_27_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram227_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram228_run box27686_27_gram228_left_eq box27686_27_gram228_right_eq box27686_27_gram229_checked box27686_27_gram236_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
