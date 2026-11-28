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
private theorem box27686_28_gram565_run : box27686_28_gram564_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram564_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram564_left

private def box27686_28_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram564_left 0 0 1 7 (-100436670462334) false).map Grid.toRows)
private def box27686_28_gram565_left : Option (Grid 12) := box27686_28_gram565_leftRows.map Grid.ofRows
private theorem box27686_28_gram565_left_eq : splitChild? row27686Orientation.signs box27686_28_gram564_left 0 0 1 7 (-100436670462334) false = box27686_28_gram565_left := by decide +kernel

private def box27686_28_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram564_left 0 0 1 7 (-100436670462334) true).map Grid.toRows)
private def box27686_28_gram565_right : Option (Grid 12) := box27686_28_gram565_rightRows.map Grid.ofRows
private theorem box27686_28_gram565_right_eq : splitChild? row27686Orientation.signs box27686_28_gram564_left 0 0 1 7 (-100436670462334) true = box27686_28_gram565_right := by decide +kernel

private def box27686_28_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram565_left.bind (run row27686Orientation.signs 7 0x9741983170314031914343717341))).map Grid.toRows)
private def box27686_28_gram566_run0 : Option (Grid 12) := box27686_28_gram566_run0Rows.map Grid.ofRows
private theorem box27686_28_gram566_run0_eq : (box27686_28_gram565_left.bind (run row27686Orientation.signs 7 0x9741983170314031914343717341)) = box27686_28_gram566_run0 := by decide +kernel

private theorem box27686_28_gram566_run : box27686_28_gram565_left.bind (run row27686Orientation.signs 7 0x9741983170314031914343717341) = box27686_28_gram566_run0 :=
  box27686_28_gram566_run0_eq

private def box27686_28_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram566_run0 0 0 1 10 (128936418802527) false).map Grid.toRows)
private def box27686_28_gram566_left : Option (Grid 12) := box27686_28_gram566_leftRows.map Grid.ofRows
private theorem box27686_28_gram566_left_eq : splitChild? row27686Orientation.signs box27686_28_gram566_run0 0 0 1 10 (128936418802527) false = box27686_28_gram566_left := by decide +kernel

private def box27686_28_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram566_run0 0 0 1 10 (128936418802527) true).map Grid.toRows)
private def box27686_28_gram566_right : Option (Grid 12) := box27686_28_gram566_rightRows.map Grid.ofRows
private theorem box27686_28_gram566_right_eq : splitChild? row27686Orientation.signs box27686_28_gram566_run0 0 0 1 10 (128936418802527) true = box27686_28_gram566_right := by decide +kernel

private def box27686_28_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram566_left.bind (run row27686Orientation.signs 9 0x98408471974087a380a38493a341a041a471))).map Grid.toRows)
private def box27686_28_gram567_run0 : Option (Grid 12) := box27686_28_gram567_run0Rows.map Grid.ofRows
private theorem box27686_28_gram567_run0_eq : (box27686_28_gram566_left.bind (run row27686Orientation.signs 9 0x98408471974087a380a38493a341a041a471)) = box27686_28_gram567_run0 := by decide +kernel

private theorem box27686_28_gram567_run : box27686_28_gram566_left.bind (run row27686Orientation.signs 9 0x98408471974087a380a38493a341a041a471) = box27686_28_gram567_run0 :=
  box27686_28_gram567_run0_eq

private def box27686_28_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram567_run0 0 0 1 7 (-109699101743105) false).map Grid.toRows)
private def box27686_28_gram567_left : Option (Grid 12) := box27686_28_gram567_leftRows.map Grid.ofRows
private theorem box27686_28_gram567_left_eq : splitChild? row27686Orientation.signs box27686_28_gram567_run0 0 0 1 7 (-109699101743105) false = box27686_28_gram567_left := by decide +kernel

private def box27686_28_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram567_run0 0 0 1 7 (-109699101743105) true).map Grid.toRows)
private def box27686_28_gram567_right : Option (Grid 12) := box27686_28_gram567_rightRows.map Grid.ofRows
private theorem box27686_28_gram567_right_eq : splitChild? row27686Orientation.signs box27686_28_gram567_run0 0 0 1 7 (-109699101743105) true = box27686_28_gram567_right := by decide +kernel

private def box27686_28_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram567_left.bind (run row27686Orientation.signs 18 0xa094a08480a3a9839873807384718741a341a041403187a38493a073a471a37143717341))).map Grid.toRows)
private def box27686_28_gram568_run0 : Option (Grid 12) := box27686_28_gram568_run0Rows.map Grid.ofRows
private theorem box27686_28_gram568_run0_eq : (box27686_28_gram567_left.bind (run row27686Orientation.signs 18 0xa094a08480a3a9839873807384718741a341a041403187a38493a073a471a37143717341)) = box27686_28_gram568_run0 := by decide +kernel

private theorem box27686_28_gram568_run : box27686_28_gram567_left.bind (run row27686Orientation.signs 18 0xa094a08480a3a9839873807384718741a341a041403187a38493a073a471a37143717341) = box27686_28_gram568_run0 :=
  box27686_28_gram568_run0_eq

def box27686_28_gram568 : Tree 12 := .close 18 0xa094a08480a3a9839873807384718741a341a041403187a38493a073a471a37143717341
private theorem box27686_28_gram568_checked : box27686_28_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram567_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram568_run (by decide +kernel)

private def box27686_28_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram567_right.bind (run row27686Orientation.signs 31 0x85b995b8b59895a39873b57395738573857187419740b398b79497a387a38493a983b783987381735371a34187a3879375a1a471a3714371734197317031))).map Grid.toRows)
private def box27686_28_gram569_run0 : Option (Grid 12) := box27686_28_gram569_run0Rows.map Grid.ofRows
private theorem box27686_28_gram569_run0_eq : (box27686_28_gram567_right.bind (run row27686Orientation.signs 31 0x85b995b8b59895a39873b57395738573857187419740b398b79497a387a38493a983b783987381735371a34187a3879375a1a471a3714371734197317031)) = box27686_28_gram569_run0 := by decide +kernel

private theorem box27686_28_gram569_run : box27686_28_gram567_right.bind (run row27686Orientation.signs 31 0x85b995b8b59895a39873b57395738573857187419740b398b79497a387a38493a983b783987381735371a34187a3879375a1a471a3714371734197317031) = box27686_28_gram569_run0 :=
  box27686_28_gram569_run0_eq

def box27686_28_gram569 : Tree 12 := .close 31 0x85b995b8b59895a39873b57395738573857187419740b398b79497a387a38493a983b783987381735371a34187a3879375a1a471a3714371734197317031
private theorem box27686_28_gram569_checked : box27686_28_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram567_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram569_run (by decide +kernel)

def box27686_28_gram567 : Tree 12 := .split 9 0x98408471974087a380a38493a341a041a471 1 7 (-109699101743105) box27686_28_gram568 box27686_28_gram569
private theorem box27686_28_gram567_checked : box27686_28_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram566_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram567_run box27686_28_gram567_left_eq box27686_28_gram567_right_eq box27686_28_gram568_checked box27686_28_gram569_checked

private def box27686_28_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram566_right.bind (run row27686Orientation.signs 11 0x984084938471984087a380a384938091a341a041a471))).map Grid.toRows)
private def box27686_28_gram570_run0 : Option (Grid 12) := box27686_28_gram570_run0Rows.map Grid.ofRows
private theorem box27686_28_gram570_run0_eq : (box27686_28_gram566_right.bind (run row27686Orientation.signs 11 0x984084938471984087a380a384938091a341a041a471)) = box27686_28_gram570_run0 := by decide +kernel

private theorem box27686_28_gram570_run : box27686_28_gram566_right.bind (run row27686Orientation.signs 11 0x984084938471984087a380a384938091a341a041a471) = box27686_28_gram570_run0 :=
  box27686_28_gram570_run0_eq

private def box27686_28_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram570_run0 0 0 1 7 (-109699101743105) false).map Grid.toRows)
private def box27686_28_gram570_left : Option (Grid 12) := box27686_28_gram570_leftRows.map Grid.ofRows
private theorem box27686_28_gram570_left_eq : splitChild? row27686Orientation.signs box27686_28_gram570_run0 0 0 1 7 (-109699101743105) false = box27686_28_gram570_left := by decide +kernel

private def box27686_28_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram570_run0 0 0 1 7 (-109699101743105) true).map Grid.toRows)
private def box27686_28_gram570_right : Option (Grid 12) := box27686_28_gram570_rightRows.map Grid.ofRows
private theorem box27686_28_gram570_right_eq : splitChild? row27686Orientation.signs box27686_28_gram570_run0 0 0 1 7 (-109699101743105) true = box27686_28_gram570_right := by decide +kernel

private def box27686_28_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram570_left.bind (run row27686Orientation.signs 32 0x758385b995b8b59885a487a384939873b57395738573a341a490a9409740b3a9b398b79497a387a390a38793a983b7839873857153718741a341a0414031a9409840974087a38493a983a07375a154a1a471a371437173417031))).map Grid.toRows)
private def box27686_28_gram571_run0 : Option (Grid 12) := box27686_28_gram571_run0Rows.map Grid.ofRows
private theorem box27686_28_gram571_run0_eq : (box27686_28_gram570_left.bind (run row27686Orientation.signs 32 0x758385b995b8b59885a487a384939873b57395738573a341a490a9409740b3a9b398b79497a387a390a38793a983b7839873857153718741a341a0414031a9409840974087a38493a983a07375a154a1a471a371437173417031)) = box27686_28_gram571_run0 := by decide +kernel

private def box27686_28_gram571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram571_run0.bind (run row27686Orientation.signs 13 0x758385b995b8b59885a487a384939873b57395738573a341a490))).map Grid.toRows)
private def box27686_28_gram571_run32 : Option (Grid 12) := box27686_28_gram571_run32Rows.map Grid.ofRows
private theorem box27686_28_gram571_run32_eq : (box27686_28_gram571_run0.bind (run row27686Orientation.signs 13 0x758385b995b8b59885a487a384939873b57395738573a341a490)) = box27686_28_gram571_run32 := by decide +kernel

private theorem box27686_28_gram571_run : box27686_28_gram570_left.bind (run row27686Orientation.signs 45 0x758385b995b8b59885a487a384939873b57395738573a341a490a9409740b3a9b398b79497a387a390a38793a983b7839873857153718741a341a0414031a9409840974087a38493a983a07375a154a1a471a371437173417031) = box27686_28_gram571_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x758385b995b8b59885a487a384939873b57395738573a341a490a9409740b3a9b398b79497a387a390a38793a983b7839873857153718741a341a0414031a9409840974087a38493a983a07375a154a1a471a371437173417031 box27686_28_gram571_run0_eq (box27686_28_gram571_run32_eq)

def box27686_28_gram571 : Tree 12 := .close 45 0x758385b995b8b59885a487a384939873b57395738573a341a490a9409740b3a9b398b79497a387a390a38793a983b7839873857153718741a341a0414031a9409840974087a38493a983a07375a154a1a471a371437173417031
private theorem box27686_28_gram571_checked : box27686_28_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram570_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram571_run (by decide +kernel)

private def box27686_28_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram570_right.bind (run row27686Orientation.signs 32 0x743143b9b375b793b7a8b375b793b352ba90a9b8b7a8b265b065b573b792ba90b7a8b265b065b573b792ba81b198b265b193b57381736052b398b79492a38793b783b0839873a27392735273917350419731503192a03270a94097409140b39887a390a38793a9839873a27354715371a341a041973170314031a9409740914087a3a983a07375a1a471a371437173417031))).map Grid.toRows)
private def box27686_28_gram572_run0 : Option (Grid 12) := box27686_28_gram572_run0Rows.map Grid.ofRows
private theorem box27686_28_gram572_run0_eq : (box27686_28_gram570_right.bind (run row27686Orientation.signs 32 0x743143b9b375b793b7a8b375b793b352ba90a9b8b7a8b265b065b573b792ba90b7a8b265b065b573b792ba81b198b265b193b57381736052b398b79492a38793b783b0839873a27392735273917350419731503192a03270a94097409140b39887a390a38793a9839873a27354715371a341a041973170314031a9409740914087a3a983a07375a1a471a371437173417031)) = box27686_28_gram572_run0 := by decide +kernel

private def box27686_28_gram572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram572_run0.bind (run row27686Orientation.signs 32 0x743143b9b375b793b7a8b375b793b352ba90a9b8b7a8b265b065b573b792ba90b7a8b265b065b573b792ba81b198b265b193b57381736052b398b79492a38793b783b0839873a27392735273917350419731))).map Grid.toRows)
private def box27686_28_gram572_run32 : Option (Grid 12) := box27686_28_gram572_run32Rows.map Grid.ofRows
private theorem box27686_28_gram572_run32_eq : (box27686_28_gram572_run0.bind (run row27686Orientation.signs 32 0x743143b9b375b793b7a8b375b793b352ba90a9b8b7a8b265b065b573b792ba90b7a8b265b065b573b792ba81b198b265b193b57381736052b398b79492a38793b783b0839873a27392735273917350419731)) = box27686_28_gram572_run32 := by decide +kernel

private def box27686_28_gram572_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram572_run32.bind (run row27686Orientation.signs 9 0x743143b9b375b793b7a8b375b793b352ba90))).map Grid.toRows)
private def box27686_28_gram572_run64 : Option (Grid 12) := box27686_28_gram572_run64Rows.map Grid.ofRows
private theorem box27686_28_gram572_run64_eq : (box27686_28_gram572_run32.bind (run row27686Orientation.signs 9 0x743143b9b375b793b7a8b375b793b352ba90)) = box27686_28_gram572_run64 := by decide +kernel

private theorem box27686_28_gram572_run : box27686_28_gram570_right.bind (run row27686Orientation.signs 73 0x743143b9b375b793b7a8b375b793b352ba90a9b8b7a8b265b065b573b792ba90b7a8b265b065b573b792ba81b198b265b193b57381736052b398b79492a38793b783b0839873a27392735273917350419731503192a03270a94097409140b39887a390a38793a9839873a27354715371a341a041973170314031a9409740914087a3a983a07375a1a471a371437173417031) = box27686_28_gram572_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x743143b9b375b793b7a8b375b793b352ba90a9b8b7a8b265b065b573b792ba90b7a8b265b065b573b792ba81b198b265b193b57381736052b398b79492a38793b783b0839873a27392735273917350419731503192a03270a94097409140b39887a390a38793a9839873a27354715371a341a041973170314031a9409740914087a3a983a07375a1a471a371437173417031 box27686_28_gram572_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x743143b9b375b793b7a8b375b793b352ba90a9b8b7a8b265b065b573b792ba90b7a8b265b065b573b792ba81b198b265b193b57381736052b398b79492a38793b783b0839873a27392735273917350419731 box27686_28_gram572_run32_eq (box27686_28_gram572_run64_eq))

def box27686_28_gram572 : Tree 12 := .close 73 0x743143b9b375b793b7a8b375b793b352ba90a9b8b7a8b265b065b573b792ba90b7a8b265b065b573b792ba81b198b265b193b57381736052b398b79492a38793b783b0839873a27392735273917350419731503192a03270a94097409140b39887a390a38793a9839873a27354715371a341a041973170314031a9409740914087a3a983a07375a1a471a371437173417031
private theorem box27686_28_gram572_checked : box27686_28_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram570_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram572_run (by decide +kernel)

def box27686_28_gram570 : Tree 12 := .split 11 0x984084938471984087a380a384938091a341a041a471 1 7 (-109699101743105) box27686_28_gram571 box27686_28_gram572
private theorem box27686_28_gram570_checked : box27686_28_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram566_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram570_run box27686_28_gram570_left_eq box27686_28_gram570_right_eq box27686_28_gram571_checked box27686_28_gram572_checked

def box27686_28_gram566 : Tree 12 := .split 7 0x9741983170314031914343717341 1 10 (128936418802527) box27686_28_gram567 box27686_28_gram570
private theorem box27686_28_gram566_checked : box27686_28_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram565_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram566_run box27686_28_gram566_left_eq box27686_28_gram566_right_eq box27686_28_gram567_checked box27686_28_gram570_checked

private def box27686_28_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram565_right.bind (run row27686Orientation.signs 6 0x983150314031914353714371))).map Grid.toRows)
private def box27686_28_gram573_run0 : Option (Grid 12) := box27686_28_gram573_run0Rows.map Grid.ofRows
private theorem box27686_28_gram573_run0_eq : (box27686_28_gram565_right.bind (run row27686Orientation.signs 6 0x983150314031914353714371)) = box27686_28_gram573_run0 := by decide +kernel

private theorem box27686_28_gram573_run : box27686_28_gram565_right.bind (run row27686Orientation.signs 6 0x983150314031914353714371) = box27686_28_gram573_run0 :=
  box27686_28_gram573_run0_eq

private def box27686_28_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram573_run0 0 0 1 10 (128936418802527) false).map Grid.toRows)
private def box27686_28_gram573_left : Option (Grid 12) := box27686_28_gram573_leftRows.map Grid.ofRows
private theorem box27686_28_gram573_left_eq : splitChild? row27686Orientation.signs box27686_28_gram573_run0 0 0 1 10 (128936418802527) false = box27686_28_gram573_left := by decide +kernel

private def box27686_28_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram573_run0 0 0 1 10 (128936418802527) true).map Grid.toRows)
private def box27686_28_gram573_right : Option (Grid 12) := box27686_28_gram573_rightRows.map Grid.ofRows
private theorem box27686_28_gram573_right_eq : splitChild? row27686Orientation.signs box27686_28_gram573_run0 0 0 1 10 (128936418802527) true = box27686_28_gram573_right := by decide +kernel

private def box27686_28_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram573_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_28_gram574_run0 : Option (Grid 12) := box27686_28_gram574_run0Rows.map Grid.ofRows
private theorem box27686_28_gram574_run0_eq : (box27686_28_gram573_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_28_gram574_run0 := by decide +kernel

private theorem box27686_28_gram574_run : box27686_28_gram573_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_28_gram574_run0 :=
  box27686_28_gram574_run0_eq

private def box27686_28_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram574_run0 0 0 3 7 (-35888887411480) false).map Grid.toRows)
private def box27686_28_gram574_left : Option (Grid 12) := box27686_28_gram574_leftRows.map Grid.ofRows
private theorem box27686_28_gram574_left_eq : splitChild? row27686Orientation.signs box27686_28_gram574_run0 0 0 3 7 (-35888887411480) false = box27686_28_gram574_left := by decide +kernel

private def box27686_28_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram574_run0 0 0 3 7 (-35888887411480) true).map Grid.toRows)
private def box27686_28_gram574_right : Option (Grid 12) := box27686_28_gram574_rightRows.map Grid.ofRows
private theorem box27686_28_gram574_right_eq : splitChild? row27686Orientation.signs box27686_28_gram574_run0 0 0 3 7 (-35888887411480) true = box27686_28_gram574_right := by decide +kernel

private def box27686_28_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram574_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_28_gram575_run0 : Option (Grid 12) := box27686_28_gram575_run0Rows.map Grid.ofRows
private theorem box27686_28_gram575_run0_eq : (box27686_28_gram574_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_28_gram575_run0 := by decide +kernel

private theorem box27686_28_gram575_run : box27686_28_gram574_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_28_gram575_run0 :=
  box27686_28_gram575_run0_eq

def box27686_28_gram575 : Tree 12 := .close 2 0x31744371
private theorem box27686_28_gram575_checked : box27686_28_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram574_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram575_run (by decide +kernel)

private def box27686_28_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram574_right.bind (run row27686Orientation.signs 5 0x8493327087a3a3717031))).map Grid.toRows)
private def box27686_28_gram576_run0 : Option (Grid 12) := box27686_28_gram576_run0Rows.map Grid.ofRows
private theorem box27686_28_gram576_run0_eq : (box27686_28_gram574_right.bind (run row27686Orientation.signs 5 0x8493327087a3a3717031)) = box27686_28_gram576_run0 := by decide +kernel

private theorem box27686_28_gram576_run : box27686_28_gram574_right.bind (run row27686Orientation.signs 5 0x8493327087a3a3717031) = box27686_28_gram576_run0 :=
  box27686_28_gram576_run0_eq

private def box27686_28_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram576_run0 0 0 1 7 (-91174239181563) false).map Grid.toRows)
private def box27686_28_gram576_left : Option (Grid 12) := box27686_28_gram576_leftRows.map Grid.ofRows
private theorem box27686_28_gram576_left_eq : splitChild? row27686Orientation.signs box27686_28_gram576_run0 0 0 1 7 (-91174239181563) false = box27686_28_gram576_left := by decide +kernel

private def box27686_28_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram576_run0 0 0 1 7 (-91174239181563) true).map Grid.toRows)
private def box27686_28_gram576_right : Option (Grid 12) := box27686_28_gram576_rightRows.map Grid.ofRows
private theorem box27686_28_gram576_right_eq : splitChild? row27686Orientation.signs box27686_28_gram576_run0 0 0 1 7 (-91174239181563) true = box27686_28_gram576_right := by decide +kernel

private def box27686_28_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram576_left.bind (run row27686Orientation.signs 32 0xb3a8ba95b375b794b573b76397537653b3526352763263b9b7a8b3a895b6529696a5b26596a3b573b792b35296a16371ba9095b6a675b265b065b083b573763296a1b39861a5b79492a3b783987395739173a65363526052504197315031a94097409140a6206320b39887a380a38793a9839873a2739273527390436052987154715371a341a041504140313270974087a35273a073904375a154a1a471a371437197417031))).map Grid.toRows)
private def box27686_28_gram577_run0 : Option (Grid 12) := box27686_28_gram577_run0Rows.map Grid.ofRows
private theorem box27686_28_gram577_run0_eq : (box27686_28_gram576_left.bind (run row27686Orientation.signs 32 0xb3a8ba95b375b794b573b76397537653b3526352763263b9b7a8b3a895b6529696a5b26596a3b573b792b35296a16371ba9095b6a675b265b065b083b573763296a1b39861a5b79492a3b783987395739173a65363526052504197315031a94097409140a6206320b39887a380a38793a9839873a2739273527390436052987154715371a341a041504140313270974087a35273a073904375a154a1a471a371437197417031)) = box27686_28_gram577_run0 := by decide +kernel

private def box27686_28_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram577_run0.bind (run row27686Orientation.signs 32 0xb3a8ba95b375b794b573b76397537653b3526352763263b9b7a8b3a895b6529696a5b26596a3b573b792b35296a16371ba9095b6a675b265b065b083b573763296a1b39861a5b79492a3b783987395739173a65363526052504197315031a94097409140a620))).map Grid.toRows)
private def box27686_28_gram577_run32 : Option (Grid 12) := box27686_28_gram577_run32Rows.map Grid.ofRows
private theorem box27686_28_gram577_run32_eq : (box27686_28_gram577_run0.bind (run row27686Orientation.signs 32 0xb3a8ba95b375b794b573b76397537653b3526352763263b9b7a8b3a895b6529696a5b26596a3b573b792b35296a16371ba9095b6a675b265b065b083b573763296a1b39861a5b79492a3b783987395739173a65363526052504197315031a94097409140a620)) = box27686_28_gram577_run32 := by decide +kernel

private def box27686_28_gram577_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram577_run32.bind (run row27686Orientation.signs 19 0xb3a8ba95b375b794b573b76397537653b3526352763263b9b7a8b3a895b6529696a5b26596a3))).map Grid.toRows)
private def box27686_28_gram577_run64 : Option (Grid 12) := box27686_28_gram577_run64Rows.map Grid.ofRows
private theorem box27686_28_gram577_run64_eq : (box27686_28_gram577_run32.bind (run row27686Orientation.signs 19 0xb3a8ba95b375b794b573b76397537653b3526352763263b9b7a8b3a895b6529696a5b26596a3)) = box27686_28_gram577_run64 := by decide +kernel

private theorem box27686_28_gram577_run : box27686_28_gram576_left.bind (run row27686Orientation.signs 83 0xb3a8ba95b375b794b573b76397537653b3526352763263b9b7a8b3a895b6529696a5b26596a3b573b792b35296a16371ba9095b6a675b265b065b083b573763296a1b39861a5b79492a3b783987395739173a65363526052504197315031a94097409140a6206320b39887a380a38793a9839873a2739273527390436052987154715371a341a041504140313270974087a35273a073904375a154a1a471a371437197417031) = box27686_28_gram577_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb3a8ba95b375b794b573b76397537653b3526352763263b9b7a8b3a895b6529696a5b26596a3b573b792b35296a16371ba9095b6a675b265b065b083b573763296a1b39861a5b79492a3b783987395739173a65363526052504197315031a94097409140a6206320b39887a380a38793a9839873a2739273527390436052987154715371a341a041504140313270974087a35273a073904375a154a1a471a371437197417031 box27686_28_gram577_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb3a8ba95b375b794b573b76397537653b3526352763263b9b7a8b3a895b6529696a5b26596a3b573b792b35296a16371ba9095b6a675b265b065b083b573763296a1b39861a5b79492a3b783987395739173a65363526052504197315031a94097409140a620 box27686_28_gram577_run32_eq (box27686_28_gram577_run64_eq))

def box27686_28_gram577 : Tree 12 := .close 83 0xb3a8ba95b375b794b573b76397537653b3526352763263b9b7a8b3a895b6529696a5b26596a3b573b792b35296a16371ba9095b6a675b265b065b083b573763296a1b39861a5b79492a3b783987395739173a65363526052504197315031a94097409140a6206320b39887a380a38793a9839873a2739273527390436052987154715371a341a041504140313270974087a35273a073904375a154a1a471a371437197417031
private theorem box27686_28_gram577_checked : box27686_28_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram576_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram577_run (by decide +kernel)

private def box27686_28_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram576_right.bind (run row27686Orientation.signs 32 0x61a52173a653635221303210a675527321732130321021732130321021733210a940974021306320321092732173904360525371973140313270984080a38493a9835273a073807398539543914375a154a18571a4718471a371537143717031))).map Grid.toRows)
private def box27686_28_gram578_run0 : Option (Grid 12) := box27686_28_gram578_run0Rows.map Grid.ofRows
private theorem box27686_28_gram578_run0_eq : (box27686_28_gram576_right.bind (run row27686Orientation.signs 32 0x61a52173a653635221303210a675527321732130321021732130321021733210a940974021306320321092732173904360525371973140313270984080a38493a9835273a073807398539543914375a154a18571a4718471a371537143717031)) = box27686_28_gram578_run0 := by decide +kernel

private def box27686_28_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram578_run0.bind (run row27686Orientation.signs 16 0x61a52173a653635221303210a675527321732130321021732130321021733210))).map Grid.toRows)
private def box27686_28_gram578_run32 : Option (Grid 12) := box27686_28_gram578_run32Rows.map Grid.ofRows
private theorem box27686_28_gram578_run32_eq : (box27686_28_gram578_run0.bind (run row27686Orientation.signs 16 0x61a52173a653635221303210a675527321732130321021732130321021733210)) = box27686_28_gram578_run32 := by decide +kernel

private theorem box27686_28_gram578_run : box27686_28_gram576_right.bind (run row27686Orientation.signs 48 0x61a52173a653635221303210a675527321732130321021732130321021733210a940974021306320321092732173904360525371973140313270984080a38493a9835273a073807398539543914375a154a18571a4718471a371537143717031) = box27686_28_gram578_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x61a52173a653635221303210a675527321732130321021732130321021733210a940974021306320321092732173904360525371973140313270984080a38493a9835273a073807398539543914375a154a18571a4718471a371537143717031 box27686_28_gram578_run0_eq (box27686_28_gram578_run32_eq)

private def box27686_28_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram578_run32 0 0 1 10 (123948975913200) false).map Grid.toRows)
private def box27686_28_gram578_left : Option (Grid 12) := box27686_28_gram578_leftRows.map Grid.ofRows
private theorem box27686_28_gram578_left_eq : splitChild? row27686Orientation.signs box27686_28_gram578_run32 0 0 1 10 (123948975913200) false = box27686_28_gram578_left := by decide +kernel

private def box27686_28_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram578_run32 0 0 1 10 (123948975913200) true).map Grid.toRows)
private def box27686_28_gram578_right : Option (Grid 12) := box27686_28_gram578_rightRows.map Grid.ofRows
private theorem box27686_28_gram578_right_eq : splitChild? row27686Orientation.signs box27686_28_gram578_run32 0 0 1 10 (123948975913200) true = box27686_28_gram578_right := by decide +kernel

private def box27686_28_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram578_left.bind (run row27686Orientation.signs 32 0x9265957497539562965295719140529696a392a390a3a98398739573a2735273a6536352957163715371a3419731a94091403210a67587a35273763296a175a154a1a471a341a041))).map Grid.toRows)
private def box27686_28_gram579_run0 : Option (Grid 12) := box27686_28_gram579_run0Rows.map Grid.ofRows
private theorem box27686_28_gram579_run0_eq : (box27686_28_gram578_left.bind (run row27686Orientation.signs 32 0x9265957497539562965295719140529696a392a390a3a98398739573a2735273a6536352957163715371a3419731a94091403210a67587a35273763296a175a154a1a471a341a041)) = box27686_28_gram579_run0 := by decide +kernel

private def box27686_28_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram579_run0.bind (run row27686Orientation.signs 4 0x9265957497539562))).map Grid.toRows)
private def box27686_28_gram579_run32 : Option (Grid 12) := box27686_28_gram579_run32Rows.map Grid.ofRows
private theorem box27686_28_gram579_run32_eq : (box27686_28_gram579_run0.bind (run row27686Orientation.signs 4 0x9265957497539562)) = box27686_28_gram579_run32 := by decide +kernel

private theorem box27686_28_gram579_run : box27686_28_gram578_left.bind (run row27686Orientation.signs 36 0x9265957497539562965295719140529696a392a390a3a98398739573a2735273a6536352957163715371a3419731a94091403210a67587a35273763296a175a154a1a471a341a041) = box27686_28_gram579_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x9265957497539562965295719140529696a392a390a3a98398739573a2735273a6536352957163715371a3419731a94091403210a67587a35273763296a175a154a1a471a341a041 box27686_28_gram579_run0_eq (box27686_28_gram579_run32_eq)

def box27686_28_gram579 : Tree 12 := .close 36 0x9265957497539562965295719140529696a392a390a3a98398739573a2735273a6536352957163715371a3419731a94091403210a67587a35273763296a175a154a1a471a341a041
private theorem box27686_28_gram579_checked : box27686_28_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram578_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram579_run (by decide +kernel)

private def box27686_28_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram578_right.bind (run row27686Orientation.signs 32 0x9265957492a35273a95397539562965232a05296957496a392a3a98398739573a2735273a653635263715371a341a0419731a94091403210a67587a390a3a98352732173763287a196a175a154a1a471a371a341a04121303210))).map Grid.toRows)
private def box27686_28_gram580_run0 : Option (Grid 12) := box27686_28_gram580_run0Rows.map Grid.ofRows
private theorem box27686_28_gram580_run0_eq : (box27686_28_gram578_right.bind (run row27686Orientation.signs 32 0x9265957492a35273a95397539562965232a05296957496a392a3a98398739573a2735273a653635263715371a341a0419731a94091403210a67587a390a3a98352732173763287a196a175a154a1a471a371a341a04121303210)) = box27686_28_gram580_run0 := by decide +kernel

private def box27686_28_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram580_run0.bind (run row27686Orientation.signs 13 0x9265957492a35273a95397539562965232a05296957496a392a3))).map Grid.toRows)
private def box27686_28_gram580_run32 : Option (Grid 12) := box27686_28_gram580_run32Rows.map Grid.ofRows
private theorem box27686_28_gram580_run32_eq : (box27686_28_gram580_run0.bind (run row27686Orientation.signs 13 0x9265957492a35273a95397539562965232a05296957496a392a3)) = box27686_28_gram580_run32 := by decide +kernel

private theorem box27686_28_gram580_run : box27686_28_gram578_right.bind (run row27686Orientation.signs 45 0x9265957492a35273a95397539562965232a05296957496a392a3a98398739573a2735273a653635263715371a341a0419731a94091403210a67587a390a3a98352732173763287a196a175a154a1a471a371a341a04121303210) = box27686_28_gram580_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x9265957492a35273a95397539562965232a05296957496a392a3a98398739573a2735273a653635263715371a341a0419731a94091403210a67587a390a3a98352732173763287a196a175a154a1a471a371a341a04121303210 box27686_28_gram580_run0_eq (box27686_28_gram580_run32_eq)

def box27686_28_gram580 : Tree 12 := .close 45 0x9265957492a35273a95397539562965232a05296957496a392a3a98398739573a2735273a653635263715371a341a0419731a94091403210a67587a390a3a98352732173763287a196a175a154a1a471a371a341a04121303210
private theorem box27686_28_gram580_checked : box27686_28_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram578_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram580_run (by decide +kernel)

def box27686_28_gram578 : Tree 12 := .split 48 0x61a52173a653635221303210a675527321732130321021732130321021733210a940974021306320321092732173904360525371973140313270984080a38493a9835273a073807398539543914375a154a18571a4718471a371537143717031 1 10 (123948975913200) box27686_28_gram579 box27686_28_gram580
private theorem box27686_28_gram578_checked : box27686_28_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram576_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram578_run box27686_28_gram578_left_eq box27686_28_gram578_right_eq box27686_28_gram579_checked box27686_28_gram580_checked

def box27686_28_gram576 : Tree 12 := .split 5 0x8493327087a3a3717031 1 7 (-91174239181563) box27686_28_gram577 box27686_28_gram578
private theorem box27686_28_gram576_checked : box27686_28_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram574_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram576_run box27686_28_gram576_left_eq box27686_28_gram576_right_eq box27686_28_gram577_checked box27686_28_gram578_checked

def box27686_28_gram574 : Tree 12 := .split 2 0xa041a471 3 7 (-35888887411480) box27686_28_gram575 box27686_28_gram576
private theorem box27686_28_gram574_checked : box27686_28_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram573_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram574_run box27686_28_gram574_left_eq box27686_28_gram574_right_eq box27686_28_gram575_checked box27686_28_gram576_checked

private def box27686_28_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram573_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_28_gram581_run0 : Option (Grid 12) := box27686_28_gram581_run0Rows.map Grid.ofRows
private theorem box27686_28_gram581_run0_eq : (box27686_28_gram573_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_28_gram581_run0 := by decide +kernel

private theorem box27686_28_gram581_run : box27686_28_gram573_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_28_gram581_run0 :=
  box27686_28_gram581_run0_eq

private def box27686_28_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram581_run0 0 0 3 7 (-35888887411480) false).map Grid.toRows)
private def box27686_28_gram581_left : Option (Grid 12) := box27686_28_gram581_leftRows.map Grid.ofRows
private theorem box27686_28_gram581_left_eq : splitChild? row27686Orientation.signs box27686_28_gram581_run0 0 0 3 7 (-35888887411480) false = box27686_28_gram581_left := by decide +kernel

private def box27686_28_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram581_run0 0 0 3 7 (-35888887411480) true).map Grid.toRows)
private def box27686_28_gram581_right : Option (Grid 12) := box27686_28_gram581_rightRows.map Grid.ofRows
private theorem box27686_28_gram581_right_eq : splitChild? row27686Orientation.signs box27686_28_gram581_run0 0 0 3 7 (-35888887411480) true = box27686_28_gram581_right := by decide +kernel

private def box27686_28_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram581_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_28_gram582_run0 : Option (Grid 12) := box27686_28_gram582_run0Rows.map Grid.ofRows
private theorem box27686_28_gram582_run0_eq : (box27686_28_gram581_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_28_gram582_run0 := by decide +kernel

private theorem box27686_28_gram582_run : box27686_28_gram581_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_28_gram582_run0 :=
  box27686_28_gram582_run0_eq

def box27686_28_gram582 : Tree 12 := .close 2 0x31744371
private theorem box27686_28_gram582_checked : box27686_28_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram581_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram582_run (by decide +kernel)

private def box27686_28_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram581_right.bind (run row27686Orientation.signs 7 0x849360525273327087a3a3717031))).map Grid.toRows)
private def box27686_28_gram583_run0 : Option (Grid 12) := box27686_28_gram583_run0Rows.map Grid.ofRows
private theorem box27686_28_gram583_run0_eq : (box27686_28_gram581_right.bind (run row27686Orientation.signs 7 0x849360525273327087a3a3717031)) = box27686_28_gram583_run0 := by decide +kernel

private theorem box27686_28_gram583_run : box27686_28_gram581_right.bind (run row27686Orientation.signs 7 0x849360525273327087a3a3717031) = box27686_28_gram583_run0 :=
  box27686_28_gram583_run0_eq

private def box27686_28_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram583_run0 0 0 1 7 (-91174239181563) false).map Grid.toRows)
private def box27686_28_gram583_left : Option (Grid 12) := box27686_28_gram583_leftRows.map Grid.ofRows
private theorem box27686_28_gram583_left_eq : splitChild? row27686Orientation.signs box27686_28_gram583_run0 0 0 1 7 (-91174239181563) false = box27686_28_gram583_left := by decide +kernel

private def box27686_28_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram583_run0 0 0 1 7 (-91174239181563) true).map Grid.toRows)
private def box27686_28_gram583_right : Option (Grid 12) := box27686_28_gram583_rightRows.map Grid.ofRows
private theorem box27686_28_gram583_right_eq : splitChild? row27686Orientation.signs box27686_28_gram583_run0 0 0 1 7 (-91174239181563) true = box27686_28_gram583_right := by decide +kernel

private def box27686_28_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram583_left.bind (run row27686Orientation.signs 32 0xb7837632b398b7948793987392739173a6536352973192a0a940974091406320a2739273527390436052a041503140313270984087a3a073807375a1a4718471a37163715371437197417031))).map Grid.toRows)
private def box27686_28_gram584_run0 : Option (Grid 12) := box27686_28_gram584_run0Rows.map Grid.ofRows
private theorem box27686_28_gram584_run0_eq : (box27686_28_gram583_left.bind (run row27686Orientation.signs 32 0xb7837632b398b7948793987392739173a6536352973192a0a940974091406320a2739273527390436052a041503140313270984087a3a073807375a1a4718471a37163715371437197417031)) = box27686_28_gram584_run0 := by decide +kernel

private def box27686_28_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram584_run0.bind (run row27686Orientation.signs 6 0xb7837632b398b79487939873))).map Grid.toRows)
private def box27686_28_gram584_run32 : Option (Grid 12) := box27686_28_gram584_run32Rows.map Grid.ofRows
private theorem box27686_28_gram584_run32_eq : (box27686_28_gram584_run0.bind (run row27686Orientation.signs 6 0xb7837632b398b79487939873)) = box27686_28_gram584_run32 := by decide +kernel

private theorem box27686_28_gram584_run : box27686_28_gram583_left.bind (run row27686Orientation.signs 38 0xb7837632b398b7948793987392739173a6536352973192a0a940974091406320a2739273527390436052a041503140313270984087a3a073807375a1a4718471a37163715371437197417031) = box27686_28_gram584_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb7837632b398b7948793987392739173a6536352973192a0a940974091406320a2739273527390436052a041503140313270984087a3a073807375a1a4718471a37163715371437197417031 box27686_28_gram584_run0_eq (box27686_28_gram584_run32_eq)

private def box27686_28_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram584_run32 0 0 1 10 (133923861691853) false).map Grid.toRows)
private def box27686_28_gram584_left : Option (Grid 12) := box27686_28_gram584_leftRows.map Grid.ofRows
private theorem box27686_28_gram584_left_eq : splitChild? row27686Orientation.signs box27686_28_gram584_run32 0 0 1 10 (133923861691853) false = box27686_28_gram584_left := by decide +kernel

private def box27686_28_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram584_run32 0 0 1 10 (133923861691853) true).map Grid.toRows)
private def box27686_28_gram584_right : Option (Grid 12) := box27686_28_gram584_rightRows.map Grid.ofRows
private theorem box27686_28_gram584_right_eq : splitChild? row27686Orientation.signs box27686_28_gram584_run32 0 0 1 10 (133923861691853) true = box27686_28_gram584_right := by decide +kernel

private def box27686_28_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram584_left.bind (run row27686Orientation.signs 29 0x926595749753965295b6529696a596a392a3a983b573a653b792635296a15371a34161a5a675b26592a3a983b5739573527375a154a1a471a341))).map Grid.toRows)
private def box27686_28_gram585_run0 : Option (Grid 12) := box27686_28_gram585_run0Rows.map Grid.ofRows
private theorem box27686_28_gram585_run0_eq : (box27686_28_gram584_left.bind (run row27686Orientation.signs 29 0x926595749753965295b6529696a596a392a3a983b573a653b792635296a15371a34161a5a675b26592a3a983b5739573527375a154a1a471a341)) = box27686_28_gram585_run0 := by decide +kernel

private theorem box27686_28_gram585_run : box27686_28_gram584_left.bind (run row27686Orientation.signs 29 0x926595749753965295b6529696a596a392a3a983b573a653b792635296a15371a34161a5a675b26592a3a983b5739573527375a154a1a471a341) = box27686_28_gram585_run0 :=
  box27686_28_gram585_run0_eq

def box27686_28_gram585 : Tree 12 := .close 29 0x926595749753965295b6529696a596a392a3a983b573a653b792635296a15371a34161a5a675b26592a3a983b5739573527375a154a1a471a341
private theorem box27686_28_gram585_checked : box27686_28_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram584_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram585_run (by decide +kernel)

private def box27686_28_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram584_right.bind (run row27686Orientation.signs 32 0x7693967376536352763263a9a9b8529663a5a695a67596a3763232a0ba90a940961095b6b065b083b5739573b7926352605296a15371a0415041a94061a5a675b26592a380a3b573527375a154a1a471a371a041))).map Grid.toRows)
private def box27686_28_gram586_run0 : Option (Grid 12) := box27686_28_gram586_run0Rows.map Grid.ofRows
private theorem box27686_28_gram586_run0_eq : (box27686_28_gram584_right.bind (run row27686Orientation.signs 32 0x7693967376536352763263a9a9b8529663a5a695a67596a3763232a0ba90a940961095b6b065b083b5739573b7926352605296a15371a0415041a94061a5a675b26592a380a3b573527375a154a1a471a371a041)) = box27686_28_gram586_run0 := by decide +kernel

private def box27686_28_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram586_run0.bind (run row27686Orientation.signs 10 0x7693967376536352763263a9a9b8529663a5a695))).map Grid.toRows)
private def box27686_28_gram586_run32 : Option (Grid 12) := box27686_28_gram586_run32Rows.map Grid.ofRows
private theorem box27686_28_gram586_run32_eq : (box27686_28_gram586_run0.bind (run row27686Orientation.signs 10 0x7693967376536352763263a9a9b8529663a5a695)) = box27686_28_gram586_run32 := by decide +kernel

private theorem box27686_28_gram586_run : box27686_28_gram584_right.bind (run row27686Orientation.signs 42 0x7693967376536352763263a9a9b8529663a5a695a67596a3763232a0ba90a940961095b6b065b083b5739573b7926352605296a15371a0415041a94061a5a675b26592a380a3b573527375a154a1a471a371a041) = box27686_28_gram586_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x7693967376536352763263a9a9b8529663a5a695a67596a3763232a0ba90a940961095b6b065b083b5739573b7926352605296a15371a0415041a94061a5a675b26592a380a3b573527375a154a1a471a371a041 box27686_28_gram586_run0_eq (box27686_28_gram586_run32_eq)

def box27686_28_gram586 : Tree 12 := .close 42 0x7693967376536352763263a9a9b8529663a5a695a67596a3763232a0ba90a940961095b6b065b083b5739573b7926352605296a15371a0415041a94061a5a675b26592a380a3b573527375a154a1a471a371a041
private theorem box27686_28_gram586_checked : box27686_28_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram584_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram586_run (by decide +kernel)

def box27686_28_gram584 : Tree 12 := .split 38 0xb7837632b398b7948793987392739173a6536352973192a0a940974091406320a2739273527390436052a041503140313270984087a3a073807375a1a4718471a37163715371437197417031 1 10 (133923861691853) box27686_28_gram585 box27686_28_gram586
private theorem box27686_28_gram584_checked : box27686_28_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram583_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram584_run box27686_28_gram584_left_eq box27686_28_gram584_right_eq box27686_28_gram585_checked box27686_28_gram586_checked

private def box27686_28_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram583_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a563a5a965a693a953a653956296526352321086b9529692a3967321737653635276323210529696a392a3a27352732173a6536352637121303210a675527321737632635221309610321061a59873957352732173a653635260529571973132a0a94097409140213032108573a2739273527321739043a0419731403132709840632087a3a07380739143904387a175a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_28_gram587_run0 : Option (Grid 12) := box27686_28_gram587_run0Rows.map Grid.ofRows
private theorem box27686_28_gram587_run0_eq : (box27686_28_gram583_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a563a5a965a693a953a653956296526352321086b9529692a3967321737653635276323210529696a392a3a27352732173a6536352637121303210a675527321737632635221309610321061a59873957352732173a653635260529571973132a0a94097409140213032108573a2739273527321739043a0419731403132709840632087a3a07380739143904387a175a1a4718471a371537143717031)) = box27686_28_gram587_run0 := by decide +kernel

private def box27686_28_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram587_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a563a5a965a693a953a653956296526352321086b9529692a3967321737653635276323210529696a392a3a27352732173a6536352637121303210a675527321737632635221309610321061a59873957352732173a653635260529571))).map Grid.toRows)
private def box27686_28_gram587_run32 : Option (Grid 12) := box27686_28_gram587_run32Rows.map Grid.ofRows
private theorem box27686_28_gram587_run32_eq : (box27686_28_gram587_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a563a5a965a693a953a653956296526352321086b9529692a3967321737653635276323210529696a392a3a27352732173a6536352637121303210a675527321737632635221309610321061a59873957352732173a653635260529571)) = box27686_28_gram587_run32 := by decide +kernel

private def box27686_28_gram587_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram587_run32.bind (run row27686Orientation.signs 19 0x63b8b39898b696a586a563a5a965a693a953a653956296526352321086b9529692a396732173))).map Grid.toRows)
private def box27686_28_gram587_run64 : Option (Grid 12) := box27686_28_gram587_run64Rows.map Grid.ofRows
private theorem box27686_28_gram587_run64_eq : (box27686_28_gram587_run32.bind (run row27686Orientation.signs 19 0x63b8b39898b696a586a563a5a965a693a953a653956296526352321086b9529692a396732173)) = box27686_28_gram587_run64 := by decide +kernel

private theorem box27686_28_gram587_run : box27686_28_gram583_right.bind (run row27686Orientation.signs 83 0x63b8b39898b696a586a563a5a965a693a953a653956296526352321086b9529692a3967321737653635276323210529696a392a3a27352732173a6536352637121303210a675527321737632635221309610321061a59873957352732173a653635260529571973132a0a94097409140213032108573a2739273527321739043a0419731403132709840632087a3a07380739143904387a175a1a4718471a371537143717031) = box27686_28_gram587_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x63b8b39898b696a586a563a5a965a693a953a653956296526352321086b9529692a3967321737653635276323210529696a392a3a27352732173a6536352637121303210a675527321737632635221309610321061a59873957352732173a653635260529571973132a0a94097409140213032108573a2739273527321739043a0419731403132709840632087a3a07380739143904387a175a1a4718471a371537143717031 box27686_28_gram587_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x63b8b39898b696a586a563a5a965a693a953a653956296526352321086b9529692a3967321737653635276323210529696a392a3a27352732173a6536352637121303210a675527321737632635221309610321061a59873957352732173a653635260529571 box27686_28_gram587_run32_eq (box27686_28_gram587_run64_eq))

def box27686_28_gram587 : Tree 12 := .close 83 0x63b8b39898b696a586a563a5a965a693a953a653956296526352321086b9529692a3967321737653635276323210529696a392a3a27352732173a6536352637121303210a675527321737632635221309610321061a59873957352732173a653635260529571973132a0a94097409140213032108573a2739273527321739043a0419731403132709840632087a3a07380739143904387a175a1a4718471a371537143717031
private theorem box27686_28_gram587_checked : box27686_28_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram583_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram587_run (by decide +kernel)

def box27686_28_gram583 : Tree 12 := .split 7 0x849360525273327087a3a3717031 1 7 (-91174239181563) box27686_28_gram584 box27686_28_gram587
private theorem box27686_28_gram583_checked : box27686_28_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram581_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram583_run box27686_28_gram583_left_eq box27686_28_gram583_right_eq box27686_28_gram584_checked box27686_28_gram587_checked

def box27686_28_gram581 : Tree 12 := .split 1 0x75a1 3 7 (-35888887411480) box27686_28_gram582 box27686_28_gram583
private theorem box27686_28_gram581_checked : box27686_28_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram573_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram581_run box27686_28_gram581_left_eq box27686_28_gram581_right_eq box27686_28_gram582_checked box27686_28_gram583_checked

def box27686_28_gram573 : Tree 12 := .split 6 0x983150314031914353714371 1 10 (128936418802527) box27686_28_gram574 box27686_28_gram581
private theorem box27686_28_gram573_checked : box27686_28_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram565_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram573_run box27686_28_gram573_left_eq box27686_28_gram573_right_eq box27686_28_gram574_checked box27686_28_gram581_checked

def box27686_28_gram565 : Tree 12 := .split 0 0x0 1 7 (-100436670462334) box27686_28_gram566 box27686_28_gram573
theorem box27686_28_gram565_checked : box27686_28_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram564_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram565_run box27686_28_gram565_left_eq box27686_28_gram565_right_eq box27686_28_gram566_checked box27686_28_gram573_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
