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
private def box27686_29_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram850_right.bind (run row27686Orientation.signs 5 0x97319230914343713270))).map Grid.toRows)
private def box27686_29_gram870_run0 : Option (Grid 12) := box27686_29_gram870_run0Rows.map Grid.ofRows
private theorem box27686_29_gram870_run0_eq : (box27686_29_gram850_right.bind (run row27686Orientation.signs 5 0x97319230914343713270)) = box27686_29_gram870_run0 := by decide +kernel

private theorem box27686_29_gram870_run : box27686_29_gram850_right.bind (run row27686Orientation.signs 5 0x97319230914343713270) = box27686_29_gram870_run0 :=
  box27686_29_gram870_run0_eq

private def box27686_29_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram870_run0 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram870_left : Option (Grid 12) := box27686_29_gram870_leftRows.map Grid.ofRows
private theorem box27686_29_gram870_left_eq : splitChild? row27686Orientation.signs box27686_29_gram870_run0 0 0 1 7 (-108078129635757) false = box27686_29_gram870_left := by decide +kernel

private def box27686_29_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram870_run0 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram870_right : Option (Grid 12) := box27686_29_gram870_rightRows.map Grid.ofRows
private theorem box27686_29_gram870_right_eq : splitChild? row27686Orientation.signs box27686_29_gram870_run0 0 0 1 7 (-108078129635757) true = box27686_29_gram870_right := by decide +kernel

private def box27686_29_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram870_left.bind (run row27686Orientation.signs 13 0x9840974084938073847184a787a3a34140315073a47143717031))).map Grid.toRows)
private def box27686_29_gram871_run0 : Option (Grid 12) := box27686_29_gram871_run0Rows.map Grid.ofRows
private theorem box27686_29_gram871_run0_eq : (box27686_29_gram870_left.bind (run row27686Orientation.signs 13 0x9840974084938073847184a787a3a34140315073a47143717031)) = box27686_29_gram871_run0 := by decide +kernel

private theorem box27686_29_gram871_run : box27686_29_gram870_left.bind (run row27686Orientation.signs 13 0x9840974084938073847184a787a3a34140315073a47143717031) = box27686_29_gram871_run0 :=
  box27686_29_gram871_run0_eq

private def box27686_29_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram871_run0 0 0 1 10 (152048157180319) false).map Grid.toRows)
private def box27686_29_gram871_left : Option (Grid 12) := box27686_29_gram871_leftRows.map Grid.ofRows
private theorem box27686_29_gram871_left_eq : splitChild? row27686Orientation.signs box27686_29_gram871_run0 0 0 1 10 (152048157180319) false = box27686_29_gram871_left := by decide +kernel

private def box27686_29_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram871_run0 0 0 1 10 (152048157180319) true).map Grid.toRows)
private def box27686_29_gram871_right : Option (Grid 12) := box27686_29_gram871_rightRows.map Grid.ofRows
private theorem box27686_29_gram871_right_eq : splitChild? row27686Orientation.signs box27686_29_gram871_run0 0 0 1 10 (152048157180319) true = box27686_29_gram871_right := by decide +kernel

private def box27686_29_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram871_left.bind (run row27686Orientation.signs 6 0x50315371a34175a1a471a051))).map Grid.toRows)
private def box27686_29_gram872_run0 : Option (Grid 12) := box27686_29_gram872_run0Rows.map Grid.ofRows
private theorem box27686_29_gram872_run0_eq : (box27686_29_gram871_left.bind (run row27686Orientation.signs 6 0x50315371a34175a1a471a051)) = box27686_29_gram872_run0 := by decide +kernel

private theorem box27686_29_gram872_run : box27686_29_gram871_left.bind (run row27686Orientation.signs 6 0x50315371a34175a1a471a051) = box27686_29_gram872_run0 :=
  box27686_29_gram872_run0_eq

private def box27686_29_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram872_run0 0 0 3 7 (15508197612838) false).map Grid.toRows)
private def box27686_29_gram872_left : Option (Grid 12) := box27686_29_gram872_leftRows.map Grid.ofRows
private theorem box27686_29_gram872_left_eq : splitChild? row27686Orientation.signs box27686_29_gram872_run0 0 0 3 7 (15508197612838) false = box27686_29_gram872_left := by decide +kernel

private def box27686_29_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram872_run0 0 0 3 7 (15508197612838) true).map Grid.toRows)
private def box27686_29_gram872_right : Option (Grid 12) := box27686_29_gram872_rightRows.map Grid.ofRows
private theorem box27686_29_gram872_right_eq : splitChild? row27686Orientation.signs box27686_29_gram872_run0 0 0 3 7 (15508197612838) true = box27686_29_gram872_right := by decide +kernel

private def box27686_29_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram872_left.bind (run row27686Orientation.signs 32 0x7052753252b6b573b273b732b3a9a9b8b7a8b265b573ba81b781b3a9b7a8b198b193ba838173a940b3988793a983987352739173a0739073a34140313270974087a3907343717031))).map Grid.toRows)
private def box27686_29_gram873_run0 : Option (Grid 12) := box27686_29_gram873_run0Rows.map Grid.ofRows
private theorem box27686_29_gram873_run0_eq : (box27686_29_gram872_left.bind (run row27686Orientation.signs 32 0x7052753252b6b573b273b732b3a9a9b8b7a8b265b573ba81b781b3a9b7a8b198b193ba838173a940b3988793a983987352739173a0739073a34140313270974087a3907343717031)) = box27686_29_gram873_run0 := by decide +kernel

private def box27686_29_gram873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram873_run0.bind (run row27686Orientation.signs 4 0x7052753252b6b573))).map Grid.toRows)
private def box27686_29_gram873_run32 : Option (Grid 12) := box27686_29_gram873_run32Rows.map Grid.ofRows
private theorem box27686_29_gram873_run32_eq : (box27686_29_gram873_run0.bind (run row27686Orientation.signs 4 0x7052753252b6b573)) = box27686_29_gram873_run32 := by decide +kernel

private theorem box27686_29_gram873_run : box27686_29_gram872_left.bind (run row27686Orientation.signs 36 0x7052753252b6b573b273b732b3a9a9b8b7a8b265b573ba81b781b3a9b7a8b198b193ba838173a940b3988793a983987352739173a0739073a34140313270974087a3907343717031) = box27686_29_gram873_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x7052753252b6b573b273b732b3a9a9b8b7a8b265b573ba81b781b3a9b7a8b198b193ba838173a940b3988793a983987352739173a0739073a34140313270974087a3907343717031 box27686_29_gram873_run0_eq (box27686_29_gram873_run32_eq)

def box27686_29_gram873 : Tree 12 := .close 36 0x7052753252b6b573b273b732b3a9a9b8b7a8b265b573ba81b781b3a9b7a8b198b193ba838173a940b3988793a983987352739173a0739073a34140313270974087a3907343717031
private theorem box27686_29_gram873_checked : box27686_29_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram872_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram873_run (by decide +kernel)

private def box27686_29_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram872_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b573ba81b781b3a9b7a8b1988793b1938193ba839873a27352739173217332a0a94097409140b3a9b398a9839873a0739073a34140313270a940974087a3a073907343717031))).map Grid.toRows)
private def box27686_29_gram874_run0 : Option (Grid 12) := box27686_29_gram874_run0Rows.map Grid.ofRows
private theorem box27686_29_gram874_run0_eq : (box27686_29_gram872_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b573ba81b781b3a9b7a8b1988793b1938193ba839873a27352739173217332a0a94097409140b3a9b398a9839873a0739073a34140313270a940974087a3a073907343717031)) = box27686_29_gram874_run0 := by decide +kernel

private def box27686_29_gram874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram874_run0.bind (run row27686Orientation.signs 7 0xa15252b6b265b2a3b573ba81b781))).map Grid.toRows)
private def box27686_29_gram874_run32 : Option (Grid 12) := box27686_29_gram874_run32Rows.map Grid.ofRows
private theorem box27686_29_gram874_run32_eq : (box27686_29_gram874_run0.bind (run row27686Orientation.signs 7 0xa15252b6b265b2a3b573ba81b781)) = box27686_29_gram874_run32 := by decide +kernel

private theorem box27686_29_gram874_run : box27686_29_gram872_right.bind (run row27686Orientation.signs 39 0xa15252b6b265b2a3b573ba81b781b3a9b7a8b1988793b1938193ba839873a27352739173217332a0a94097409140b3a9b398a9839873a0739073a34140313270a940974087a3a073907343717031) = box27686_29_gram874_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa15252b6b265b2a3b573ba81b781b3a9b7a8b1988793b1938193ba839873a27352739173217332a0a94097409140b3a9b398a9839873a0739073a34140313270a940974087a3a073907343717031 box27686_29_gram874_run0_eq (box27686_29_gram874_run32_eq)

def box27686_29_gram874 : Tree 12 := .close 39 0xa15252b6b265b2a3b573ba81b781b3a9b7a8b1988793b1938193ba839873a27352739173217332a0a94097409140b3a9b398a9839873a0739073a34140313270a940974087a3a073907343717031
private theorem box27686_29_gram874_checked : box27686_29_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram872_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram874_run (by decide +kernel)

def box27686_29_gram872 : Tree 12 := .split 6 0x50315371a34175a1a471a051 3 7 (15508197612838) box27686_29_gram873 box27686_29_gram874
private theorem box27686_29_gram872_checked : box27686_29_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram871_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram872_run box27686_29_gram872_left_eq box27686_29_gram872_right_eq box27686_29_gram873_checked box27686_29_gram874_checked

private def box27686_29_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram871_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_29_gram875_run0 : Option (Grid 12) := box27686_29_gram875_run0Rows.map Grid.ofRows
private theorem box27686_29_gram875_run0_eq : (box27686_29_gram871_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_29_gram875_run0 := by decide +kernel

private theorem box27686_29_gram875_run : box27686_29_gram871_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_29_gram875_run0 :=
  box27686_29_gram875_run0_eq

private def box27686_29_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram875_run0 0 0 3 7 (15508197612838) false).map Grid.toRows)
private def box27686_29_gram875_left : Option (Grid 12) := box27686_29_gram875_leftRows.map Grid.ofRows
private theorem box27686_29_gram875_left_eq : splitChild? row27686Orientation.signs box27686_29_gram875_run0 0 0 3 7 (15508197612838) false = box27686_29_gram875_left := by decide +kernel

private def box27686_29_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram875_run0 0 0 3 7 (15508197612838) true).map Grid.toRows)
private def box27686_29_gram875_right : Option (Grid 12) := box27686_29_gram875_rightRows.map Grid.ofRows
private theorem box27686_29_gram875_right_eq : splitChild? row27686Orientation.signs box27686_29_gram875_run0 0 0 3 7 (15508197612838) true = box27686_29_gram875_right := by decide +kernel

private def box27686_29_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram875_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b2658793b573ba81b781a9409740b7a8b398b1988793b193ba839873527391738173b39887a39873a0739073a34140313270974087a38793907343717031))).map Grid.toRows)
private def box27686_29_gram876_run0 : Option (Grid 12) := box27686_29_gram876_run0Rows.map Grid.ofRows
private theorem box27686_29_gram876_run0_eq : (box27686_29_gram875_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b2658793b573ba81b781a9409740b7a8b398b1988793b193ba839873527391738173b39887a39873a0739073a34140313270974087a38793907343717031)) = box27686_29_gram876_run0 := by decide +kernel

private def box27686_29_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram876_run0.bind (run row27686Orientation.signs 6 0x52b6b573b273b732b3a9a9b8))).map Grid.toRows)
private def box27686_29_gram876_run32 : Option (Grid 12) := box27686_29_gram876_run32Rows.map Grid.ofRows
private theorem box27686_29_gram876_run32_eq : (box27686_29_gram876_run0.bind (run row27686Orientation.signs 6 0x52b6b573b273b732b3a9a9b8)) = box27686_29_gram876_run32 := by decide +kernel

private theorem box27686_29_gram876_run : box27686_29_gram875_left.bind (run row27686Orientation.signs 38 0x52b6b573b273b732b3a9a9b8b7a8b2658793b573ba81b781a9409740b7a8b398b1988793b193ba839873527391738173b39887a39873a0739073a34140313270974087a38793907343717031) = box27686_29_gram876_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b573b273b732b3a9a9b8b7a8b2658793b573ba81b781a9409740b7a8b398b1988793b193ba839873527391738173b39887a39873a0739073a34140313270974087a38793907343717031 box27686_29_gram876_run0_eq (box27686_29_gram876_run32_eq)

def box27686_29_gram876 : Tree 12 := .close 38 0x52b6b573b273b732b3a9a9b8b7a8b2658793b573ba81b781a9409740b7a8b398b1988793b193ba839873527391738173b39887a39873a0739073a34140313270974087a38793907343717031
private theorem box27686_29_gram876_checked : box27686_29_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram875_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram876_run (by decide +kernel)

private def box27686_29_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram875_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b375b265b5735273ba81b781a940b7a8b398b19875a38793b1938193ba83987391739073537132a097409140b3a8b39887a39873a0739073a341403132709740879343717031))).map Grid.toRows)
private def box27686_29_gram877_run0 : Option (Grid 12) := box27686_29_gram877_run0Rows.map Grid.ofRows
private theorem box27686_29_gram877_run0_eq : (box27686_29_gram875_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b375b265b5735273ba81b781a940b7a8b398b19875a38793b1938193ba83987391739073537132a097409140b3a8b39887a39873a0739073a341403132709740879343717031)) = box27686_29_gram877_run0 := by decide +kernel

private def box27686_29_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram877_run0.bind (run row27686Orientation.signs 10 0x52b6b573b273b732b3a9a9b8b7a8b375b265b573))).map Grid.toRows)
private def box27686_29_gram877_run32 : Option (Grid 12) := box27686_29_gram877_run32Rows.map Grid.ofRows
private theorem box27686_29_gram877_run32_eq : (box27686_29_gram877_run0.bind (run row27686Orientation.signs 10 0x52b6b573b273b732b3a9a9b8b7a8b375b265b573)) = box27686_29_gram877_run32 := by decide +kernel

private theorem box27686_29_gram877_run : box27686_29_gram875_right.bind (run row27686Orientation.signs 42 0x52b6b573b273b732b3a9a9b8b7a8b375b265b5735273ba81b781a940b7a8b398b19875a38793b1938193ba83987391739073537132a097409140b3a8b39887a39873a0739073a341403132709740879343717031) = box27686_29_gram877_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b573b273b732b3a9a9b8b7a8b375b265b5735273ba81b781a940b7a8b398b19875a38793b1938193ba83987391739073537132a097409140b3a8b39887a39873a0739073a341403132709740879343717031 box27686_29_gram877_run0_eq (box27686_29_gram877_run32_eq)

def box27686_29_gram877 : Tree 12 := .close 42 0x52b6b573b273b732b3a9a9b8b7a8b375b265b5735273ba81b781a940b7a8b398b19875a38793b1938193ba83987391739073537132a097409140b3a8b39887a39873a0739073a341403132709740879343717031
private theorem box27686_29_gram877_checked : box27686_29_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram875_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram877_run (by decide +kernel)

def box27686_29_gram875 : Tree 12 := .split 2 0x75a1a471 3 7 (15508197612838) box27686_29_gram876 box27686_29_gram877
private theorem box27686_29_gram875_checked : box27686_29_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram871_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram875_run box27686_29_gram875_left_eq box27686_29_gram875_right_eq box27686_29_gram876_checked box27686_29_gram877_checked

def box27686_29_gram871 : Tree 12 := .split 13 0x9840974084938073847184a787a3a34140315073a47143717031 1 10 (152048157180319) box27686_29_gram872 box27686_29_gram875
private theorem box27686_29_gram871_checked : box27686_29_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram870_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram871_run box27686_29_gram871_left_eq box27686_29_gram871_right_eq box27686_29_gram872_checked box27686_29_gram875_checked

private def box27686_29_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram870_right.bind (run row27686Orientation.signs 15 0x984084938471981084a787a38073a341403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_29_gram878_run0 : Option (Grid 12) := box27686_29_gram878_run0Rows.map Grid.ofRows
private theorem box27686_29_gram878_run0_eq : (box27686_29_gram870_right.bind (run row27686Orientation.signs 15 0x984084938471981084a787a38073a341403187a39143a471a37143717031)) = box27686_29_gram878_run0 := by decide +kernel

private theorem box27686_29_gram878_run : box27686_29_gram870_right.bind (run row27686Orientation.signs 15 0x984084938471981084a787a38073a341403187a39143a471a37143717031) = box27686_29_gram878_run0 :=
  box27686_29_gram878_run0_eq

private def box27686_29_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram878_run0 0 0 1 10 (152048157180319) false).map Grid.toRows)
private def box27686_29_gram878_left : Option (Grid 12) := box27686_29_gram878_leftRows.map Grid.ofRows
private theorem box27686_29_gram878_left_eq : splitChild? row27686Orientation.signs box27686_29_gram878_run0 0 0 1 10 (152048157180319) false = box27686_29_gram878_left := by decide +kernel

private def box27686_29_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram878_run0 0 0 1 10 (152048157180319) true).map Grid.toRows)
private def box27686_29_gram878_right : Option (Grid 12) := box27686_29_gram878_rightRows.map Grid.ofRows
private theorem box27686_29_gram878_right_eq : splitChild? row27686Orientation.signs box27686_29_gram878_run0 0 0 1 10 (152048157180319) true = box27686_29_gram878_right := by decide +kernel

private def box27686_29_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram878_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_29_gram879_run0 : Option (Grid 12) := box27686_29_gram879_run0Rows.map Grid.ofRows
private theorem box27686_29_gram879_run0_eq : (box27686_29_gram878_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_29_gram879_run0 := by decide +kernel

private theorem box27686_29_gram879_run : box27686_29_gram878_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_29_gram879_run0 :=
  box27686_29_gram879_run0_eq

private def box27686_29_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram879_run0 0 0 3 7 (15508197612838) false).map Grid.toRows)
private def box27686_29_gram879_left : Option (Grid 12) := box27686_29_gram879_leftRows.map Grid.ofRows
private theorem box27686_29_gram879_left_eq : splitChild? row27686Orientation.signs box27686_29_gram879_run0 0 0 3 7 (15508197612838) false = box27686_29_gram879_left := by decide +kernel

private def box27686_29_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram879_run0 0 0 3 7 (15508197612838) true).map Grid.toRows)
private def box27686_29_gram879_right : Option (Grid 12) := box27686_29_gram879_rightRows.map Grid.ofRows
private theorem box27686_29_gram879_right_eq : splitChild? row27686Orientation.signs box27686_29_gram879_run0 0 0 3 7 (15508197612838) true = box27686_29_gram879_right := by decide +kernel

private def box27686_29_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram879_left.bind (run row27686Orientation.signs 12 0xa940b3988793987390739740a073a341403187a343717031))).map Grid.toRows)
private def box27686_29_gram880_run0 : Option (Grid 12) := box27686_29_gram880_run0Rows.map Grid.ofRows
private theorem box27686_29_gram880_run0_eq : (box27686_29_gram879_left.bind (run row27686Orientation.signs 12 0xa940b3988793987390739740a073a341403187a343717031)) = box27686_29_gram880_run0 := by decide +kernel

private theorem box27686_29_gram880_run : box27686_29_gram879_left.bind (run row27686Orientation.signs 12 0xa940b3988793987390739740a073a341403187a343717031) = box27686_29_gram880_run0 :=
  box27686_29_gram880_run0_eq

private def box27686_29_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram880_run0 0 0 1 7 (-102453057852049) false).map Grid.toRows)
private def box27686_29_gram880_left : Option (Grid 12) := box27686_29_gram880_leftRows.map Grid.ofRows
private theorem box27686_29_gram880_left_eq : splitChild? row27686Orientation.signs box27686_29_gram880_run0 0 0 1 7 (-102453057852049) false = box27686_29_gram880_left := by decide +kernel

private def box27686_29_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram880_run0 0 0 1 7 (-102453057852049) true).map Grid.toRows)
private def box27686_29_gram880_right : Option (Grid 12) := box27686_29_gram880_rightRows.map Grid.ofRows
private theorem box27686_29_gram880_right_eq : splitChild? row27686Orientation.signs box27686_29_gram880_run0 0 0 1 7 (-102453057852049) true = box27686_29_gram880_right := by decide +kernel

private def box27686_29_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram880_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b2a3ba83b573a2735273217332a0b3a9b398b79497a3a983b783987353718741a3413270a940974084a787a390a38493a9838173a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram881_run0 : Option (Grid 12) := box27686_29_gram881_run0Rows.map Grid.ofRows
private theorem box27686_29_gram881_run0_eq : (box27686_29_gram880_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b2a3ba83b573a2735273217332a0b3a9b398b79497a3a983b783987353718741a3413270a940974084a787a390a38493a9838173a07375a1a471a37143717031)) = box27686_29_gram881_run0 := by decide +kernel

private def box27686_29_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram881_run0.bind (run row27686Orientation.signs 3 0xa152a25152b6))).map Grid.toRows)
private def box27686_29_gram881_run32 : Option (Grid 12) := box27686_29_gram881_run32Rows.map Grid.ofRows
private theorem box27686_29_gram881_run32_eq : (box27686_29_gram881_run0.bind (run row27686Orientation.signs 3 0xa152a25152b6)) = box27686_29_gram881_run32 := by decide +kernel

private theorem box27686_29_gram881_run : box27686_29_gram880_left.bind (run row27686Orientation.signs 35 0xa152a25152b6b2a3ba83b573a2735273217332a0b3a9b398b79497a3a983b783987353718741a3413270a940974084a787a390a38493a9838173a07375a1a471a37143717031) = box27686_29_gram881_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa152a25152b6b2a3ba83b573a2735273217332a0b3a9b398b79497a3a983b783987353718741a3413270a940974084a787a390a38493a9838173a07375a1a471a37143717031 box27686_29_gram881_run0_eq (box27686_29_gram881_run32_eq)

def box27686_29_gram881 : Tree 12 := .close 35 0xa152a25152b6b2a3ba83b573a2735273217332a0b3a9b398b79497a3a983b783987353718741a3413270a940974084a787a390a38493a9838173a07375a1a471a37143717031
private theorem box27686_29_gram881_checked : box27686_29_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram880_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram881_run (by decide +kernel)

private def box27686_29_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram880_right.bind (run row27686Orientation.signs 32 0x632163b9b3a9a9b896b896a561a5b375b7a3ba93b573b3a2ba32b732b261a6218621b398b19861a5b265b1938193b7839873b5739573827391732173a653b792635292a032a0a94097409140b398b794b18487a392a390a38493a9839873a2735273a07363725371a34140313270a940974087a3a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram882_run0 : Option (Grid 12) := box27686_29_gram882_run0Rows.map Grid.ofRows
private theorem box27686_29_gram882_run0_eq : (box27686_29_gram880_right.bind (run row27686Orientation.signs 32 0x632163b9b3a9a9b896b896a561a5b375b7a3ba93b573b3a2ba32b732b261a6218621b398b19861a5b265b1938193b7839873b5739573827391732173a653b792635292a032a0a94097409140b398b794b18487a392a390a38493a9839873a2735273a07363725371a34140313270a940974087a3a07375a1a471a37143717031)) = box27686_29_gram882_run0 := by decide +kernel

private def box27686_29_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram882_run0.bind (run row27686Orientation.signs 32 0x632163b9b3a9a9b896b896a561a5b375b7a3ba93b573b3a2ba32b732b261a6218621b398b19861a5b265b1938193b7839873b5739573827391732173a653b792))).map Grid.toRows)
private def box27686_29_gram882_run32 : Option (Grid 12) := box27686_29_gram882_run32Rows.map Grid.ofRows
private theorem box27686_29_gram882_run32_eq : (box27686_29_gram882_run0.bind (run row27686Orientation.signs 32 0x632163b9b3a9a9b896b896a561a5b375b7a3ba93b573b3a2ba32b732b261a6218621b398b19861a5b265b1938193b7839873b5739573827391732173a653b792)) = box27686_29_gram882_run32 := by decide +kernel

private theorem box27686_29_gram882_run : box27686_29_gram880_right.bind (run row27686Orientation.signs 64 0x632163b9b3a9a9b896b896a561a5b375b7a3ba93b573b3a2ba32b732b261a6218621b398b19861a5b265b1938193b7839873b5739573827391732173a653b792635292a032a0a94097409140b398b794b18487a392a390a38493a9839873a2735273a07363725371a34140313270a940974087a3a07375a1a471a37143717031) = box27686_29_gram882_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x632163b9b3a9a9b896b896a561a5b375b7a3ba93b573b3a2ba32b732b261a6218621b398b19861a5b265b1938193b7839873b5739573827391732173a653b792635292a032a0a94097409140b398b794b18487a392a390a38493a9839873a2735273a07363725371a34140313270a940974087a3a07375a1a471a37143717031 box27686_29_gram882_run0_eq (box27686_29_gram882_run32_eq)

def box27686_29_gram882 : Tree 12 := .close 64 0x632163b9b3a9a9b896b896a561a5b375b7a3ba93b573b3a2ba32b732b261a6218621b398b19861a5b265b1938193b7839873b5739573827391732173a653b792635292a032a0a94097409140b398b794b18487a392a390a38493a9839873a2735273a07363725371a34140313270a940974087a3a07375a1a471a37143717031
private theorem box27686_29_gram882_checked : box27686_29_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram880_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram882_run (by decide +kernel)

def box27686_29_gram880 : Tree 12 := .split 12 0xa940b3988793987390739740a073a341403187a343717031 1 7 (-102453057852049) box27686_29_gram881 box27686_29_gram882
private theorem box27686_29_gram880_checked : box27686_29_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram879_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram880_run box27686_29_gram880_left_eq box27686_29_gram880_right_eq box27686_29_gram881_checked box27686_29_gram882_checked

private def box27686_29_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram879_right.bind (run row27686Orientation.signs 11 0xb783b39887939873a9409740a073a341403143717031))).map Grid.toRows)
private def box27686_29_gram883_run0 : Option (Grid 12) := box27686_29_gram883_run0Rows.map Grid.ofRows
private theorem box27686_29_gram883_run0_eq : (box27686_29_gram879_right.bind (run row27686Orientation.signs 11 0xb783b39887939873a9409740a073a341403143717031)) = box27686_29_gram883_run0 := by decide +kernel

private theorem box27686_29_gram883_run : box27686_29_gram879_right.bind (run row27686Orientation.signs 11 0xb783b39887939873a9409740a073a341403143717031) = box27686_29_gram883_run0 :=
  box27686_29_gram883_run0_eq

private def box27686_29_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram883_run0 0 0 1 7 (-102453057852049) false).map Grid.toRows)
private def box27686_29_gram883_left : Option (Grid 12) := box27686_29_gram883_leftRows.map Grid.ofRows
private theorem box27686_29_gram883_left_eq : splitChild? row27686Orientation.signs box27686_29_gram883_run0 0 0 1 7 (-102453057852049) false = box27686_29_gram883_left := by decide +kernel

private def box27686_29_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram883_run0 0 0 1 7 (-102453057852049) true).map Grid.toRows)
private def box27686_29_gram883_right : Option (Grid 12) := box27686_29_gram883_rightRows.map Grid.ofRows
private theorem box27686_29_gram883_right_eq : splitChild? row27686Orientation.signs box27686_29_gram883_run0 0 0 1 7 (-102453057852049) true = box27686_29_gram883_right := by decide +kernel

private def box27686_29_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram883_left.bind (run row27686Orientation.signs 23 0x52b6b2a3ba83b573a2735273b3a9b398b79497a3a9839873a3413270a9409740a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram884_run0 : Option (Grid 12) := box27686_29_gram884_run0Rows.map Grid.ofRows
private theorem box27686_29_gram884_run0_eq : (box27686_29_gram883_left.bind (run row27686Orientation.signs 23 0x52b6b2a3ba83b573a2735273b3a9b398b79497a3a9839873a3413270a9409740a073907375a1a471a37143717031)) = box27686_29_gram884_run0 := by decide +kernel

private theorem box27686_29_gram884_run : box27686_29_gram883_left.bind (run row27686Orientation.signs 23 0x52b6b2a3ba83b573a2735273b3a9b398b79497a3a9839873a3413270a9409740a073907375a1a471a37143717031) = box27686_29_gram884_run0 :=
  box27686_29_gram884_run0_eq

def box27686_29_gram884 : Tree 12 := .close 23 0x52b6b2a3ba83b573a2735273b3a9b398b79497a3a9839873a3413270a9409740a073907375a1a471a37143717031
private theorem box27686_29_gram884_checked : box27686_29_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram883_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram884_run (by decide +kernel)

private def box27686_29_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram883_right.bind (run row27686Orientation.signs 32 0xba9898b696a5ba819571a6218621a9409740914086b9b19895b661a5b193819398739673b573a2738273917321739073a65376929672635292a032a0a94097409140b398b79487a392a390a3a9839873a2735273a07363725371a341403132a03270a940974087a390a3a983a073765375a1a471a371637143717031))).map Grid.toRows)
private def box27686_29_gram885_run0 : Option (Grid 12) := box27686_29_gram885_run0Rows.map Grid.ofRows
private theorem box27686_29_gram885_run0_eq : (box27686_29_gram883_right.bind (run row27686Orientation.signs 32 0xba9898b696a5ba819571a6218621a9409740914086b9b19895b661a5b193819398739673b573a2738273917321739073a65376929672635292a032a0a94097409140b398b79487a392a390a3a9839873a2735273a07363725371a341403132a03270a940974087a390a3a983a073765375a1a471a371637143717031)) = box27686_29_gram885_run0 := by decide +kernel

private def box27686_29_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram885_run0.bind (run row27686Orientation.signs 30 0xba9898b696a5ba819571a6218621a9409740914086b9b19895b661a5b193819398739673b573a2738273917321739073a65376929672635292a032a0))).map Grid.toRows)
private def box27686_29_gram885_run32 : Option (Grid 12) := box27686_29_gram885_run32Rows.map Grid.ofRows
private theorem box27686_29_gram885_run32_eq : (box27686_29_gram885_run0.bind (run row27686Orientation.signs 30 0xba9898b696a5ba819571a6218621a9409740914086b9b19895b661a5b193819398739673b573a2738273917321739073a65376929672635292a032a0)) = box27686_29_gram885_run32 := by decide +kernel

private theorem box27686_29_gram885_run : box27686_29_gram883_right.bind (run row27686Orientation.signs 62 0xba9898b696a5ba819571a6218621a9409740914086b9b19895b661a5b193819398739673b573a2738273917321739073a65376929672635292a032a0a94097409140b398b79487a392a390a3a9839873a2735273a07363725371a341403132a03270a940974087a390a3a983a073765375a1a471a371637143717031) = box27686_29_gram885_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xba9898b696a5ba819571a6218621a9409740914086b9b19895b661a5b193819398739673b573a2738273917321739073a65376929672635292a032a0a94097409140b398b79487a392a390a3a9839873a2735273a07363725371a341403132a03270a940974087a390a3a983a073765375a1a471a371637143717031 box27686_29_gram885_run0_eq (box27686_29_gram885_run32_eq)

def box27686_29_gram885 : Tree 12 := .close 62 0xba9898b696a5ba819571a6218621a9409740914086b9b19895b661a5b193819398739673b573a2738273917321739073a65376929672635292a032a0a94097409140b398b79487a392a390a3a9839873a2735273a07363725371a341403132a03270a940974087a390a3a983a073765375a1a471a371637143717031
private theorem box27686_29_gram885_checked : box27686_29_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram883_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram885_run (by decide +kernel)

def box27686_29_gram883 : Tree 12 := .split 11 0xb783b39887939873a9409740a073a341403143717031 1 7 (-102453057852049) box27686_29_gram884 box27686_29_gram885
private theorem box27686_29_gram883_checked : box27686_29_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram879_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram883_run box27686_29_gram883_left_eq box27686_29_gram883_right_eq box27686_29_gram884_checked box27686_29_gram885_checked

def box27686_29_gram879 : Tree 12 := .split 1 0xa471 3 7 (15508197612838) box27686_29_gram880 box27686_29_gram883
private theorem box27686_29_gram879_checked : box27686_29_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram878_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram879_run box27686_29_gram879_left_eq box27686_29_gram879_right_eq box27686_29_gram880_checked box27686_29_gram883_checked

private def box27686_29_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram878_right.bind (run row27686Orientation.signs 4 0xa34175a182a1a471))).map Grid.toRows)
private def box27686_29_gram886_run0 : Option (Grid 12) := box27686_29_gram886_run0Rows.map Grid.ofRows
private theorem box27686_29_gram886_run0_eq : (box27686_29_gram878_right.bind (run row27686Orientation.signs 4 0xa34175a182a1a471)) = box27686_29_gram886_run0 := by decide +kernel

private theorem box27686_29_gram886_run : box27686_29_gram878_right.bind (run row27686Orientation.signs 4 0xa34175a182a1a471) = box27686_29_gram886_run0 :=
  box27686_29_gram886_run0_eq

private def box27686_29_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram886_run0 0 0 3 7 (15508197612838) false).map Grid.toRows)
private def box27686_29_gram886_left : Option (Grid 12) := box27686_29_gram886_leftRows.map Grid.ofRows
private theorem box27686_29_gram886_left_eq : splitChild? row27686Orientation.signs box27686_29_gram886_run0 0 0 3 7 (15508197612838) false = box27686_29_gram886_left := by decide +kernel

private def box27686_29_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram886_run0 0 0 3 7 (15508197612838) true).map Grid.toRows)
private def box27686_29_gram886_right : Option (Grid 12) := box27686_29_gram886_rightRows.map Grid.ofRows
private theorem box27686_29_gram886_right_eq : splitChild? row27686Orientation.signs box27686_29_gram886_run0 0 0 3 7 (15508197612838) true = box27686_29_gram886_right := by decide +kernel

private def box27686_29_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram886_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b352b732b7a8b2a8b39852b6b26587939873b573b792b562974052b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a39873b573ba81b78192a0a9409740b7a8b398b19890a38793b193ba839873a273827352739173537132a0a94097409140b3a8b39887a375a381a390a398735371a34140313270a940974087a3a07343717031))).map Grid.toRows)
private def box27686_29_gram887_run0 : Option (Grid 12) := box27686_29_gram887_run0Rows.map Grid.ofRows
private theorem box27686_29_gram887_run0_eq : (box27686_29_gram886_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b352b732b7a8b2a8b39852b6b26587939873b573b792b562974052b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a39873b573ba81b78192a0a9409740b7a8b398b19890a38793b193ba839873a273827352739173537132a0a94097409140b3a8b39887a375a381a390a398735371a34140313270a940974087a3a07343717031)) = box27686_29_gram887_run0 := by decide +kernel

private def box27686_29_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram887_run0.bind (run row27686Orientation.signs 32 0x52b6b573b562b352b732b7a8b2a8b39852b6b26587939873b573b792b562974052b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a39873b573ba81b78192a0a9409740b7a8b398))).map Grid.toRows)
private def box27686_29_gram887_run32 : Option (Grid 12) := box27686_29_gram887_run32Rows.map Grid.ofRows
private theorem box27686_29_gram887_run32_eq : (box27686_29_gram887_run0.bind (run row27686Orientation.signs 32 0x52b6b573b562b352b732b7a8b2a8b39852b6b26587939873b573b792b562974052b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a39873b573ba81b78192a0a9409740b7a8b398)) = box27686_29_gram887_run32 := by decide +kernel

private def box27686_29_gram887_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram887_run32.bind (run row27686Orientation.signs 7 0x52b6b573b562b352b732b7a8b2a8))).map Grid.toRows)
private def box27686_29_gram887_run64 : Option (Grid 12) := box27686_29_gram887_run64Rows.map Grid.ofRows
private theorem box27686_29_gram887_run64_eq : (box27686_29_gram887_run32.bind (run row27686Orientation.signs 7 0x52b6b573b562b352b732b7a8b2a8)) = box27686_29_gram887_run64 := by decide +kernel

private theorem box27686_29_gram887_run : box27686_29_gram886_left.bind (run row27686Orientation.signs 71 0x52b6b573b562b352b732b7a8b2a8b39852b6b26587939873b573b792b562974052b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a39873b573ba81b78192a0a9409740b7a8b398b19890a38793b193ba839873a273827352739173537132a0a94097409140b3a8b39887a375a381a390a398735371a34140313270a940974087a3a07343717031) = box27686_29_gram887_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x52b6b573b562b352b732b7a8b2a8b39852b6b26587939873b573b792b562974052b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a39873b573ba81b78192a0a9409740b7a8b398b19890a38793b193ba839873a273827352739173537132a0a94097409140b3a8b39887a375a381a390a398735371a34140313270a940974087a3a07343717031 box27686_29_gram887_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x52b6b573b562b352b732b7a8b2a8b39852b6b26587939873b573b792b562974052b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a39873b573ba81b78192a0a9409740b7a8b398 box27686_29_gram887_run32_eq (box27686_29_gram887_run64_eq))

def box27686_29_gram887 : Tree 12 := .close 71 0x52b6b573b562b352b732b7a8b2a8b39852b6b26587939873b573b792b562974052b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a39873b573ba81b78192a0a9409740b7a8b398b19890a38793b193ba839873a273827352739173537132a0a94097409140b3a8b39887a375a381a390a398735371a34140313270a940974087a3a07343717031
private theorem box27686_29_gram887_checked : box27686_29_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram886_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram887_run (by decide +kernel)

private def box27686_29_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram886_right.bind (run row27686Orientation.signs 32 0x85b995b685b696a3b5739573b562b3526352b73296718571b261a621862152b661a5b175b573a6537653b792b562b1626352615292a052b6b26597a392a3b573b792a9b8b7a8b2a8b265b573ba81b781b7a8b398b19892a38793b1938193ba839873917397409140b39890a39873a27382735273217392a032a0a9409740b3a8a67587a375a390a36372a34140313270a940a0736371537143717031))).map Grid.toRows)
private def box27686_29_gram888_run0 : Option (Grid 12) := box27686_29_gram888_run0Rows.map Grid.ofRows
private theorem box27686_29_gram888_run0_eq : (box27686_29_gram886_right.bind (run row27686Orientation.signs 32 0x85b995b685b696a3b5739573b562b3526352b73296718571b261a621862152b661a5b175b573a6537653b792b562b1626352615292a052b6b26597a392a3b573b792a9b8b7a8b2a8b265b573ba81b781b7a8b398b19892a38793b1938193ba839873917397409140b39890a39873a27382735273217392a032a0a9409740b3a8a67587a375a390a36372a34140313270a940a0736371537143717031)) = box27686_29_gram888_run0 := by decide +kernel

private def box27686_29_gram888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram888_run0.bind (run row27686Orientation.signs 32 0x85b995b685b696a3b5739573b562b3526352b73296718571b261a621862152b661a5b175b573a6537653b792b562b1626352615292a052b6b26597a392a3b573b792a9b8b7a8b2a8b265b573ba81b781b7a8b398b19892a38793b193))).map Grid.toRows)
private def box27686_29_gram888_run32 : Option (Grid 12) := box27686_29_gram888_run32Rows.map Grid.ofRows
private theorem box27686_29_gram888_run32_eq : (box27686_29_gram888_run0.bind (run row27686Orientation.signs 32 0x85b995b685b696a3b5739573b562b3526352b73296718571b261a621862152b661a5b175b573a6537653b792b562b1626352615292a052b6b26597a392a3b573b792a9b8b7a8b2a8b265b573ba81b781b7a8b398b19892a38793b193)) = box27686_29_gram888_run32 := by decide +kernel

private def box27686_29_gram888_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram888_run32.bind (run row27686Orientation.signs 14 0x85b995b685b696a3b5739573b562b3526352b73296718571b261a621))).map Grid.toRows)
private def box27686_29_gram888_run64 : Option (Grid 12) := box27686_29_gram888_run64Rows.map Grid.ofRows
private theorem box27686_29_gram888_run64_eq : (box27686_29_gram888_run32.bind (run row27686Orientation.signs 14 0x85b995b685b696a3b5739573b562b3526352b73296718571b261a621)) = box27686_29_gram888_run64 := by decide +kernel

private theorem box27686_29_gram888_run : box27686_29_gram886_right.bind (run row27686Orientation.signs 78 0x85b995b685b696a3b5739573b562b3526352b73296718571b261a621862152b661a5b175b573a6537653b792b562b1626352615292a052b6b26597a392a3b573b792a9b8b7a8b2a8b265b573ba81b781b7a8b398b19892a38793b1938193ba839873917397409140b39890a39873a27382735273217392a032a0a9409740b3a8a67587a375a390a36372a34140313270a940a0736371537143717031) = box27686_29_gram888_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x85b995b685b696a3b5739573b562b3526352b73296718571b261a621862152b661a5b175b573a6537653b792b562b1626352615292a052b6b26597a392a3b573b792a9b8b7a8b2a8b265b573ba81b781b7a8b398b19892a38793b1938193ba839873917397409140b39890a39873a27382735273217392a032a0a9409740b3a8a67587a375a390a36372a34140313270a940a0736371537143717031 box27686_29_gram888_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x85b995b685b696a3b5739573b562b3526352b73296718571b261a621862152b661a5b175b573a6537653b792b562b1626352615292a052b6b26597a392a3b573b792a9b8b7a8b2a8b265b573ba81b781b7a8b398b19892a38793b193 box27686_29_gram888_run32_eq (box27686_29_gram888_run64_eq))

def box27686_29_gram888 : Tree 12 := .close 78 0x85b995b685b696a3b5739573b562b3526352b73296718571b261a621862152b661a5b175b573a6537653b792b562b1626352615292a052b6b26597a392a3b573b792a9b8b7a8b2a8b265b573ba81b781b7a8b398b19892a38793b1938193ba839873917397409140b39890a39873a27382735273217392a032a0a9409740b3a8a67587a375a390a36372a34140313270a940a0736371537143717031
private theorem box27686_29_gram888_checked : box27686_29_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram886_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram888_run (by decide +kernel)

def box27686_29_gram886 : Tree 12 := .split 4 0xa34175a182a1a471 3 7 (15508197612838) box27686_29_gram887 box27686_29_gram888
private theorem box27686_29_gram886_checked : box27686_29_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram878_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram886_run box27686_29_gram886_left_eq box27686_29_gram886_right_eq box27686_29_gram887_checked box27686_29_gram888_checked

def box27686_29_gram878 : Tree 12 := .split 15 0x984084938471981084a787a38073a341403187a39143a471a37143717031 1 10 (152048157180319) box27686_29_gram879 box27686_29_gram886
private theorem box27686_29_gram878_checked : box27686_29_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram870_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram878_run box27686_29_gram878_left_eq box27686_29_gram878_right_eq box27686_29_gram879_checked box27686_29_gram886_checked

def box27686_29_gram870 : Tree 12 := .split 5 0x97319230914343713270 1 7 (-108078129635757) box27686_29_gram871 box27686_29_gram878
theorem box27686_29_gram870_checked : box27686_29_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram850_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram870_run box27686_29_gram870_left_eq box27686_29_gram870_right_eq box27686_29_gram871_checked box27686_29_gram878_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
