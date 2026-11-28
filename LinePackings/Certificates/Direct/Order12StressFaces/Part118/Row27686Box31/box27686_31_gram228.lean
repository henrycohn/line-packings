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
private def box27686_31_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram216_right.bind (run row27686Orientation.signs 6 0xa341973140319143a4714371))).map Grid.toRows)
private def box27686_31_gram228_run0 : Option (Grid 12) := box27686_31_gram228_run0Rows.map Grid.ofRows
private theorem box27686_31_gram228_run0_eq : (box27686_31_gram216_right.bind (run row27686Orientation.signs 6 0xa341973140319143a4714371)) = box27686_31_gram228_run0 := by decide +kernel

private theorem box27686_31_gram228_run : box27686_31_gram216_right.bind (run row27686Orientation.signs 6 0xa341973140319143a4714371) = box27686_31_gram228_run0 :=
  box27686_31_gram228_run0_eq

private def box27686_31_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram228_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
private def box27686_31_gram228_left : Option (Grid 12) := box27686_31_gram228_leftRows.map Grid.ofRows
private theorem box27686_31_gram228_left_eq : splitChild? row27686Orientation.signs box27686_31_gram228_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram228_left := by decide +kernel

private def box27686_31_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram228_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
private def box27686_31_gram228_right : Option (Grid 12) := box27686_31_gram228_rightRows.map Grid.ofRows
private theorem box27686_31_gram228_right_eq : splitChild? row27686Orientation.signs box27686_31_gram228_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram228_right := by decide +kernel

private def box27686_31_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram228_left.bind (run row27686Orientation.signs 16 0x847184a7879398709740809187a380a3917390735073a0414031974043717031))).map Grid.toRows)
private def box27686_31_gram229_run0 : Option (Grid 12) := box27686_31_gram229_run0Rows.map Grid.ofRows
private theorem box27686_31_gram229_run0_eq : (box27686_31_gram228_left.bind (run row27686Orientation.signs 16 0x847184a7879398709740809187a380a3917390735073a0414031974043717031)) = box27686_31_gram229_run0 := by decide +kernel

private theorem box27686_31_gram229_run : box27686_31_gram228_left.bind (run row27686Orientation.signs 16 0x847184a7879398709740809187a380a3917390735073a0414031974043717031) = box27686_31_gram229_run0 :=
  box27686_31_gram229_run0_eq

private def box27686_31_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram229_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram229_left : Option (Grid 12) := box27686_31_gram229_leftRows.map Grid.ofRows
private theorem box27686_31_gram229_left_eq : splitChild? row27686Orientation.signs box27686_31_gram229_run0 0 0 1 10 (153676122173985) false = box27686_31_gram229_left := by decide +kernel

private def box27686_31_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram229_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram229_right : Option (Grid 12) := box27686_31_gram229_rightRows.map Grid.ofRows
private theorem box27686_31_gram229_right_eq : splitChild? row27686Orientation.signs box27686_31_gram229_run0 0 0 1 10 (153676122173985) true = box27686_31_gram229_right := by decide +kernel

private def box27686_31_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram229_left.bind (run row27686Orientation.signs 8 0x984080a38493a04198408493a471a051))).map Grid.toRows)
private def box27686_31_gram230_run0 : Option (Grid 12) := box27686_31_gram230_run0Rows.map Grid.ofRows
private theorem box27686_31_gram230_run0_eq : (box27686_31_gram229_left.bind (run row27686Orientation.signs 8 0x984080a38493a04198408493a471a051)) = box27686_31_gram230_run0 := by decide +kernel

private theorem box27686_31_gram230_run : box27686_31_gram229_left.bind (run row27686Orientation.signs 8 0x984080a38493a04198408493a471a051) = box27686_31_gram230_run0 :=
  box27686_31_gram230_run0_eq

private def box27686_31_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram230_run0 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram230_left : Option (Grid 12) := box27686_31_gram230_leftRows.map Grid.ofRows
private theorem box27686_31_gram230_left_eq : splitChild? row27686Orientation.signs box27686_31_gram230_run0 0 0 1 7 (-129777663727699) false = box27686_31_gram230_left := by decide +kernel

private def box27686_31_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram230_run0 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram230_right : Option (Grid 12) := box27686_31_gram230_rightRows.map Grid.ofRows
private theorem box27686_31_gram230_right_eq : splitChild? row27686Orientation.signs box27686_31_gram230_run0 0 0 1 7 (-129777663727699) true = box27686_31_gram230_right := by decide +kernel

private def box27686_31_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram230_left.bind (run row27686Orientation.signs 32 0xb753b791b3a9a9b8a3b8ba98b1a5b375917497a3ba93b793b573b173b375b783a341a490b3a9a9b8b7a8ba81a9409140b1988793b19398739173817390739740b398879398735371a0414031974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram231_run0 : Option (Grid 12) := box27686_31_gram231_run0Rows.map Grid.ofRows
private theorem box27686_31_gram231_run0_eq : (box27686_31_gram230_left.bind (run row27686Orientation.signs 32 0xb753b791b3a9a9b8a3b8ba98b1a5b375917497a3ba93b793b573b173b375b783a341a490b3a9a9b8b7a8ba81a9409140b1988793b19398739173817390739740b398879398735371a0414031974087a375a1a471a37143717031)) = box27686_31_gram231_run0 := by decide +kernel

private def box27686_31_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram231_run0.bind (run row27686Orientation.signs 13 0xb753b791b3a9a9b8a3b8ba98b1a5b375917497a3ba93b793b573))).map Grid.toRows)
private def box27686_31_gram231_run32 : Option (Grid 12) := box27686_31_gram231_run32Rows.map Grid.ofRows
private theorem box27686_31_gram231_run32_eq : (box27686_31_gram231_run0.bind (run row27686Orientation.signs 13 0xb753b791b3a9a9b8a3b8ba98b1a5b375917497a3ba93b793b573)) = box27686_31_gram231_run32 := by decide +kernel

private theorem box27686_31_gram231_run : box27686_31_gram230_left.bind (run row27686Orientation.signs 45 0xb753b791b3a9a9b8a3b8ba98b1a5b375917497a3ba93b793b573b173b375b783a341a490b3a9a9b8b7a8ba81a9409140b1988793b19398739173817390739740b398879398735371a0414031974087a375a1a471a37143717031) = box27686_31_gram231_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb753b791b3a9a9b8a3b8ba98b1a5b375917497a3ba93b793b573b173b375b783a341a490b3a9a9b8b7a8ba81a9409140b1988793b19398739173817390739740b398879398735371a0414031974087a375a1a471a37143717031 box27686_31_gram231_run0_eq (box27686_31_gram231_run32_eq)

def box27686_31_gram231 : Tree 12 := .close 45 0xb753b791b3a9a9b8a3b8ba98b1a5b375917497a3ba93b793b573b173b375b783a341a490b3a9a9b8b7a8ba81a9409140b1988793b19398739173817390739740b398879398735371a0414031974087a375a1a471a37143717031
private theorem box27686_31_gram231_checked : box27686_31_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram231_run (by decide +kernel)

private def box27686_31_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram230_right.bind (run row27686Orientation.signs 26 0xa940907397a3a9b8b7a8ba81b781a940b198b19381739140b398879398739173974087a3a341a0414031a07375a1a47143717031))).map Grid.toRows)
private def box27686_31_gram232_run0 : Option (Grid 12) := box27686_31_gram232_run0Rows.map Grid.ofRows
private theorem box27686_31_gram232_run0_eq : (box27686_31_gram230_right.bind (run row27686Orientation.signs 26 0xa940907397a3a9b8b7a8ba81b781a940b198b19381739140b398879398739173974087a3a341a0414031a07375a1a47143717031)) = box27686_31_gram232_run0 := by decide +kernel

private theorem box27686_31_gram232_run : box27686_31_gram230_right.bind (run row27686Orientation.signs 26 0xa940907397a3a9b8b7a8ba81b781a940b198b19381739140b398879398739173974087a3a341a0414031a07375a1a47143717031) = box27686_31_gram232_run0 :=
  box27686_31_gram232_run0_eq

private def box27686_31_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram232_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram232_left : Option (Grid 12) := box27686_31_gram232_leftRows.map Grid.ofRows
private theorem box27686_31_gram232_left_eq : splitChild? row27686Orientation.signs box27686_31_gram232_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram232_left := by decide +kernel

private def box27686_31_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram232_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram232_right : Option (Grid 12) := box27686_31_gram232_rightRows.map Grid.ofRows
private theorem box27686_31_gram232_right_eq : splitChild? row27686Orientation.signs box27686_31_gram232_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram232_right := by decide +kernel

private def box27686_31_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram232_left.bind (run row27686Orientation.signs 32 0x71b991b8b7a8b1a5917497a3ba93b793b573b1738173b7329740b3a9a9b8b7a8b375b2658793b7839873b5735273ba81b781537140313270a9409740b3a9a9b8b7a8b198b39787a375a38793987391738173a0739073a371537143717031))).map Grid.toRows)
private def box27686_31_gram233_run0 : Option (Grid 12) := box27686_31_gram233_run0Rows.map Grid.ofRows
private theorem box27686_31_gram233_run0_eq : (box27686_31_gram232_left.bind (run row27686Orientation.signs 32 0x71b991b8b7a8b1a5917497a3ba93b793b573b1738173b7329740b3a9a9b8b7a8b375b2658793b7839873b5735273ba81b781537140313270a9409740b3a9a9b8b7a8b198b39787a375a38793987391738173a0739073a371537143717031)) = box27686_31_gram233_run0 := by decide +kernel

private def box27686_31_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram233_run0.bind (run row27686Orientation.signs 15 0x71b991b8b7a8b1a5917497a3ba93b793b573b1738173b7329740b3a9a9b8))).map Grid.toRows)
private def box27686_31_gram233_run32 : Option (Grid 12) := box27686_31_gram233_run32Rows.map Grid.ofRows
private theorem box27686_31_gram233_run32_eq : (box27686_31_gram233_run0.bind (run row27686Orientation.signs 15 0x71b991b8b7a8b1a5917497a3ba93b793b573b1738173b7329740b3a9a9b8)) = box27686_31_gram233_run32 := by decide +kernel

private theorem box27686_31_gram233_run : box27686_31_gram232_left.bind (run row27686Orientation.signs 47 0x71b991b8b7a8b1a5917497a3ba93b793b573b1738173b7329740b3a9a9b8b7a8b375b2658793b7839873b5735273ba81b781537140313270a9409740b3a9a9b8b7a8b198b39787a375a38793987391738173a0739073a371537143717031) = box27686_31_gram233_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x71b991b8b7a8b1a5917497a3ba93b793b573b1738173b7329740b3a9a9b8b7a8b375b2658793b7839873b5735273ba81b781537140313270a9409740b3a9a9b8b7a8b198b39787a375a38793987391738173a0739073a371537143717031 box27686_31_gram233_run0_eq (box27686_31_gram233_run32_eq)

def box27686_31_gram233 : Tree 12 := .close 47 0x71b991b8b7a8b1a5917497a3ba93b793b573b1738173b7329740b3a9a9b8b7a8b375b2658793b7839873b5735273ba81b781537140313270a9409740b3a9a9b8b7a8b198b39787a375a38793987391738173a0739073a371537143717031
private theorem box27686_31_gram233_checked : box27686_31_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram232_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram233_run (by decide +kernel)

private def box27686_31_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram232_right.bind (run row27686Orientation.signs 32 0x537252b6b265b573b273b732b3a9a9b8b7a852b6b26587939873b573b2735273ba81b7813270a9409740b3a9a9b8b7a8b398b19887a38793987391738173a0739073a37153717031))).map Grid.toRows)
private def box27686_31_gram234_run0 : Option (Grid 12) := box27686_31_gram234_run0Rows.map Grid.ofRows
private theorem box27686_31_gram234_run0_eq : (box27686_31_gram232_right.bind (run row27686Orientation.signs 32 0x537252b6b265b573b273b732b3a9a9b8b7a852b6b26587939873b573b2735273ba81b7813270a9409740b3a9a9b8b7a8b398b19887a38793987391738173a0739073a37153717031)) = box27686_31_gram234_run0 := by decide +kernel

private def box27686_31_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram234_run0.bind (run row27686Orientation.signs 4 0x537252b6b265b573))).map Grid.toRows)
private def box27686_31_gram234_run32 : Option (Grid 12) := box27686_31_gram234_run32Rows.map Grid.ofRows
private theorem box27686_31_gram234_run32_eq : (box27686_31_gram234_run0.bind (run row27686Orientation.signs 4 0x537252b6b265b573)) = box27686_31_gram234_run32 := by decide +kernel

private theorem box27686_31_gram234_run : box27686_31_gram232_right.bind (run row27686Orientation.signs 36 0x537252b6b265b573b273b732b3a9a9b8b7a852b6b26587939873b573b2735273ba81b7813270a9409740b3a9a9b8b7a8b398b19887a38793987391738173a0739073a37153717031) = box27686_31_gram234_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x537252b6b265b573b273b732b3a9a9b8b7a852b6b26587939873b573b2735273ba81b7813270a9409740b3a9a9b8b7a8b398b19887a38793987391738173a0739073a37153717031 box27686_31_gram234_run0_eq (box27686_31_gram234_run32_eq)

def box27686_31_gram234 : Tree 12 := .close 36 0x537252b6b265b573b273b732b3a9a9b8b7a852b6b26587939873b573b2735273ba81b7813270a9409740b3a9a9b8b7a8b398b19887a38793987391738173a0739073a37153717031
private theorem box27686_31_gram234_checked : box27686_31_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram232_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram234_run (by decide +kernel)

def box27686_31_gram232 : Tree 12 := .split 26 0xa940907397a3a9b8b7a8ba81b781a940b198b19381739140b398879398739173974087a3a341a0414031a07375a1a47143717031 3 7 (-18770738986534) box27686_31_gram233 box27686_31_gram234
private theorem box27686_31_gram232_checked : box27686_31_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram230_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram232_run box27686_31_gram232_left_eq box27686_31_gram232_right_eq box27686_31_gram233_checked box27686_31_gram234_checked

def box27686_31_gram230 : Tree 12 := .split 8 0x984080a38493a04198408493a471a051 1 7 (-129777663727699) box27686_31_gram231 box27686_31_gram232
private theorem box27686_31_gram230_checked : box27686_31_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram229_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram230_run box27686_31_gram230_left_eq box27686_31_gram230_right_eq box27686_31_gram231_checked box27686_31_gram232_checked

private def box27686_31_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram229_right.bind (run row27686Orientation.signs 9 0xb398987387a3a341984080a38493a471a041))).map Grid.toRows)
private def box27686_31_gram235_run0 : Option (Grid 12) := box27686_31_gram235_run0Rows.map Grid.ofRows
private theorem box27686_31_gram235_run0_eq : (box27686_31_gram229_right.bind (run row27686Orientation.signs 9 0xb398987387a3a341984080a38493a471a041)) = box27686_31_gram235_run0 := by decide +kernel

private theorem box27686_31_gram235_run : box27686_31_gram229_right.bind (run row27686Orientation.signs 9 0xb398987387a3a341984080a38493a471a041) = box27686_31_gram235_run0 :=
  box27686_31_gram235_run0_eq

private def box27686_31_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram235_run0 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram235_left : Option (Grid 12) := box27686_31_gram235_leftRows.map Grid.ofRows
private theorem box27686_31_gram235_left_eq : splitChild? row27686Orientation.signs box27686_31_gram235_run0 0 0 1 7 (-129777663727699) false = box27686_31_gram235_left := by decide +kernel

private def box27686_31_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram235_run0 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram235_right : Option (Grid 12) := box27686_31_gram235_rightRows.map Grid.ofRows
private theorem box27686_31_gram235_right_eq : splitChild? row27686Orientation.signs box27686_31_gram235_run0 0 0 1 7 (-129777663727699) true = box27686_31_gram235_right := by decide +kernel

private def box27686_31_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram235_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5917497a3b57381738073b3a9a9b8b7a8ba98ba81a940b19880a38793b193987391739073a0414031974081a3a983a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram236_run0 : Option (Grid 12) := box27686_31_gram236_run0Rows.map Grid.ofRows
private theorem box27686_31_gram236_run0_eq : (box27686_31_gram235_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5917497a3b57381738073b3a9a9b8b7a8ba98ba81a940b19880a38793b193987391739073a0414031974081a3a983a073907375a1a471a37143717031)) = box27686_31_gram236_run0 := by decide +kernel

private def box27686_31_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram236_run0.bind (run row27686Orientation.signs 2 0x803181b9))).map Grid.toRows)
private def box27686_31_gram236_run32 : Option (Grid 12) := box27686_31_gram236_run32Rows.map Grid.ofRows
private theorem box27686_31_gram236_run32_eq : (box27686_31_gram236_run0.bind (run row27686Orientation.signs 2 0x803181b9)) = box27686_31_gram236_run32 := by decide +kernel

private theorem box27686_31_gram236_run : box27686_31_gram235_left.bind (run row27686Orientation.signs 34 0x803181b991b8b1a5917497a3b57381738073b3a9a9b8b7a8ba98ba81a940b19880a38793b193987391739073a0414031974081a3a983a073907375a1a471a37143717031) = box27686_31_gram236_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x803181b991b8b1a5917497a3b57381738073b3a9a9b8b7a8ba98ba81a940b19880a38793b193987391739073a0414031974081a3a983a073907375a1a471a37143717031 box27686_31_gram236_run0_eq (box27686_31_gram236_run32_eq)

def box27686_31_gram236 : Tree 12 := .close 34 0x803181b991b8b1a5917497a3b57381738073b3a9a9b8b7a8ba98ba81a940b19880a38793b193987391739073a0414031974081a3a983a073907375a1a471a37143717031
private theorem box27686_31_gram236_checked : box27686_31_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram235_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram236_run (by decide +kernel)

private def box27686_31_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram235_right.bind (run row27686Orientation.signs 32 0x43b9b475b375b7a3ba93b793b573b732b3a9b375b265b793b573b732a94052b6b375b26590a3b783b573b3a9a9b8b7a85273ba81b781b398b1988793b1939873917354715371a9409740b39887a375a381a390a3a983a97398735371a341a04140313270a9409740a07375a1a47143717031))).map Grid.toRows)
private def box27686_31_gram237_run0 : Option (Grid 12) := box27686_31_gram237_run0Rows.map Grid.ofRows
private theorem box27686_31_gram237_run0_eq : (box27686_31_gram235_right.bind (run row27686Orientation.signs 32 0x43b9b475b375b7a3ba93b793b573b732b3a9b375b265b793b573b732a94052b6b375b26590a3b783b573b3a9a9b8b7a85273ba81b781b398b1988793b1939873917354715371a9409740b39887a375a381a390a3a983a97398735371a341a04140313270a9409740a07375a1a47143717031)) = box27686_31_gram237_run0 := by decide +kernel

private def box27686_31_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram237_run0.bind (run row27686Orientation.signs 25 0x43b9b475b375b7a3ba93b793b573b732b3a9b375b265b793b573b732a94052b6b375b26590a3b783b573b3a9a9b8b7a85273))).map Grid.toRows)
private def box27686_31_gram237_run32 : Option (Grid 12) := box27686_31_gram237_run32Rows.map Grid.ofRows
private theorem box27686_31_gram237_run32_eq : (box27686_31_gram237_run0.bind (run row27686Orientation.signs 25 0x43b9b475b375b7a3ba93b793b573b732b3a9b375b265b793b573b732a94052b6b375b26590a3b783b573b3a9a9b8b7a85273)) = box27686_31_gram237_run32 := by decide +kernel

private theorem box27686_31_gram237_run : box27686_31_gram235_right.bind (run row27686Orientation.signs 57 0x43b9b475b375b7a3ba93b793b573b732b3a9b375b265b793b573b732a94052b6b375b26590a3b783b573b3a9a9b8b7a85273ba81b781b398b1988793b1939873917354715371a9409740b39887a375a381a390a3a983a97398735371a341a04140313270a9409740a07375a1a47143717031) = box27686_31_gram237_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x43b9b475b375b7a3ba93b793b573b732b3a9b375b265b793b573b732a94052b6b375b26590a3b783b573b3a9a9b8b7a85273ba81b781b398b1988793b1939873917354715371a9409740b39887a375a381a390a3a983a97398735371a341a04140313270a9409740a07375a1a47143717031 box27686_31_gram237_run0_eq (box27686_31_gram237_run32_eq)

def box27686_31_gram237 : Tree 12 := .close 57 0x43b9b475b375b7a3ba93b793b573b732b3a9b375b265b793b573b732a94052b6b375b26590a3b783b573b3a9a9b8b7a85273ba81b781b398b1988793b1939873917354715371a9409740b39887a375a381a390a3a983a97398735371a341a04140313270a9409740a07375a1a47143717031
private theorem box27686_31_gram237_checked : box27686_31_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram235_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram237_run (by decide +kernel)

def box27686_31_gram235 : Tree 12 := .split 9 0xb398987387a3a341984080a38493a471a041 1 7 (-129777663727699) box27686_31_gram236 box27686_31_gram237
private theorem box27686_31_gram235_checked : box27686_31_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram229_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram235_run box27686_31_gram235_left_eq box27686_31_gram235_right_eq box27686_31_gram236_checked box27686_31_gram237_checked

def box27686_31_gram229 : Tree 12 := .split 16 0x847184a7879398709740809187a380a3917390735073a0414031974043717031 1 10 (153676122173985) box27686_31_gram230 box27686_31_gram235
private theorem box27686_31_gram229_checked : box27686_31_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram228_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram229_run box27686_31_gram229_left_eq box27686_31_gram229_right_eq box27686_31_gram230_checked box27686_31_gram235_checked

private def box27686_31_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram228_right.bind (run row27686Orientation.signs 5 0x8073974087a350737031))).map Grid.toRows)
private def box27686_31_gram238_run0 : Option (Grid 12) := box27686_31_gram238_run0Rows.map Grid.ofRows
private theorem box27686_31_gram238_run0_eq : (box27686_31_gram228_right.bind (run row27686Orientation.signs 5 0x8073974087a350737031)) = box27686_31_gram238_run0 := by decide +kernel

private theorem box27686_31_gram238_run : box27686_31_gram228_right.bind (run row27686Orientation.signs 5 0x8073974087a350737031) = box27686_31_gram238_run0 :=
  box27686_31_gram238_run0_eq

private def box27686_31_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram238_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram238_left : Option (Grid 12) := box27686_31_gram238_leftRows.map Grid.ofRows
private theorem box27686_31_gram238_left_eq : splitChild? row27686Orientation.signs box27686_31_gram238_run0 0 0 1 10 (153676122173985) false = box27686_31_gram238_left := by decide +kernel

private def box27686_31_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram238_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram238_right : Option (Grid 12) := box27686_31_gram238_rightRows.map Grid.ofRows
private theorem box27686_31_gram238_right_eq : splitChild? row27686Orientation.signs box27686_31_gram238_run0 0 0 1 10 (153676122173985) true = box27686_31_gram238_right := by decide +kernel

private def box27686_31_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram238_left.bind (run row27686Orientation.signs 10 0x84a7879398a387a3a341a940a073a471a051a341))).map Grid.toRows)
private def box27686_31_gram239_run0 : Option (Grid 12) := box27686_31_gram239_run0Rows.map Grid.ofRows
private theorem box27686_31_gram239_run0_eq : (box27686_31_gram238_left.bind (run row27686Orientation.signs 10 0x84a7879398a387a3a341a940a073a471a051a341)) = box27686_31_gram239_run0 := by decide +kernel

private theorem box27686_31_gram239_run : box27686_31_gram238_left.bind (run row27686Orientation.signs 10 0x84a7879398a387a3a341a940a073a471a051a341) = box27686_31_gram239_run0 :=
  box27686_31_gram239_run0_eq

private def box27686_31_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram239_run0 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram239_left : Option (Grid 12) := box27686_31_gram239_leftRows.map Grid.ofRows
private theorem box27686_31_gram239_left_eq : splitChild? row27686Orientation.signs box27686_31_gram239_run0 0 0 1 7 (-129777663727699) false = box27686_31_gram239_left := by decide +kernel

private def box27686_31_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram239_run0 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram239_right : Option (Grid 12) := box27686_31_gram239_rightRows.map Grid.ofRows
private theorem box27686_31_gram239_right_eq : splitChild? row27686Orientation.signs box27686_31_gram239_run0 0 0 1 7 (-129777663727699) true = box27686_31_gram239_right := by decide +kernel

private def box27686_31_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram239_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b852b6b265b783ba73b573b781a341a490b3a9a9b8b7a8b1988173ba81a940b1988793b19398739173817390739740b39887a387939873527390735371a341a041403132709840974087a38493907375a1a4718471a371437132717031))).map Grid.toRows)
private def box27686_31_gram240_run0 : Option (Grid 12) := box27686_31_gram240_run0Rows.map Grid.ofRows
private theorem box27686_31_gram240_run0_eq : (box27686_31_gram239_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b852b6b265b783ba73b573b781a341a490b3a9a9b8b7a8b1988173ba81a940b1988793b19398739173817390739740b39887a387939873527390735371a341a041403132709840974087a38493907375a1a4718471a371437132717031)) = box27686_31_gram240_run0 := by decide +kernel

private def box27686_31_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram240_run0.bind (run row27686Orientation.signs 21 0x52b6b265b573b273b753b3a9a9b852b6b265b783ba73b573b781a341a490b3a9a9b8b7a8b1988173ba81))).map Grid.toRows)
private def box27686_31_gram240_run32 : Option (Grid 12) := box27686_31_gram240_run32Rows.map Grid.ofRows
private theorem box27686_31_gram240_run32_eq : (box27686_31_gram240_run0.bind (run row27686Orientation.signs 21 0x52b6b265b573b273b753b3a9a9b852b6b265b783ba73b573b781a341a490b3a9a9b8b7a8b1988173ba81)) = box27686_31_gram240_run32 := by decide +kernel

private theorem box27686_31_gram240_run : box27686_31_gram239_left.bind (run row27686Orientation.signs 53 0x52b6b265b573b273b753b3a9a9b852b6b265b783ba73b573b781a341a490b3a9a9b8b7a8b1988173ba81a940b1988793b19398739173817390739740b39887a387939873527390735371a341a041403132709840974087a38493907375a1a4718471a371437132717031) = box27686_31_gram240_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b265b573b273b753b3a9a9b852b6b265b783ba73b573b781a341a490b3a9a9b8b7a8b1988173ba81a940b1988793b19398739173817390739740b39887a387939873527390735371a341a041403132709840974087a38493907375a1a4718471a371437132717031 box27686_31_gram240_run0_eq (box27686_31_gram240_run32_eq)

def box27686_31_gram240 : Tree 12 := .close 53 0x52b6b265b573b273b753b3a9a9b852b6b265b783ba73b573b781a341a490b3a9a9b8b7a8b1988173ba81a940b1988793b19398739173817390739740b39887a387939873527390735371a341a041403132709840974087a38493907375a1a4718471a371437132717031
private theorem box27686_31_gram240_checked : box27686_31_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram239_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram240_run (by decide +kernel)

private def box27686_31_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram239_right.bind (run row27686Orientation.signs 20 0x9740b398879398739073a0515031974087a387935371a34140319840849375a1a471847143717031))).map Grid.toRows)
private def box27686_31_gram241_run0 : Option (Grid 12) := box27686_31_gram241_run0Rows.map Grid.ofRows
private theorem box27686_31_gram241_run0_eq : (box27686_31_gram239_right.bind (run row27686Orientation.signs 20 0x9740b398879398739073a0515031974087a387935371a34140319840849375a1a471847143717031)) = box27686_31_gram241_run0 := by decide +kernel

private theorem box27686_31_gram241_run : box27686_31_gram239_right.bind (run row27686Orientation.signs 20 0x9740b398879398739073a0515031974087a387935371a34140319840849375a1a471847143717031) = box27686_31_gram241_run0 :=
  box27686_31_gram241_run0_eq

private def box27686_31_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram241_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram241_left : Option (Grid 12) := box27686_31_gram241_leftRows.map Grid.ofRows
private theorem box27686_31_gram241_left_eq : splitChild? row27686Orientation.signs box27686_31_gram241_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram241_left := by decide +kernel

private def box27686_31_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram241_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram241_right : Option (Grid 12) := box27686_31_gram241_rightRows.map Grid.ofRows
private theorem box27686_31_gram241_right_eq : splitChild? row27686Orientation.signs box27686_31_gram241_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram241_right := by decide +kernel

private def box27686_31_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram241_left.bind (run row27686Orientation.signs 32 0xb7535372b562b352b732b3a9a9b852b6b265b573b273ba81b781a940b3a9a9b8b7a8b19887a387939873527391738173ba81a34140313270a9409740b19887a3b193987391738173a073907343717031))).map Grid.toRows)
private def box27686_31_gram242_run0 : Option (Grid 12) := box27686_31_gram242_run0Rows.map Grid.ofRows
private theorem box27686_31_gram242_run0_eq : (box27686_31_gram241_left.bind (run row27686Orientation.signs 32 0xb7535372b562b352b732b3a9a9b852b6b265b573b273ba81b781a940b3a9a9b8b7a8b19887a387939873527391738173ba81a34140313270a9409740b19887a3b193987391738173a073907343717031)) = box27686_31_gram242_run0 := by decide +kernel

private def box27686_31_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram242_run0.bind (run row27686Orientation.signs 8 0xb7535372b562b352b732b3a9a9b852b6))).map Grid.toRows)
private def box27686_31_gram242_run32 : Option (Grid 12) := box27686_31_gram242_run32Rows.map Grid.ofRows
private theorem box27686_31_gram242_run32_eq : (box27686_31_gram242_run0.bind (run row27686Orientation.signs 8 0xb7535372b562b352b732b3a9a9b852b6)) = box27686_31_gram242_run32 := by decide +kernel

private theorem box27686_31_gram242_run : box27686_31_gram241_left.bind (run row27686Orientation.signs 40 0xb7535372b562b352b732b3a9a9b852b6b265b573b273ba81b781a940b3a9a9b8b7a8b19887a387939873527391738173ba81a34140313270a9409740b19887a3b193987391738173a073907343717031) = box27686_31_gram242_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb7535372b562b352b732b3a9a9b852b6b265b573b273ba81b781a940b3a9a9b8b7a8b19887a387939873527391738173ba81a34140313270a9409740b19887a3b193987391738173a073907343717031 box27686_31_gram242_run0_eq (box27686_31_gram242_run32_eq)

def box27686_31_gram242 : Tree 12 := .close 40 0xb7535372b562b352b732b3a9a9b852b6b265b573b273ba81b781a940b3a9a9b8b7a8b19887a387939873527391738173ba81a34140313270a9409740b19887a3b193987391738173a073907343717031
private theorem box27686_31_gram242_checked : box27686_31_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram241_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram242_run (by decide +kernel)

private def box27686_31_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram241_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b19887939873ba81a9409740b19887a3b1939873527391738173a0739073a34140313270974043717031))).map Grid.toRows)
private def box27686_31_gram243_run0 : Option (Grid 12) := box27686_31_gram243_run0Rows.map Grid.ofRows
private theorem box27686_31_gram243_run0_eq : (box27686_31_gram241_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b19887939873ba81a9409740b19887a3b1939873527391738173a0739073a34140313270974043717031)) = box27686_31_gram243_run0 := by decide +kernel

private theorem box27686_31_gram243_run : box27686_31_gram241_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b19887939873ba81a9409740b19887a3b1939873527391738173a0739073a34140313270974043717031) = box27686_31_gram243_run0 :=
  box27686_31_gram243_run0_eq

def box27686_31_gram243 : Tree 12 := .close 29 0x52b6b265b573b273b781b3a9a9b8b7a8b19887939873ba81a9409740b19887a3b1939873527391738173a0739073a34140313270974043717031
private theorem box27686_31_gram243_checked : box27686_31_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram241_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram243_run (by decide +kernel)

def box27686_31_gram241 : Tree 12 := .split 20 0x9740b398879398739073a0515031974087a387935371a34140319840849375a1a471847143717031 3 7 (-7054349415458) box27686_31_gram242 box27686_31_gram243
private theorem box27686_31_gram241_checked : box27686_31_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram239_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram241_run box27686_31_gram241_left_eq box27686_31_gram241_right_eq box27686_31_gram242_checked box27686_31_gram243_checked

def box27686_31_gram239 : Tree 12 := .split 10 0x84a7879398a387a3a341a940a073a471a051a341 1 7 (-129777663727699) box27686_31_gram240 box27686_31_gram241
private theorem box27686_31_gram239_checked : box27686_31_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram239_run box27686_31_gram239_left_eq box27686_31_gram239_right_eq box27686_31_gram240_checked box27686_31_gram241_checked

private def box27686_31_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram238_right.bind (run row27686Orientation.signs 14 0x984084938471984084a787a380a3849387a180a1a051a341a0419870))).map Grid.toRows)
private def box27686_31_gram244_run0 : Option (Grid 12) := box27686_31_gram244_run0Rows.map Grid.ofRows
private theorem box27686_31_gram244_run0_eq : (box27686_31_gram238_right.bind (run row27686Orientation.signs 14 0x984084938471984084a787a380a3849387a180a1a051a341a0419870)) = box27686_31_gram244_run0 := by decide +kernel

private theorem box27686_31_gram244_run : box27686_31_gram238_right.bind (run row27686Orientation.signs 14 0x984084938471984084a787a380a3849387a180a1a051a341a0419870) = box27686_31_gram244_run0 :=
  box27686_31_gram244_run0_eq

private def box27686_31_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram244_run0 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram244_left : Option (Grid 12) := box27686_31_gram244_leftRows.map Grid.ofRows
private theorem box27686_31_gram244_left_eq : splitChild? row27686Orientation.signs box27686_31_gram244_run0 0 0 1 7 (-129777663727699) false = box27686_31_gram244_left := by decide +kernel

private def box27686_31_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram244_run0 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram244_right : Option (Grid 12) := box27686_31_gram244_rightRows.map Grid.ofRows
private theorem box27686_31_gram244_right_eq : splitChild? row27686Orientation.signs box27686_31_gram244_run0 0 0 1 7 (-129777663727699) true = box27686_31_gram244_right := by decide +kernel

private def box27686_31_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram244_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b1939873527391739073a05150319740b39898735371a34140313270974087a381a3907375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram245_run0 : Option (Grid 12) := box27686_31_gram245_run0Rows.map Grid.ofRows
private theorem box27686_31_gram245_run0_eq : (box27686_31_gram244_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b1939873527391739073a05150319740b39898735371a34140313270974087a381a3907375a1a471a37143717031)) = box27686_31_gram245_run0 := by decide +kernel

private def box27686_31_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram245_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b753))).map Grid.toRows)
private def box27686_31_gram245_run32 : Option (Grid 12) := box27686_31_gram245_run32Rows.map Grid.ofRows
private theorem box27686_31_gram245_run32_eq : (box27686_31_gram245_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b753)) = box27686_31_gram245_run32 := by decide +kernel

private theorem box27686_31_gram245_run : box27686_31_gram244_left.bind (run row27686Orientation.signs 37 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b1939873527391739073a05150319740b39898735371a34140313270974087a381a3907375a1a471a37143717031) = box27686_31_gram245_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b1939873527391739073a05150319740b39898735371a34140313270974087a381a3907375a1a471a37143717031 box27686_31_gram245_run0_eq (box27686_31_gram245_run32_eq)

def box27686_31_gram245 : Tree 12 := .close 37 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b1939873527391739073a05150319740b39898735371a34140313270974087a381a3907375a1a471a37143717031
private theorem box27686_31_gram245_checked : box27686_31_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram244_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram245_run (by decide +kernel)

private def box27686_31_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram244_right.bind (run row27686Orientation.signs 32 0x71b9b1a5b7a3ba93b793b193b573b791b397b1a5b375b7a3ba93b793b193b573b732b3a9b375b265b573b732a940b3a952b6b265b57352739173907332a0a94052b6b375b265917497a390a3b783b573a2735273b3a9a9b8b7a8ba81b781b1988793b1939873a9409740b398987391739073974087a375a381a35371a341a04140313270a073907375a1a47143717031))).map Grid.toRows)
private def box27686_31_gram246_run0 : Option (Grid 12) := box27686_31_gram246_run0Rows.map Grid.ofRows
private theorem box27686_31_gram246_run0_eq : (box27686_31_gram244_right.bind (run row27686Orientation.signs 32 0x71b9b1a5b7a3ba93b793b193b573b791b397b1a5b375b7a3ba93b793b193b573b732b3a9b375b265b573b732a940b3a952b6b265b57352739173907332a0a94052b6b375b265917497a390a3b783b573a2735273b3a9a9b8b7a8ba81b781b1988793b1939873a9409740b398987391739073974087a375a381a35371a341a04140313270a073907375a1a47143717031)) = box27686_31_gram246_run0 := by decide +kernel

private def box27686_31_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram246_run0.bind (run row27686Orientation.signs 32 0x71b9b1a5b7a3ba93b793b193b573b791b397b1a5b375b7a3ba93b793b193b573b732b3a9b375b265b573b732a940b3a952b6b265b57352739173907332a0a94052b6b375b265917497a390a3b783b573))).map Grid.toRows)
private def box27686_31_gram246_run32 : Option (Grid 12) := box27686_31_gram246_run32Rows.map Grid.ofRows
private theorem box27686_31_gram246_run32_eq : (box27686_31_gram246_run0.bind (run row27686Orientation.signs 32 0x71b9b1a5b7a3ba93b793b193b573b791b397b1a5b375b7a3ba93b793b193b573b732b3a9b375b265b573b732a940b3a952b6b265b57352739173907332a0a94052b6b375b265917497a390a3b783b573)) = box27686_31_gram246_run32 := by decide +kernel

private def box27686_31_gram246_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram246_run32.bind (run row27686Orientation.signs 8 0x71b9b1a5b7a3ba93b793b193b573b791))).map Grid.toRows)
private def box27686_31_gram246_run64 : Option (Grid 12) := box27686_31_gram246_run64Rows.map Grid.ofRows
private theorem box27686_31_gram246_run64_eq : (box27686_31_gram246_run32.bind (run row27686Orientation.signs 8 0x71b9b1a5b7a3ba93b793b193b573b791)) = box27686_31_gram246_run64 := by decide +kernel

private theorem box27686_31_gram246_run : box27686_31_gram244_right.bind (run row27686Orientation.signs 72 0x71b9b1a5b7a3ba93b793b193b573b791b397b1a5b375b7a3ba93b793b193b573b732b3a9b375b265b573b732a940b3a952b6b265b57352739173907332a0a94052b6b375b265917497a390a3b783b573a2735273b3a9a9b8b7a8ba81b781b1988793b1939873a9409740b398987391739073974087a375a381a35371a341a04140313270a073907375a1a47143717031) = box27686_31_gram246_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x71b9b1a5b7a3ba93b793b193b573b791b397b1a5b375b7a3ba93b793b193b573b732b3a9b375b265b573b732a940b3a952b6b265b57352739173907332a0a94052b6b375b265917497a390a3b783b573a2735273b3a9a9b8b7a8ba81b781b1988793b1939873a9409740b398987391739073974087a375a381a35371a341a04140313270a073907375a1a47143717031 box27686_31_gram246_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x71b9b1a5b7a3ba93b793b193b573b791b397b1a5b375b7a3ba93b793b193b573b732b3a9b375b265b573b732a940b3a952b6b265b57352739173907332a0a94052b6b375b265917497a390a3b783b573 box27686_31_gram246_run32_eq (box27686_31_gram246_run64_eq))

def box27686_31_gram246 : Tree 12 := .close 72 0x71b9b1a5b7a3ba93b793b193b573b791b397b1a5b375b7a3ba93b793b193b573b732b3a9b375b265b573b732a940b3a952b6b265b57352739173907332a0a94052b6b375b265917497a390a3b783b573a2735273b3a9a9b8b7a8ba81b781b1988793b1939873a9409740b398987391739073974087a375a381a35371a341a04140313270a073907375a1a47143717031
private theorem box27686_31_gram246_checked : box27686_31_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram244_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram246_run (by decide +kernel)

def box27686_31_gram244 : Tree 12 := .split 14 0x984084938471984084a787a380a3849387a180a1a051a341a0419870 1 7 (-129777663727699) box27686_31_gram245 box27686_31_gram246
private theorem box27686_31_gram244_checked : box27686_31_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram238_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram244_run box27686_31_gram244_left_eq box27686_31_gram244_right_eq box27686_31_gram245_checked box27686_31_gram246_checked

def box27686_31_gram238 : Tree 12 := .split 5 0x8073974087a350737031 1 10 (153676122173985) box27686_31_gram239 box27686_31_gram244
private theorem box27686_31_gram238_checked : box27686_31_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram228_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram238_run box27686_31_gram238_left_eq box27686_31_gram238_right_eq box27686_31_gram239_checked box27686_31_gram244_checked

def box27686_31_gram228 : Tree 12 := .split 6 0xa341973140319143a4714371 3 7 (-12912544200996) box27686_31_gram229 box27686_31_gram238
theorem box27686_31_gram228_checked : box27686_31_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram216_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram228_run box27686_31_gram228_left_eq box27686_31_gram228_right_eq box27686_31_gram229_checked box27686_31_gram238_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
