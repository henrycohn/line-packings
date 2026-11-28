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
private theorem box27686_27_gram2044_run : box27686_27_gram2020_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2020_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2020_right

private def box27686_27_gram2044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2020_right 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2044_left : Option (Grid 12) := box27686_27_gram2044_leftRows.map Grid.ofRows
private theorem box27686_27_gram2044_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2020_right 0 0 1 10 (129890654105473) false = box27686_27_gram2044_left := by decide +kernel

private def box27686_27_gram2044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2020_right 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2044_right : Option (Grid 12) := box27686_27_gram2044_rightRows.map Grid.ofRows
private theorem box27686_27_gram2044_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2020_right 0 0 1 10 (129890654105473) true = box27686_27_gram2044_right := by decide +kernel

private def box27686_27_gram2045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2044_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_27_gram2045_run0 : Option (Grid 12) := box27686_27_gram2045_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2045_run0_eq : (box27686_27_gram2044_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_27_gram2045_run0 := by decide +kernel

private theorem box27686_27_gram2045_run : box27686_27_gram2044_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_27_gram2045_run0 :=
  box27686_27_gram2045_run0_eq

private def box27686_27_gram2045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2045_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2045_left : Option (Grid 12) := box27686_27_gram2045_leftRows.map Grid.ofRows
private theorem box27686_27_gram2045_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2045_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2045_left := by decide +kernel

private def box27686_27_gram2045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2045_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2045_right : Option (Grid 12) := box27686_27_gram2045_rightRows.map Grid.ofRows
private theorem box27686_27_gram2045_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2045_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2045_right := by decide +kernel

private def box27686_27_gram2046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2045_left.bind (run row27686Orientation.signs 19 0x5273705150415031984080736372547153714031327084a7a67587a375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram2046_run0 : Option (Grid 12) := box27686_27_gram2046_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2046_run0_eq : (box27686_27_gram2045_left.bind (run row27686Orientation.signs 19 0x5273705150415031984080736372547153714031327084a7a67587a375a1a471a37143717031)) = box27686_27_gram2046_run0 := by decide +kernel

private theorem box27686_27_gram2046_run : box27686_27_gram2045_left.bind (run row27686Orientation.signs 19 0x5273705150415031984080736372547153714031327084a7a67587a375a1a471a37143717031) = box27686_27_gram2046_run0 :=
  box27686_27_gram2046_run0_eq

private def box27686_27_gram2046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2046_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram2046_left : Option (Grid 12) := box27686_27_gram2046_leftRows.map Grid.ofRows
private theorem box27686_27_gram2046_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2046_run0 0 0 3 7 (38196065456498) false = box27686_27_gram2046_left := by decide +kernel

private def box27686_27_gram2046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2046_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram2046_right : Option (Grid 12) := box27686_27_gram2046_rightRows.map Grid.ofRows
private theorem box27686_27_gram2046_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2046_run0 0 0 3 7 (38196065456498) true = box27686_27_gram2046_right := by decide +kernel

private def box27686_27_gram2047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2046_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671862176219840974086b996b861a5967184717051a621862198409740914061a59783a273827352738173217380735073a6537653635287a1847197313270984087a384935273817391439043a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2047_run0 : Option (Grid 12) := box27686_27_gram2047_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2047_run0_eq : (box27686_27_gram2046_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671862176219840974086b996b861a5967184717051a621862198409740914061a59783a273827352738173217380735073a6537653635287a1847197313270984087a384935273817391439043a3715371437170313270)) = box27686_27_gram2047_run0 := by decide +kernel

private def box27686_27_gram2047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2047_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b663529671862176219840974086b996b861a5967184717051a621))).map Grid.toRows)
private def box27686_27_gram2047_run32 : Option (Grid 12) := box27686_27_gram2047_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2047_run32_eq : (box27686_27_gram2047_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b663529671862176219840974086b996b861a5967184717051a621)) = box27686_27_gram2047_run32 := by decide +kernel

private theorem box27686_27_gram2047_run : box27686_27_gram2046_left.bind (run row27686Orientation.signs 49 0x63b996b8b39898b663529671862176219840974086b996b861a5967184717051a621862198409740914061a59783a273827352738173217380735073a6537653635287a1847197313270984087a384935273817391439043a3715371437170313270) = box27686_27_gram2047_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b663529671862176219840974086b996b861a5967184717051a621862198409740914061a59783a273827352738173217380735073a6537653635287a1847197313270984087a384935273817391439043a3715371437170313270 box27686_27_gram2047_run0_eq (box27686_27_gram2047_run32_eq)

def box27686_27_gram2047 : Tree 12 := .close 49 0x63b996b8b39898b663529671862176219840974086b996b861a5967184717051a621862198409740914061a59783a273827352738173217380735073a6537653635287a1847197313270984087a384935273817391439043a3715371437170313270
private theorem box27686_27_gram2047_checked : box27686_27_gram2047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2046_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2047_run (by decide +kernel)

private def box27686_27_gram2048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2046_right.bind (run row27686Orientation.signs 32 0x409898b6967184718621762186b996b861a598a396a381939671a6218621a94098409740914061a59783a273827381732173a073807376539043635287a18471705197314031a6213270984061a587a38493a983a2735273817321735073a65391436352a37163715371437170313270))).map Grid.toRows)
private def box27686_27_gram2048_run0 : Option (Grid 12) := box27686_27_gram2048_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2048_run0_eq : (box27686_27_gram2046_right.bind (run row27686Orientation.signs 32 0x409898b6967184718621762186b996b861a598a396a381939671a6218621a94098409740914061a59783a273827381732173a073807376539043635287a18471705197314031a6213270984061a587a38493a983a2735273817321735073a65391436352a37163715371437170313270)) = box27686_27_gram2048_run0 := by decide +kernel

private def box27686_27_gram2048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2048_run0.bind (run row27686Orientation.signs 24 0x409898b6967184718621762186b996b861a598a396a381939671a6218621a94098409740914061a59783a27382738173))).map Grid.toRows)
private def box27686_27_gram2048_run32 : Option (Grid 12) := box27686_27_gram2048_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2048_run32_eq : (box27686_27_gram2048_run0.bind (run row27686Orientation.signs 24 0x409898b6967184718621762186b996b861a598a396a381939671a6218621a94098409740914061a59783a27382738173)) = box27686_27_gram2048_run32 := by decide +kernel

private theorem box27686_27_gram2048_run : box27686_27_gram2046_right.bind (run row27686Orientation.signs 56 0x409898b6967184718621762186b996b861a598a396a381939671a6218621a94098409740914061a59783a273827381732173a073807376539043635287a18471705197314031a6213270984061a587a38493a983a2735273817321735073a65391436352a37163715371437170313270) = box27686_27_gram2048_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x409898b6967184718621762186b996b861a598a396a381939671a6218621a94098409740914061a59783a273827381732173a073807376539043635287a18471705197314031a6213270984061a587a38493a983a2735273817321735073a65391436352a37163715371437170313270 box27686_27_gram2048_run0_eq (box27686_27_gram2048_run32_eq)

def box27686_27_gram2048 : Tree 12 := .close 56 0x409898b6967184718621762186b996b861a598a396a381939671a6218621a94098409740914061a59783a273827381732173a073807376539043635287a18471705197314031a6213270984061a587a38493a983a2735273817321735073a65391436352a37163715371437170313270
private theorem box27686_27_gram2048_checked : box27686_27_gram2048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2046_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2048_run (by decide +kernel)

def box27686_27_gram2046 : Tree 12 := .split 19 0x5273705150415031984080736372547153714031327084a7a67587a375a1a471a37143717031 3 7 (38196065456498) box27686_27_gram2047 box27686_27_gram2048
private theorem box27686_27_gram2046_checked : box27686_27_gram2046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2045_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2046_run box27686_27_gram2046_left_eq box27686_27_gram2046_right_eq box27686_27_gram2047_checked box27686_27_gram2048_checked

private def box27686_27_gram2049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2045_right.bind (run row27686Orientation.signs 13 0x52732173637253714031327087a387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram2049_run0 : Option (Grid 12) := box27686_27_gram2049_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2049_run0_eq : (box27686_27_gram2045_right.bind (run row27686Orientation.signs 13 0x52732173637253714031327087a387a175a1a471a37143717031)) = box27686_27_gram2049_run0 := by decide +kernel

private theorem box27686_27_gram2049_run : box27686_27_gram2045_right.bind (run row27686Orientation.signs 13 0x52732173637253714031327087a387a175a1a471a37143717031) = box27686_27_gram2049_run0 :=
  box27686_27_gram2049_run0_eq

private def box27686_27_gram2049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2049_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram2049_left : Option (Grid 12) := box27686_27_gram2049_leftRows.map Grid.ofRows
private theorem box27686_27_gram2049_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2049_run0 0 0 3 7 (38196065456498) false = box27686_27_gram2049_left := by decide +kernel

private def box27686_27_gram2049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2049_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram2049_right : Option (Grid 12) := box27686_27_gram2049_rightRows.map Grid.ofRows
private theorem box27686_27_gram2049_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2049_run0 0 0 3 7 (38196065456498) true = box27686_27_gram2049_right := by decide +kernel

private def box27686_27_gram2050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2049_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671862176219840321086b996b861a590a382732173967184719731a62186217621a94098409140321061a58493a27382735273817321738073a653765391439043635287a1847140319840321084a787a3527381732173a0738073a3715371437170313210))).map Grid.toRows)
private def box27686_27_gram2050_run0 : Option (Grid 12) := box27686_27_gram2050_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2050_run0_eq : (box27686_27_gram2049_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671862176219840321086b996b861a590a382732173967184719731a62186217621a94098409140321061a58493a27382735273817321738073a653765391439043635287a1847140319840321084a787a3527381732173a0738073a3715371437170313210)) = box27686_27_gram2050_run0 := by decide +kernel

private def box27686_27_gram2050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2050_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b663529671862176219840321086b996b861a590a382732173967184719731a62186217621a9409840))).map Grid.toRows)
private def box27686_27_gram2050_run32 : Option (Grid 12) := box27686_27_gram2050_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2050_run32_eq : (box27686_27_gram2050_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b663529671862176219840321086b996b861a590a382732173967184719731a62186217621a9409840)) = box27686_27_gram2050_run32 := by decide +kernel

private theorem box27686_27_gram2050_run : box27686_27_gram2049_left.bind (run row27686Orientation.signs 56 0x63b996b8b39898b663529671862176219840321086b996b861a590a382732173967184719731a62186217621a94098409140321061a58493a27382735273817321738073a653765391439043635287a1847140319840321084a787a3527381732173a0738073a3715371437170313210) = box27686_27_gram2050_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b663529671862176219840321086b996b861a590a382732173967184719731a62186217621a94098409140321061a58493a27382735273817321738073a653765391439043635287a1847140319840321084a787a3527381732173a0738073a3715371437170313210 box27686_27_gram2050_run0_eq (box27686_27_gram2050_run32_eq)

def box27686_27_gram2050 : Tree 12 := .close 56 0x63b996b8b39898b663529671862176219840321086b996b861a590a382732173967184719731a62186217621a94098409140321061a58493a27382735273817321738073a653765391439043635287a1847140319840321084a787a3527381732173a0738073a3715371437170313210
private theorem box27686_27_gram2050_checked : box27686_27_gram2050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2049_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2050_run (by decide +kernel)

private def box27686_27_gram2051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2049_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66352967186217621984086b996b861a5827352738173217387a1967184719731a6218621762198409140321061a58493a273827381732173807376539143904387a184714031a6213270984084a743a761a587a3a273817321738073a6536352a37170313210))).map Grid.toRows)
private def box27686_27_gram2051_run0 : Option (Grid 12) := box27686_27_gram2051_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2051_run0_eq : (box27686_27_gram2049_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66352967186217621984086b996b861a5827352738173217387a1967184719731a6218621762198409140321061a58493a273827381732173807376539143904387a184714031a6213270984084a743a761a587a3a273817321738073a6536352a37170313210)) = box27686_27_gram2051_run0 := by decide +kernel

private def box27686_27_gram2051_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2051_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b66352967186217621984086b996b861a5827352738173217387a1967184719731a62186217621))).map Grid.toRows)
private def box27686_27_gram2051_run32 : Option (Grid 12) := box27686_27_gram2051_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2051_run32_eq : (box27686_27_gram2051_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b66352967186217621984086b996b861a5827352738173217387a1967184719731a62186217621)) = box27686_27_gram2051_run32 := by decide +kernel

private theorem box27686_27_gram2051_run : box27686_27_gram2049_right.bind (run row27686Orientation.signs 55 0x63b996b8b39898b66352967186217621984086b996b861a5827352738173217387a1967184719731a6218621762198409140321061a58493a273827381732173807376539143904387a184714031a6213270984084a743a761a587a3a273817321738073a6536352a37170313210) = box27686_27_gram2051_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b66352967186217621984086b996b861a5827352738173217387a1967184719731a6218621762198409140321061a58493a273827381732173807376539143904387a184714031a6213270984084a743a761a587a3a273817321738073a6536352a37170313210 box27686_27_gram2051_run0_eq (box27686_27_gram2051_run32_eq)

def box27686_27_gram2051 : Tree 12 := .close 55 0x63b996b8b39898b66352967186217621984086b996b861a5827352738173217387a1967184719731a6218621762198409140321061a58493a273827381732173807376539143904387a184714031a6213270984084a743a761a587a3a273817321738073a6536352a37170313210
private theorem box27686_27_gram2051_checked : box27686_27_gram2051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2049_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2051_run (by decide +kernel)

def box27686_27_gram2049 : Tree 12 := .split 13 0x52732173637253714031327087a387a175a1a471a37143717031 3 7 (38196065456498) box27686_27_gram2050 box27686_27_gram2051
private theorem box27686_27_gram2049_checked : box27686_27_gram2049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2045_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2049_run box27686_27_gram2049_left_eq box27686_27_gram2049_right_eq box27686_27_gram2050_checked box27686_27_gram2051_checked

def box27686_27_gram2045 : Tree 12 := .split 1 0x87a1 1 7 (-61789466856046) box27686_27_gram2046 box27686_27_gram2049
private theorem box27686_27_gram2045_checked : box27686_27_gram2045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2044_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2045_run box27686_27_gram2045_left_eq box27686_27_gram2045_right_eq box27686_27_gram2046_checked box27686_27_gram2049_checked

private def box27686_27_gram2052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2044_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_27_gram2052_run0 : Option (Grid 12) := box27686_27_gram2052_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2052_run0_eq : (box27686_27_gram2044_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_27_gram2052_run0 := by decide +kernel

private theorem box27686_27_gram2052_run : box27686_27_gram2044_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_27_gram2052_run0 :=
  box27686_27_gram2052_run0_eq

private def box27686_27_gram2052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2052_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2052_left : Option (Grid 12) := box27686_27_gram2052_leftRows.map Grid.ofRows
private theorem box27686_27_gram2052_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2052_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2052_left := by decide +kernel

private def box27686_27_gram2052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2052_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2052_right : Option (Grid 12) := box27686_27_gram2052_rightRows.map Grid.ofRows
private theorem box27686_27_gram2052_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2052_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2052_right := by decide +kernel

private def box27686_27_gram2053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2052_left.bind (run row27686Orientation.signs 12 0x527363727051504150314031327075a1a471547153717031))).map Grid.toRows)
private def box27686_27_gram2053_run0 : Option (Grid 12) := box27686_27_gram2053_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2053_run0_eq : (box27686_27_gram2052_left.bind (run row27686Orientation.signs 12 0x527363727051504150314031327075a1a471547153717031)) = box27686_27_gram2053_run0 := by decide +kernel

private theorem box27686_27_gram2053_run : box27686_27_gram2052_left.bind (run row27686Orientation.signs 12 0x527363727051504150314031327075a1a471547153717031) = box27686_27_gram2053_run0 :=
  box27686_27_gram2053_run0_eq

private def box27686_27_gram2053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2053_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram2053_left : Option (Grid 12) := box27686_27_gram2053_leftRows.map Grid.ofRows
private theorem box27686_27_gram2053_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2053_run0 0 0 3 7 (38196065456498) false = box27686_27_gram2053_left := by decide +kernel

private def box27686_27_gram2053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2053_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram2053_right : Option (Grid 12) := box27686_27_gram2053_rightRows.map Grid.ofRows
private theorem box27686_27_gram2053_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2053_run0 0 0 3 7 (38196065456498) true = box27686_27_gram2053_right := by decide +kernel

private def box27686_27_gram2054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2053_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a6219840974061a590a384939731a621a940984061a5a27321738073a653765391436352a05150314031327084a743a787a3a371537143717031))).map Grid.toRows)
private def box27686_27_gram2054_run0 : Option (Grid 12) := box27686_27_gram2054_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2054_run0_eq : (box27686_27_gram2053_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a6219840974061a590a384939731a621a940984061a5a27321738073a653765391436352a05150314031327084a743a787a3a371537143717031)) = box27686_27_gram2054_run0 := by decide +kernel

private def box27686_27_gram2054_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2054_run0.bind (run row27686Orientation.signs 2 0x61a5a621))).map Grid.toRows)
private def box27686_27_gram2054_run32 : Option (Grid 12) := box27686_27_gram2054_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2054_run32_eq : (box27686_27_gram2054_run0.bind (run row27686Orientation.signs 2 0x61a5a621)) = box27686_27_gram2054_run32 := by decide +kernel

private theorem box27686_27_gram2054_run : box27686_27_gram2053_left.bind (run row27686Orientation.signs 34 0x61a5a62161a5a62161a5a6219840974061a590a384939731a621a940984061a5a27321738073a653765391436352a05150314031327084a743a787a3a371537143717031) = box27686_27_gram2054_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a5a62161a5a62161a5a6219840974061a590a384939731a621a940984061a5a27321738073a653765391436352a05150314031327084a743a787a3a371537143717031 box27686_27_gram2054_run0_eq (box27686_27_gram2054_run32_eq)

private def box27686_27_gram2054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2054_run32 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2054_left : Option (Grid 12) := box27686_27_gram2054_leftRows.map Grid.ofRows
private theorem box27686_27_gram2054_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2054_run32 0 0 1 10 (135538463514766) false = box27686_27_gram2054_left := by decide +kernel

private def box27686_27_gram2054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2054_run32 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2054_right : Option (Grid 12) := box27686_27_gram2054_rightRows.map Grid.ofRows
private theorem box27686_27_gram2054_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2054_run32 0 0 1 10 (135538463514766) true = box27686_27_gram2054_right := by decide +kernel

private def box27686_27_gram2055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2054_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b686a561a59873857382738173967153719731a621762198409740914086b984a761a587a390a3a27387a175a19671a371a051a341a6217621))).map Grid.toRows)
private def box27686_27_gram2055_run0 : Option (Grid 12) := box27686_27_gram2055_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2055_run0_eq : (box27686_27_gram2054_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b686a561a59873857382738173967153719731a621762198409740914086b984a761a587a390a3a27387a175a19671a371a051a341a6217621)) = box27686_27_gram2055_run0 := by decide +kernel

private def box27686_27_gram2055_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2055_run0.bind (run row27686Orientation.signs 1 0x8162))).map Grid.toRows)
private def box27686_27_gram2055_run32 : Option (Grid 12) := box27686_27_gram2055_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2055_run32_eq : (box27686_27_gram2055_run0.bind (run row27686Orientation.signs 1 0x8162)) = box27686_27_gram2055_run32 := by decide +kernel

private theorem box27686_27_gram2055_run : box27686_27_gram2054_left.bind (run row27686Orientation.signs 33 0x8162826186b996b898b686a561a59873857382738173967153719731a621762198409740914086b984a761a587a390a3a27387a175a19671a371a051a341a6217621) = box27686_27_gram2055_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8162826186b996b898b686a561a59873857382738173967153719731a621762198409740914086b984a761a587a390a3a27387a175a19671a371a051a341a6217621 box27686_27_gram2055_run0_eq (box27686_27_gram2055_run32_eq)

def box27686_27_gram2055 : Tree 12 := .close 33 0x8162826186b996b898b686a561a59873857382738173967153719731a621762198409740914086b984a761a587a390a3a27387a175a19671a371a051a341a6217621
private theorem box27686_27_gram2055_checked : box27686_27_gram2055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2054_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2055_run (by decide +kernel)

private def box27686_27_gram2056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2054_right.bind (run row27686Orientation.signs 29 0x96b898b696719731862186b961a5987382738173914387a196719731a621762198409740914084a743a761a587a390a380a3a273a073a471a371))).map Grid.toRows)
private def box27686_27_gram2056_run0 : Option (Grid 12) := box27686_27_gram2056_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2056_run0_eq : (box27686_27_gram2054_right.bind (run row27686Orientation.signs 29 0x96b898b696719731862186b961a5987382738173914387a196719731a621762198409740914084a743a761a587a390a380a3a273a073a471a371)) = box27686_27_gram2056_run0 := by decide +kernel

private theorem box27686_27_gram2056_run : box27686_27_gram2054_right.bind (run row27686Orientation.signs 29 0x96b898b696719731862186b961a5987382738173914387a196719731a621762198409740914084a743a761a587a390a380a3a273a073a471a371) = box27686_27_gram2056_run0 :=
  box27686_27_gram2056_run0_eq

def box27686_27_gram2056 : Tree 12 := .close 29 0x96b898b696719731862186b961a5987382738173914387a196719731a621762198409740914084a743a761a587a390a380a3a273a073a471a371
private theorem box27686_27_gram2056_checked : box27686_27_gram2056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2054_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2056_run (by decide +kernel)

def box27686_27_gram2054 : Tree 12 := .split 34 0x61a5a62161a5a62161a5a6219840974061a590a384939731a621a940984061a5a27321738073a653765391436352a05150314031327084a743a787a3a371537143717031 1 10 (135538463514766) box27686_27_gram2055 box27686_27_gram2056
private theorem box27686_27_gram2054_checked : box27686_27_gram2054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2053_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2054_run box27686_27_gram2054_left_eq box27686_27_gram2054_right_eq box27686_27_gram2055_checked box27686_27_gram2056_checked

private def box27686_27_gram2057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2053_right.bind (run row27686Orientation.signs 32 0x218682a3a2738173a3828732826186b996b898b661a59671a62186217621984086b961a5817387a1967197319031a621762198409740914061a5849382a1847197319031a6219840914061a5a27382738173217380734031a621327084a743a761a587a3a2732173a653765391436352a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2057_run0 : Option (Grid 12) := box27686_27_gram2057_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2057_run0_eq : (box27686_27_gram2053_right.bind (run row27686Orientation.signs 32 0x218682a3a2738173a3828732826186b996b898b661a59671a62186217621984086b961a5817387a1967197319031a621762198409740914061a5849382a1847197319031a6219840914061a5a27382738173217380734031a621327084a743a761a587a3a2732173a653765391436352a3715371437170313270)) = box27686_27_gram2057_run0 := by decide +kernel

private def box27686_27_gram2057_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2057_run0.bind (run row27686Orientation.signs 29 0x218682a3a2738173a3828732826186b996b898b661a59671a62186217621984086b961a5817387a1967197319031a621762198409740914061a5))).map Grid.toRows)
private def box27686_27_gram2057_run32 : Option (Grid 12) := box27686_27_gram2057_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2057_run32_eq : (box27686_27_gram2057_run0.bind (run row27686Orientation.signs 29 0x218682a3a2738173a3828732826186b996b898b661a59671a62186217621984086b961a5817387a1967197319031a621762198409740914061a5)) = box27686_27_gram2057_run32 := by decide +kernel

private theorem box27686_27_gram2057_run : box27686_27_gram2053_right.bind (run row27686Orientation.signs 61 0x218682a3a2738173a3828732826186b996b898b661a59671a62186217621984086b961a5817387a1967197319031a621762198409740914061a5849382a1847197319031a6219840914061a5a27382738173217380734031a621327084a743a761a587a3a2732173a653765391436352a3715371437170313270) = box27686_27_gram2057_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x218682a3a2738173a3828732826186b996b898b661a59671a62186217621984086b961a5817387a1967197319031a621762198409740914061a5849382a1847197319031a6219840914061a5a27382738173217380734031a621327084a743a761a587a3a2732173a653765391436352a3715371437170313270 box27686_27_gram2057_run0_eq (box27686_27_gram2057_run32_eq)

def box27686_27_gram2057 : Tree 12 := .close 61 0x218682a3a2738173a3828732826186b996b898b661a59671a62186217621984086b961a5817387a1967197319031a621762198409740914061a5849382a1847197319031a6219840914061a5a27382738173217380734031a621327084a743a761a587a3a2732173a653765391436352a3715371437170313270
private theorem box27686_27_gram2057_checked : box27686_27_gram2057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2053_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2057_run (by decide +kernel)

def box27686_27_gram2053 : Tree 12 := .split 12 0x527363727051504150314031327075a1a471547153717031 3 7 (38196065456498) box27686_27_gram2054 box27686_27_gram2057
private theorem box27686_27_gram2053_checked : box27686_27_gram2053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2052_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2053_run box27686_27_gram2053_left_eq box27686_27_gram2053_right_eq box27686_27_gram2054_checked box27686_27_gram2057_checked

private def box27686_27_gram2058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2052_right.bind (run row27686Orientation.signs 12 0x76a261525031a273527321735371327075a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2058_run0 : Option (Grid 12) := box27686_27_gram2058_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2058_run0_eq : (box27686_27_gram2052_right.bind (run row27686Orientation.signs 12 0x76a261525031a273527321735371327075a1a471a3717031)) = box27686_27_gram2058_run0 := by decide +kernel

private theorem box27686_27_gram2058_run : box27686_27_gram2052_right.bind (run row27686Orientation.signs 12 0x76a261525031a273527321735371327075a1a471a3717031) = box27686_27_gram2058_run0 :=
  box27686_27_gram2058_run0_eq

private def box27686_27_gram2058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2058_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram2058_left : Option (Grid 12) := box27686_27_gram2058_leftRows.map Grid.ofRows
private theorem box27686_27_gram2058_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2058_run0 0 0 3 7 (38196065456498) false = box27686_27_gram2058_left := by decide +kernel

private def box27686_27_gram2058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2058_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram2058_right : Option (Grid 12) := box27686_27_gram2058_rightRows.map Grid.ofRows
private theorem box27686_27_gram2058_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2058_run0 0 0 3 7 (38196065456498) true = box27686_27_gram2058_right := by decide +kernel

private def box27686_27_gram2059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2058_left.bind (run row27686Orientation.signs 29 0x61a5a2732173a621321061a52173a6213210a273217332102173a94032102173914350314031321043a787a32173a0735073a371537143717031))).map Grid.toRows)
private def box27686_27_gram2059_run0 : Option (Grid 12) := box27686_27_gram2059_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2059_run0_eq : (box27686_27_gram2058_left.bind (run row27686Orientation.signs 29 0x61a5a2732173a621321061a52173a6213210a273217332102173a94032102173914350314031321043a787a32173a0735073a371537143717031)) = box27686_27_gram2059_run0 := by decide +kernel

private theorem box27686_27_gram2059_run : box27686_27_gram2058_left.bind (run row27686Orientation.signs 29 0x61a5a2732173a621321061a52173a6213210a273217332102173a94032102173914350314031321043a787a32173a0735073a371537143717031) = box27686_27_gram2059_run0 :=
  box27686_27_gram2059_run0_eq

private def box27686_27_gram2059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2059_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2059_left : Option (Grid 12) := box27686_27_gram2059_leftRows.map Grid.ofRows
private theorem box27686_27_gram2059_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2059_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2059_left := by decide +kernel

private def box27686_27_gram2059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2059_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2059_right : Option (Grid 12) := box27686_27_gram2059_rightRows.map Grid.ofRows
private theorem box27686_27_gram2059_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2059_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2059_right := by decide +kernel

private def box27686_27_gram2060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2059_left.bind (run row27686Orientation.signs 32 0x409898b68073847170518621984086b998b686a5849385738273817382a1967184715371973198409140321084a761a587a390a380a3507387a175a1a471a371a051a6217621))).map Grid.toRows)
private def box27686_27_gram2060_run0 : Option (Grid 12) := box27686_27_gram2060_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2060_run0_eq : (box27686_27_gram2059_left.bind (run row27686Orientation.signs 32 0x409898b68073847170518621984086b998b686a5849385738273817382a1967184715371973198409140321084a761a587a390a380a3507387a175a1a471a371a051a6217621)) = box27686_27_gram2060_run0 := by decide +kernel

private def box27686_27_gram2060_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2060_run0.bind (run row27686Orientation.signs 3 0x409898b68073))).map Grid.toRows)
private def box27686_27_gram2060_run32 : Option (Grid 12) := box27686_27_gram2060_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2060_run32_eq : (box27686_27_gram2060_run0.bind (run row27686Orientation.signs 3 0x409898b68073)) = box27686_27_gram2060_run32 := by decide +kernel

private theorem box27686_27_gram2060_run : box27686_27_gram2059_left.bind (run row27686Orientation.signs 35 0x409898b68073847170518621984086b998b686a5849385738273817382a1967184715371973198409140321084a761a587a390a380a3507387a175a1a471a371a051a6217621) = box27686_27_gram2060_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x409898b68073847170518621984086b998b686a5849385738273817382a1967184715371973198409140321084a761a587a390a380a3507387a175a1a471a371a051a6217621 box27686_27_gram2060_run0_eq (box27686_27_gram2060_run32_eq)

def box27686_27_gram2060 : Tree 12 := .close 35 0x409898b68073847170518621984086b998b686a5849385738273817382a1967184715371973198409140321084a761a587a390a380a3507387a175a1a471a371a051a6217621
private theorem box27686_27_gram2060_checked : box27686_27_gram2060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2059_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2060_run (by decide +kernel)

private def box27686_27_gram2061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2059_right.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a3605264a196719731a6218621a9409840914086b996b898b661a590a3a27382735273217380739671a051705197315031a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173a07380735073914387a196715371a0517051504197314031a6218621762132a0a9409840914084a743a761a587a390a3a273827381732173a073807387a175a154a182a1a471a371a051a6213210))).map Grid.toRows)
private def box27686_27_gram2061_run0 : Option (Grid 12) := box27686_27_gram2061_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2061_run0_eq : (box27686_27_gram2059_right.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a3605264a196719731a6218621a9409840914086b996b898b661a590a3a27382735273217380739671a051705197315031a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173a07380735073914387a196715371a0517051504197314031a6218621762132a0a9409840914084a743a761a587a390a3a273827381732173a073807387a175a154a182a1a471a371a051a6213210)) = box27686_27_gram2061_run0 := by decide +kernel

private def box27686_27_gram2061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2061_run0.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a3605264a196719731a6218621a9409840914086b996b898b661a590a3a27382735273217380739671a051705197315031a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173a07380735073914387a196715371))).map Grid.toRows)
private def box27686_27_gram2061_run32 : Option (Grid 12) := box27686_27_gram2061_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2061_run32_eq : (box27686_27_gram2061_run0.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a3605264a196719731a6218621a9409840914086b996b898b661a590a3a27382735273217380739671a051705197315031a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173a07380735073914387a196715371)) = box27686_27_gram2061_run32 := by decide +kernel

private def box27686_27_gram2061_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2061_run32.bind (run row27686Orientation.signs 24 0x6431649063b960a996b8b39898b661a590a3605264a196719731a6218621a9409840914086b996b898b661a590a3a273))).map Grid.toRows)
private def box27686_27_gram2061_run64 : Option (Grid 12) := box27686_27_gram2061_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2061_run64_eq : (box27686_27_gram2061_run32.bind (run row27686Orientation.signs 24 0x6431649063b960a996b8b39898b661a590a3605264a196719731a6218621a9409840914086b996b898b661a590a3a273)) = box27686_27_gram2061_run64 := by decide +kernel

private theorem box27686_27_gram2061_run : box27686_27_gram2059_right.bind (run row27686Orientation.signs 88 0x6431649063b960a996b8b39898b661a590a3605264a196719731a6218621a9409840914086b996b898b661a590a3a27382735273217380739671a051705197315031a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173a07380735073914387a196715371a0517051504197314031a6218621762132a0a9409840914084a743a761a587a390a3a273827381732173a073807387a175a154a182a1a471a371a051a6213210) = box27686_27_gram2061_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x6431649063b960a996b8b39898b661a590a3605264a196719731a6218621a9409840914086b996b898b661a590a3a27382735273217380739671a051705197315031a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173a07380735073914387a196715371a0517051504197314031a6218621762132a0a9409840914084a743a761a587a390a3a273827381732173a073807387a175a154a182a1a471a371a051a6213210 box27686_27_gram2061_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x6431649063b960a996b8b39898b661a590a3605264a196719731a6218621a9409840914086b996b898b661a590a3a27382735273217380739671a051705197315031a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173a07380735073914387a196715371 box27686_27_gram2061_run32_eq (box27686_27_gram2061_run64_eq))

def box27686_27_gram2061 : Tree 12 := .close 88 0x6431649063b960a996b8b39898b661a590a3605264a196719731a6218621a9409840914086b996b898b661a590a3a27382735273217380739671a051705197315031a6218621762132a0a9409840914086b984a798b661a590a3a273827381732173a07380735073914387a196715371a0517051504197314031a6218621762132a0a9409840914084a743a761a587a390a3a273827381732173a073807387a175a154a182a1a471a371a051a6213210
private theorem box27686_27_gram2061_checked : box27686_27_gram2061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2059_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2061_run (by decide +kernel)

def box27686_27_gram2059 : Tree 12 := .split 29 0x61a5a2732173a621321061a52173a6213210a273217332102173a94032102173914350314031321043a787a32173a0735073a371537143717031 1 10 (135538463514766) box27686_27_gram2060 box27686_27_gram2061
private theorem box27686_27_gram2059_checked : box27686_27_gram2059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2058_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2059_run box27686_27_gram2059_left_eq box27686_27_gram2059_right_eq box27686_27_gram2060_checked box27686_27_gram2061_checked

private def box27686_27_gram2062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2058_right.bind (run row27686Orientation.signs 32 0x61a52173a621a940321061a5a2732173a073a0517051a621321061a52173a6213210a273217350739143904370514031327043a787a35073a371537143717031))).map Grid.toRows)
private def box27686_27_gram2062_run0 : Option (Grid 12) := box27686_27_gram2062_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2062_run0_eq : (box27686_27_gram2058_right.bind (run row27686Orientation.signs 32 0x61a52173a621a940321061a5a2732173a073a0517051a621321061a52173a6213210a273217350739143904370514031327043a787a35073a371537143717031)) = box27686_27_gram2062_run0 := by decide +kernel

private theorem box27686_27_gram2062_run : box27686_27_gram2058_right.bind (run row27686Orientation.signs 32 0x61a52173a621a940321061a5a2732173a073a0517051a621321061a52173a6213210a273217350739143904370514031327043a787a35073a371537143717031) = box27686_27_gram2062_run0 :=
  box27686_27_gram2062_run0_eq

private def box27686_27_gram2062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2062_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2062_left : Option (Grid 12) := box27686_27_gram2062_leftRows.map Grid.ofRows
private theorem box27686_27_gram2062_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2062_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2062_left := by decide +kernel

private def box27686_27_gram2062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2062_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2062_right : Option (Grid 12) := box27686_27_gram2062_rightRows.map Grid.ofRows
private theorem box27686_27_gram2062_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2062_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2062_right := by decide +kernel

private def box27686_27_gram2063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2062_left.bind (run row27686Orientation.signs 32 0x409898b68621984086b998b686a561a5849385738273817321738073967184715371705197314031a6219840914084a743a761a587a380a3a2738073507387a175a182a1a471a371a62176213210))).map Grid.toRows)
private def box27686_27_gram2063_run0 : Option (Grid 12) := box27686_27_gram2063_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2063_run0_eq : (box27686_27_gram2062_left.bind (run row27686Orientation.signs 32 0x409898b68621984086b998b686a561a5849385738273817321738073967184715371705197314031a6219840914084a743a761a587a380a3a2738073507387a175a182a1a471a371a62176213210)) = box27686_27_gram2063_run0 := by decide +kernel

private def box27686_27_gram2063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2063_run0.bind (run row27686Orientation.signs 7 0x409898b68621984086b998b686a5))).map Grid.toRows)
private def box27686_27_gram2063_run32 : Option (Grid 12) := box27686_27_gram2063_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2063_run32_eq : (box27686_27_gram2063_run0.bind (run row27686Orientation.signs 7 0x409898b68621984086b998b686a5)) = box27686_27_gram2063_run32 := by decide +kernel

private theorem box27686_27_gram2063_run : box27686_27_gram2062_left.bind (run row27686Orientation.signs 39 0x409898b68621984086b998b686a561a5849385738273817321738073967184715371705197314031a6219840914084a743a761a587a380a3a2738073507387a175a182a1a471a371a62176213210) = box27686_27_gram2063_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x409898b68621984086b998b686a561a5849385738273817321738073967184715371705197314031a6219840914084a743a761a587a380a3a2738073507387a175a182a1a471a371a62176213210 box27686_27_gram2063_run0_eq (box27686_27_gram2063_run32_eq)

def box27686_27_gram2063 : Tree 12 := .close 39 0x409898b68621984086b998b686a561a5849385738273817321738073967184715371705197314031a6219840914084a743a761a587a380a3a2738073507387a175a182a1a471a371a62176213210
private theorem box27686_27_gram2063_checked : box27686_27_gram2063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2062_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2063_run (by decide +kernel)

private def box27686_27_gram2064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2062_right.bind (run row27686Orientation.signs 32 0x7653769196719761764164316490914063b996b8b39898b661a590a36072605296716471a62186217621a940984086b984a798b661a590a3a2738273527381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a590a3a273827381732173a07380735073914387a182a196715371a051705197314031a621762132a0a9409840914084a743a761a587a390a3a27381732173a0738073507387a175a1a471a371a051a6213210))).map Grid.toRows)
private def box27686_27_gram2064_run0 : Option (Grid 12) := box27686_27_gram2064_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2064_run0_eq : (box27686_27_gram2062_right.bind (run row27686Orientation.signs 32 0x7653769196719761764164316490914063b996b8b39898b661a590a36072605296716471a62186217621a940984086b984a798b661a590a3a2738273527381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a590a3a273827381732173a07380735073914387a182a196715371a051705197314031a621762132a0a9409840914084a743a761a587a390a3a27381732173a0738073507387a175a1a471a371a051a6213210)) = box27686_27_gram2064_run0 := by decide +kernel

private def box27686_27_gram2064_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2064_run0.bind (run row27686Orientation.signs 32 0x7653769196719761764164316490914063b996b8b39898b661a590a36072605296716471a62186217621a940984086b984a798b661a590a3a2738273527381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a590a3a273827381732173a073807350739143))).map Grid.toRows)
private def box27686_27_gram2064_run32 : Option (Grid 12) := box27686_27_gram2064_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2064_run32_eq : (box27686_27_gram2064_run0.bind (run row27686Orientation.signs 32 0x7653769196719761764164316490914063b996b8b39898b661a590a36072605296716471a62186217621a940984086b984a798b661a590a3a2738273527381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a590a3a273827381732173a073807350739143)) = box27686_27_gram2064_run32 := by decide +kernel

private def box27686_27_gram2064_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2064_run32.bind (run row27686Orientation.signs 28 0x7653769196719761764164316490914063b996b8b39898b661a590a36072605296716471a62186217621a940984086b984a798b661a590a3))).map Grid.toRows)
private def box27686_27_gram2064_run64 : Option (Grid 12) := box27686_27_gram2064_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2064_run64_eq : (box27686_27_gram2064_run32.bind (run row27686Orientation.signs 28 0x7653769196719761764164316490914063b996b8b39898b661a590a36072605296716471a62186217621a940984086b984a798b661a590a3)) = box27686_27_gram2064_run64 := by decide +kernel

private theorem box27686_27_gram2064_run : box27686_27_gram2062_right.bind (run row27686Orientation.signs 92 0x7653769196719761764164316490914063b996b8b39898b661a590a36072605296716471a62186217621a940984086b984a798b661a590a3a2738273527381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a590a3a273827381732173a07380735073914387a182a196715371a051705197314031a621762132a0a9409840914084a743a761a587a390a3a27381732173a0738073507387a175a1a471a371a051a6213210) = box27686_27_gram2064_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x7653769196719761764164316490914063b996b8b39898b661a590a36072605296716471a62186217621a940984086b984a798b661a590a3a2738273527381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a590a3a273827381732173a07380735073914387a182a196715371a051705197314031a621762132a0a9409840914084a743a761a587a390a3a27381732173a0738073507387a175a1a471a371a051a6213210 box27686_27_gram2064_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x7653769196719761764164316490914063b996b8b39898b661a590a36072605296716471a62186217621a940984086b984a798b661a590a3a2738273527381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a590a3a273827381732173a073807350739143 box27686_27_gram2064_run32_eq (box27686_27_gram2064_run64_eq))

def box27686_27_gram2064 : Tree 12 := .close 92 0x7653769196719761764164316490914063b996b8b39898b661a590a36072605296716471a62186217621a940984086b984a798b661a590a3a2738273527381732173807387a182a19671a051705197315031a6218621762132a0a9409840914086b984a761a590a3a273827381732173a07380735073914387a182a196715371a051705197314031a621762132a0a9409840914084a743a761a587a390a3a27381732173a0738073507387a175a1a471a371a051a6213210
private theorem box27686_27_gram2064_checked : box27686_27_gram2064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2062_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2064_run (by decide +kernel)

def box27686_27_gram2062 : Tree 12 := .split 32 0x61a52173a621a940321061a5a2732173a073a0517051a621321061a52173a6213210a273217350739143904370514031327043a787a35073a371537143717031 1 10 (135538463514766) box27686_27_gram2063 box27686_27_gram2064
private theorem box27686_27_gram2062_checked : box27686_27_gram2062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2058_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2062_run box27686_27_gram2062_left_eq box27686_27_gram2062_right_eq box27686_27_gram2063_checked box27686_27_gram2064_checked

def box27686_27_gram2058 : Tree 12 := .split 12 0x76a261525031a273527321735371327075a1a471a3717031 3 7 (38196065456498) box27686_27_gram2059 box27686_27_gram2062
private theorem box27686_27_gram2058_checked : box27686_27_gram2058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2052_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2058_run box27686_27_gram2058_left_eq box27686_27_gram2058_right_eq box27686_27_gram2059_checked box27686_27_gram2062_checked

def box27686_27_gram2052 : Tree 12 := .split 2 0x87a175a1 1 7 (-61789466856046) box27686_27_gram2053 box27686_27_gram2058
private theorem box27686_27_gram2052_checked : box27686_27_gram2052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2044_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2052_run box27686_27_gram2052_left_eq box27686_27_gram2052_right_eq box27686_27_gram2053_checked box27686_27_gram2058_checked

def box27686_27_gram2044 : Tree 12 := .split 0 0x0 1 10 (129890654105473) box27686_27_gram2045 box27686_27_gram2052
theorem box27686_27_gram2044_checked : box27686_27_gram2044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2020_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2044_run box27686_27_gram2044_left_eq box27686_27_gram2044_right_eq box27686_27_gram2045_checked box27686_27_gram2052_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
