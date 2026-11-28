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
private def box27686_31_gram2432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2412_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_31_gram2432_run0 : Option (Grid 12) := box27686_31_gram2432_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2432_run0_eq : (box27686_31_gram2412_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram2432_run0 := by decide +kernel

private theorem box27686_31_gram2432_run : box27686_31_gram2412_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram2432_run0 :=
  box27686_31_gram2432_run0_eq

private def box27686_31_gram2432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2432_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram2432_left : Option (Grid 12) := box27686_31_gram2432_leftRows.map Grid.ofRows
private theorem box27686_31_gram2432_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2432_run0 0 0 1 10 (153676122173985) false = box27686_31_gram2432_left := by decide +kernel

private def box27686_31_gram2432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2432_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram2432_right : Option (Grid 12) := box27686_31_gram2432_rightRows.map Grid.ofRows
private theorem box27686_31_gram2432_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2432_run0 0 0 1 10 (153676122173985) true = box27686_31_gram2432_right := by decide +kernel

private def box27686_31_gram2433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2432_left.bind (run row27686Orientation.signs 13 0x98408493984080737051503184a787a35371a34175a1a471a051))).map Grid.toRows)
private def box27686_31_gram2433_run0 : Option (Grid 12) := box27686_31_gram2433_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2433_run0_eq : (box27686_31_gram2432_left.bind (run row27686Orientation.signs 13 0x98408493984080737051503184a787a35371a34175a1a471a051)) = box27686_31_gram2433_run0 := by decide +kernel

private theorem box27686_31_gram2433_run : box27686_31_gram2432_left.bind (run row27686Orientation.signs 13 0x98408493984080737051503184a787a35371a34175a1a471a051) = box27686_31_gram2433_run0 :=
  box27686_31_gram2433_run0_eq

private def box27686_31_gram2433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2433_run0 0 0 1 7 (-106546193237363) false).map Grid.toRows)
private def box27686_31_gram2433_left : Option (Grid 12) := box27686_31_gram2433_leftRows.map Grid.ofRows
private theorem box27686_31_gram2433_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2433_run0 0 0 1 7 (-106546193237363) false = box27686_31_gram2433_left := by decide +kernel

private def box27686_31_gram2433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2433_run0 0 0 1 7 (-106546193237363) true).map Grid.toRows)
private def box27686_31_gram2433_right : Option (Grid 12) := box27686_31_gram2433_rightRows.map Grid.ofRows
private theorem box27686_31_gram2433_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2433_run0 0 0 1 7 (-106546193237363) true = box27686_31_gram2433_right := by decide +kernel

private def box27686_31_gram2434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2433_left.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a6538621632186b963a996b861a596a3a6218621632186b996b8639761a59673a2738273a62186217621632132a0213086b961a596a3a2738273a621632132a061a581939873a273a621a9409740213091a561a590a3a62132a0213061a59573a273a6537653635232a0a94097406320a2735273537170515031602132a02130a67575a390a3a2736152537132a0a2735273917332a0a940213087a375a3a9839873a273a0739073a341403132709840974084a784938073a4716371537143713271705175317031))).map Grid.toRows)
private def box27686_31_gram2434_run0 : Option (Grid 12) := box27686_31_gram2434_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2434_run0_eq : (box27686_31_gram2433_left.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a6538621632186b963a996b861a596a3a6218621632186b996b8639761a59673a2738273a62186217621632132a0213086b961a596a3a2738273a621632132a061a581939873a273a621a9409740213091a561a590a3a62132a0213061a59573a273a6537653635232a0a94097406320a2735273537170515031602132a02130a67575a390a3a2736152537132a0a2735273917332a0a940213087a375a3a9839873a273a0739073a341403132709840974084a784938073a4716371537143713271705175317031)) = box27686_31_gram2434_run0 := by decide +kernel

private def box27686_31_gram2434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2434_run0.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a6538621632186b963a996b861a596a3a6218621632186b996b8639761a59673a2738273a62186217621632132a0213086b961a596a3a2738273a621632132a061a581939873a273a621a9409740213091a561a590a3a62132a0213061a59573a273a6537653635232a0a94097406320a2735273537170515031602132a02130a67575a390a3a273))).map Grid.toRows)
private def box27686_31_gram2434_run32 : Option (Grid 12) := box27686_31_gram2434_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2434_run32_eq : (box27686_31_gram2434_run0.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a6538621632186b963a996b861a596a3a6218621632186b996b8639761a59673a2738273a62186217621632132a0213086b961a596a3a2738273a621632132a061a581939873a273a621a9409740213091a561a590a3a62132a0213061a59573a273a6537653635232a0a94097406320a2735273537170515031602132a02130a67575a390a3a273)) = box27686_31_gram2434_run32 := by decide +kernel

private def box27686_31_gram2434_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2434_run32.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a6538621632186b963a996b861a596a3a6218621632186b996b8639761a59673a2738273a62186217621632132a0213086b961a596a3a2738273a621632132a061a581939873a273))).map Grid.toRows)
private def box27686_31_gram2434_run64 : Option (Grid 12) := box27686_31_gram2434_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2434_run64_eq : (box27686_31_gram2434_run32.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a6538621632186b963a996b861a596a3a6218621632186b996b8639761a59673a2738273a62186217621632132a0213086b961a596a3a2738273a621632132a061a581939873a273)) = box27686_31_gram2434_run64 := by decide +kernel

private def box27686_31_gram2434_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2434_run64.bind (run row27686Orientation.signs 8 0x63a996b898b696a3a6538621632186b9))).map Grid.toRows)
private def box27686_31_gram2434_run96 : Option (Grid 12) := box27686_31_gram2434_run96Rows.map Grid.ofRows
private theorem box27686_31_gram2434_run96_eq : (box27686_31_gram2434_run64.bind (run row27686Orientation.signs 8 0x63a996b898b696a3a6538621632186b9)) = box27686_31_gram2434_run96 := by decide +kernel

private theorem box27686_31_gram2434_run : box27686_31_gram2433_left.bind (run row27686Orientation.signs 104 0x63a996b898b696a3a6538621632186b963a996b861a596a3a6218621632186b996b8639761a59673a2738273a62186217621632132a0213086b961a596a3a2738273a621632132a061a581939873a273a621a9409740213091a561a590a3a62132a0213061a59573a273a6537653635232a0a94097406320a2735273537170515031602132a02130a67575a390a3a2736152537132a0a2735273917332a0a940213087a375a3a9839873a273a0739073a341403132709840974084a784938073a4716371537143713271705175317031) = box27686_31_gram2434_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0x63a996b898b696a3a6538621632186b963a996b861a596a3a6218621632186b996b8639761a59673a2738273a62186217621632132a0213086b961a596a3a2738273a621632132a061a581939873a273a621a9409740213091a561a590a3a62132a0213061a59573a273a6537653635232a0a94097406320a2735273537170515031602132a02130a67575a390a3a2736152537132a0a2735273917332a0a940213087a375a3a9839873a273a0739073a341403132709840974084a784938073a4716371537143713271705175317031 box27686_31_gram2434_run0_eq (run_from_eq row27686Orientation.signs 32 40 0x63a996b898b696a3a6538621632186b963a996b861a596a3a6218621632186b996b8639761a59673a2738273a62186217621632132a0213086b961a596a3a2738273a621632132a061a581939873a273a621a9409740213091a561a590a3a62132a0213061a59573a273a6537653635232a0a94097406320a2735273537170515031602132a02130a67575a390a3a273 box27686_31_gram2434_run32_eq (run_from_eq row27686Orientation.signs 32 8 0x63a996b898b696a3a6538621632186b963a996b861a596a3a6218621632186b996b8639761a59673a2738273a62186217621632132a0213086b961a596a3a2738273a621632132a061a581939873a273 box27686_31_gram2434_run64_eq (box27686_31_gram2434_run96_eq)))

private def box27686_31_gram2434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2434_run96 0 0 3 7 (39811208868844) false).map Grid.toRows)
private def box27686_31_gram2434_left : Option (Grid 12) := box27686_31_gram2434_leftRows.map Grid.ofRows
private theorem box27686_31_gram2434_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2434_run96 0 0 3 7 (39811208868844) false = box27686_31_gram2434_left := by decide +kernel

private def box27686_31_gram2434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2434_run96 0 0 3 7 (39811208868844) true).map Grid.toRows)
private def box27686_31_gram2434_right : Option (Grid 12) := box27686_31_gram2434_rightRows.map Grid.ofRows
private theorem box27686_31_gram2434_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2434_run96 0 0 3 7 (39811208868844) true = box27686_31_gram2434_right := by decide +kernel

private def box27686_31_gram2435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2434_left.bind (run row27686Orientation.signs 3 0x765376323261))).map Grid.toRows)
private def box27686_31_gram2435_run0 : Option (Grid 12) := box27686_31_gram2435_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2435_run0_eq : (box27686_31_gram2434_left.bind (run row27686Orientation.signs 3 0x765376323261)) = box27686_31_gram2435_run0 := by decide +kernel

private theorem box27686_31_gram2435_run : box27686_31_gram2434_left.bind (run row27686Orientation.signs 3 0x765376323261) = box27686_31_gram2435_run0 :=
  box27686_31_gram2435_run0_eq

def box27686_31_gram2435 : Tree 12 := .close 3 0x765376323261
private theorem box27686_31_gram2435_checked : box27686_31_gram2435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2434_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2435_run (by decide +kernel)

private def box27686_31_gram2436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2434_right.bind (run row27686Orientation.signs 3 0x765376323261))).map Grid.toRows)
private def box27686_31_gram2436_run0 : Option (Grid 12) := box27686_31_gram2436_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2436_run0_eq : (box27686_31_gram2434_right.bind (run row27686Orientation.signs 3 0x765376323261)) = box27686_31_gram2436_run0 := by decide +kernel

private theorem box27686_31_gram2436_run : box27686_31_gram2434_right.bind (run row27686Orientation.signs 3 0x765376323261) = box27686_31_gram2436_run0 :=
  box27686_31_gram2436_run0_eq

def box27686_31_gram2436 : Tree 12 := .close 3 0x765376323261
private theorem box27686_31_gram2436_checked : box27686_31_gram2436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2434_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2436_run (by decide +kernel)

def box27686_31_gram2434 : Tree 12 := .split 104 0x63a996b898b696a3a6538621632186b963a996b861a596a3a6218621632186b996b8639761a59673a2738273a62186217621632132a0213086b961a596a3a2738273a621632132a061a581939873a273a621a9409740213091a561a590a3a62132a0213061a59573a273a6537653635232a0a94097406320a2735273537170515031602132a02130a67575a390a3a2736152537132a0a2735273917332a0a940213087a375a3a9839873a273a0739073a341403132709840974084a784938073a4716371537143713271705175317031 3 7 (39811208868844) box27686_31_gram2435 box27686_31_gram2436
private theorem box27686_31_gram2434_checked : box27686_31_gram2434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2433_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2434_run box27686_31_gram2434_left_eq box27686_31_gram2434_right_eq box27686_31_gram2435_checked box27686_31_gram2436_checked

private def box27686_31_gram2437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2433_right.bind (run row27686Orientation.signs 4 0x984084a78493a471))).map Grid.toRows)
private def box27686_31_gram2437_run0 : Option (Grid 12) := box27686_31_gram2437_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2437_run0_eq : (box27686_31_gram2433_right.bind (run row27686Orientation.signs 4 0x984084a78493a471)) = box27686_31_gram2437_run0 := by decide +kernel

private theorem box27686_31_gram2437_run : box27686_31_gram2433_right.bind (run row27686Orientation.signs 4 0x984084a78493a471) = box27686_31_gram2437_run0 :=
  box27686_31_gram2437_run0_eq

private def box27686_31_gram2437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2437_run0 0 0 3 7 (39811208868844) false).map Grid.toRows)
private def box27686_31_gram2437_left : Option (Grid 12) := box27686_31_gram2437_leftRows.map Grid.ofRows
private theorem box27686_31_gram2437_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2437_run0 0 0 3 7 (39811208868844) false = box27686_31_gram2437_left := by decide +kernel

private def box27686_31_gram2437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2437_run0 0 0 3 7 (39811208868844) true).map Grid.toRows)
private def box27686_31_gram2437_right : Option (Grid 12) := box27686_31_gram2437_rightRows.map Grid.ofRows
private theorem box27686_31_gram2437_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2437_run0 0 0 3 7 (39811208868844) true = box27686_31_gram2437_right := by decide +kernel

private def box27686_31_gram2438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2437_left.bind (run row27686Orientation.signs 14 0xa940b3989873974087a3a0739073a341403132709740849343717031))).map Grid.toRows)
private def box27686_31_gram2438_run0 : Option (Grid 12) := box27686_31_gram2438_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2438_run0_eq : (box27686_31_gram2437_left.bind (run row27686Orientation.signs 14 0xa940b3989873974087a3a0739073a341403132709740849343717031)) = box27686_31_gram2438_run0 := by decide +kernel

private theorem box27686_31_gram2438_run : box27686_31_gram2437_left.bind (run row27686Orientation.signs 14 0xa940b3989873974087a3a0739073a341403132709740849343717031) = box27686_31_gram2438_run0 :=
  box27686_31_gram2438_run0_eq

private def box27686_31_gram2438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2438_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2438_left : Option (Grid 12) := box27686_31_gram2438_leftRows.map Grid.ofRows
private theorem box27686_31_gram2438_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2438_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2438_left := by decide +kernel

private def box27686_31_gram2438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2438_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2438_right : Option (Grid 12) := box27686_31_gram2438_rightRows.map Grid.ofRows
private theorem box27686_31_gram2438_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2438_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2438_right := by decide +kernel

private def box27686_31_gram2439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2438_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a2735273ba81b781a34132a0b398b198b794b18491748793b1938193978398739740914084a7917497a387a390a3a98375a1a471a341))).map Grid.toRows)
private def box27686_31_gram2439_run0 : Option (Grid 12) := box27686_31_gram2439_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2439_run0_eq : (box27686_31_gram2438_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a2735273ba81b781a34132a0b398b198b794b18491748793b1938193978398739740914084a7917497a387a390a3a98375a1a471a341)) = box27686_31_gram2439_run0 := by decide +kernel

private theorem box27686_31_gram2439_run : box27686_31_gram2438_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a2735273ba81b781a34132a0b398b198b794b18491748793b1938193978398739740914084a7917497a387a390a3a98375a1a471a341) = box27686_31_gram2439_run0 :=
  box27686_31_gram2439_run0_eq

def box27686_31_gram2439 : Tree 12 := .close 31 0x52b6b265b2a3b573a2735273ba81b781a34132a0b398b198b794b18491748793b1938193978398739740914084a7917497a387a390a3a98375a1a471a341
private theorem box27686_31_gram2439_checked : box27686_31_gram2439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2438_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2439_run (by decide +kernel)

private def box27686_31_gram2440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2438_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba73b573a2735273b732b781b26132a0b3a9b7a8b19861a5b265b1848793b1938193ba839873b573a27391732173a653635232a0a94097409140b3a9b3a8b39884a787a390a3a983b7839873a273527363725371a34132a0a940b79497a387a390a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2440_run0 : Option (Grid 12) := box27686_31_gram2440_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2440_run0_eq : (box27686_31_gram2438_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba73b573a2735273b732b781b26132a0b3a9b7a8b19861a5b265b1848793b1938193ba839873b573a27391732173a653635232a0a94097409140b3a9b3a8b39884a787a390a3a983b7839873a273527363725371a34132a0a940b79497a387a390a3a983a273a07375a1a471a051a341)) = box27686_31_gram2440_run0 := by decide +kernel

private def box27686_31_gram2440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2440_run0.bind (run row27686Orientation.signs 26 0x52b6b2a3ba73b573a2735273b732b781b26132a0b3a9b7a8b19861a5b265b1848793b1938193ba839873b573a27391732173a653))).map Grid.toRows)
private def box27686_31_gram2440_run32 : Option (Grid 12) := box27686_31_gram2440_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2440_run32_eq : (box27686_31_gram2440_run0.bind (run row27686Orientation.signs 26 0x52b6b2a3ba73b573a2735273b732b781b26132a0b3a9b7a8b19861a5b265b1848793b1938193ba839873b573a27391732173a653)) = box27686_31_gram2440_run32 := by decide +kernel

private theorem box27686_31_gram2440_run : box27686_31_gram2438_right.bind (run row27686Orientation.signs 58 0x52b6b2a3ba73b573a2735273b732b781b26132a0b3a9b7a8b19861a5b265b1848793b1938193ba839873b573a27391732173a653635232a0a94097409140b3a9b3a8b39884a787a390a3a983b7839873a273527363725371a34132a0a940b79497a387a390a3a983a273a07375a1a471a051a341) = box27686_31_gram2440_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6b2a3ba73b573a2735273b732b781b26132a0b3a9b7a8b19861a5b265b1848793b1938193ba839873b573a27391732173a653635232a0a94097409140b3a9b3a8b39884a787a390a3a983b7839873a273527363725371a34132a0a940b79497a387a390a3a983a273a07375a1a471a051a341 box27686_31_gram2440_run0_eq (box27686_31_gram2440_run32_eq)

def box27686_31_gram2440 : Tree 12 := .close 58 0x52b6b2a3ba73b573a2735273b732b781b26132a0b3a9b7a8b19861a5b265b1848793b1938193ba839873b573a27391732173a653635232a0a94097409140b3a9b3a8b39884a787a390a3a983b7839873a273527363725371a34132a0a940b79497a387a390a3a983a273a07375a1a471a051a341
private theorem box27686_31_gram2440_checked : box27686_31_gram2440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2438_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2440_run (by decide +kernel)

def box27686_31_gram2438 : Tree 12 := .split 14 0xa940b3989873974087a3a0739073a341403132709740849343717031 1 10 (148073848626440) box27686_31_gram2439 box27686_31_gram2440
private theorem box27686_31_gram2438_checked : box27686_31_gram2438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2437_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2438_run box27686_31_gram2438_left_eq box27686_31_gram2438_right_eq box27686_31_gram2439_checked box27686_31_gram2440_checked

private def box27686_31_gram2441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2437_right.bind (run row27686Orientation.signs 13 0xb783b398879398738793a940974087a3a3414031327043717031))).map Grid.toRows)
private def box27686_31_gram2441_run0 : Option (Grid 12) := box27686_31_gram2441_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2441_run0_eq : (box27686_31_gram2437_right.bind (run row27686Orientation.signs 13 0xb783b398879398738793a940974087a3a3414031327043717031)) = box27686_31_gram2441_run0 := by decide +kernel

private theorem box27686_31_gram2441_run : box27686_31_gram2437_right.bind (run row27686Orientation.signs 13 0xb783b398879398738793a940974087a3a3414031327043717031) = box27686_31_gram2441_run0 :=
  box27686_31_gram2441_run0_eq

private def box27686_31_gram2441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2441_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2441_left : Option (Grid 12) := box27686_31_gram2441_leftRows.map Grid.ofRows
private theorem box27686_31_gram2441_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2441_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2441_left := by decide +kernel

private def box27686_31_gram2441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2441_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2441_right : Option (Grid 12) := box27686_31_gram2441_rightRows.map Grid.ofRows
private theorem box27686_31_gram2441_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2441_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2441_right := by decide +kernel

private def box27686_31_gram2442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2441_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a2735273ba81b781b398b198917498a397a3b1938193a98398739173a341a940b794917497a387a390a3a983a07375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2442_run0 : Option (Grid 12) := box27686_31_gram2442_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2442_run0_eq : (box27686_31_gram2441_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a2735273ba81b781b398b198917498a397a3b1938193a98398739173a341a940b794917497a387a390a3a983a07375a1a471a051a341)) = box27686_31_gram2442_run0 := by decide +kernel

private theorem box27686_31_gram2442_run : box27686_31_gram2441_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573a2735273ba81b781b398b198917498a397a3b1938193a98398739173a341a940b794917497a387a390a3a983a07375a1a471a051a341) = box27686_31_gram2442_run0 :=
  box27686_31_gram2442_run0_eq

def box27686_31_gram2442 : Tree 12 := .close 31 0x52b6b265b2a3b573a2735273ba81b781b398b198917498a397a3b1938193a98398739173a341a940b794917497a387a390a3a983a07375a1a471a051a341
private theorem box27686_31_gram2442_checked : box27686_31_gram2442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2441_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2442_run (by decide +kernel)

private def box27686_31_gram2443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2441_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba73b573a273b3a2ba32b732b781b261b3a9b7a8b19861a5b265b18487938493ba83b1839873b573527391732173a653635232a0a9409740b39884a7b79497a387a390a38193a9839873a27352739173a07363725371a341403132a0a9409740914043a787a390a3a983a27375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2443_run0 : Option (Grid 12) := box27686_31_gram2443_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2443_run0_eq : (box27686_31_gram2441_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba73b573a273b3a2ba32b732b781b261b3a9b7a8b19861a5b265b18487938493ba83b1839873b573527391732173a653635232a0a9409740b39884a7b79497a387a390a38193a9839873a27352739173a07363725371a341403132a0a9409740914043a787a390a3a983a27375a1a471a051a341)) = box27686_31_gram2443_run0 := by decide +kernel

private def box27686_31_gram2443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2443_run0.bind (run row27686Orientation.signs 28 0x52b6b2a3ba73b573a273b3a2ba32b732b781b261b3a9b7a8b19861a5b265b18487938493ba83b1839873b573527391732173a653635232a0))).map Grid.toRows)
private def box27686_31_gram2443_run32 : Option (Grid 12) := box27686_31_gram2443_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2443_run32_eq : (box27686_31_gram2443_run0.bind (run row27686Orientation.signs 28 0x52b6b2a3ba73b573a273b3a2ba32b732b781b261b3a9b7a8b19861a5b265b18487938493ba83b1839873b573527391732173a653635232a0)) = box27686_31_gram2443_run32 := by decide +kernel

private theorem box27686_31_gram2443_run : box27686_31_gram2441_right.bind (run row27686Orientation.signs 60 0x52b6b2a3ba73b573a273b3a2ba32b732b781b261b3a9b7a8b19861a5b265b18487938493ba83b1839873b573527391732173a653635232a0a9409740b39884a7b79497a387a390a38193a9839873a27352739173a07363725371a341403132a0a9409740914043a787a390a3a983a27375a1a471a051a341) = box27686_31_gram2443_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x52b6b2a3ba73b573a273b3a2ba32b732b781b261b3a9b7a8b19861a5b265b18487938493ba83b1839873b573527391732173a653635232a0a9409740b39884a7b79497a387a390a38193a9839873a27352739173a07363725371a341403132a0a9409740914043a787a390a3a983a27375a1a471a051a341 box27686_31_gram2443_run0_eq (box27686_31_gram2443_run32_eq)

def box27686_31_gram2443 : Tree 12 := .close 60 0x52b6b2a3ba73b573a273b3a2ba32b732b781b261b3a9b7a8b19861a5b265b18487938493ba83b1839873b573527391732173a653635232a0a9409740b39884a7b79497a387a390a38193a9839873a27352739173a07363725371a341403132a0a9409740914043a787a390a3a983a27375a1a471a051a341
private theorem box27686_31_gram2443_checked : box27686_31_gram2443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2441_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2443_run (by decide +kernel)

def box27686_31_gram2441 : Tree 12 := .split 13 0xb783b398879398738793a940974087a3a3414031327043717031 1 10 (148073848626440) box27686_31_gram2442 box27686_31_gram2443
private theorem box27686_31_gram2441_checked : box27686_31_gram2441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2437_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2441_run box27686_31_gram2441_left_eq box27686_31_gram2441_right_eq box27686_31_gram2442_checked box27686_31_gram2443_checked

def box27686_31_gram2437 : Tree 12 := .split 4 0x984084a78493a471 3 7 (39811208868844) box27686_31_gram2438 box27686_31_gram2441
private theorem box27686_31_gram2437_checked : box27686_31_gram2437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2433_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2437_run box27686_31_gram2437_left_eq box27686_31_gram2437_right_eq box27686_31_gram2438_checked box27686_31_gram2441_checked

def box27686_31_gram2433 : Tree 12 := .split 13 0x98408493984080737051503184a787a35371a34175a1a471a051 1 7 (-106546193237363) box27686_31_gram2434 box27686_31_gram2437
private theorem box27686_31_gram2433_checked : box27686_31_gram2433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2432_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2433_run box27686_31_gram2433_left_eq box27686_31_gram2433_right_eq box27686_31_gram2434_checked box27686_31_gram2437_checked

private def box27686_31_gram2444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2432_right.bind (run row27686Orientation.signs 25 0x403175a3a27392735371a34132a0984084a743a761a5a273a0738073a341327043a7a67587a375a370a382a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2444_run0 : Option (Grid 12) := box27686_31_gram2444_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2444_run0_eq : (box27686_31_gram2432_right.bind (run row27686Orientation.signs 25 0x403175a3a27392735371a34132a0984084a743a761a5a273a0738073a341327043a7a67587a375a370a382a1a471a051a341)) = box27686_31_gram2444_run0 := by decide +kernel

private theorem box27686_31_gram2444_run : box27686_31_gram2432_right.bind (run row27686Orientation.signs 25 0x403175a3a27392735371a34132a0984084a743a761a5a273a0738073a341327043a7a67587a375a370a382a1a471a051a341) = box27686_31_gram2444_run0 :=
  box27686_31_gram2444_run0_eq

private def box27686_31_gram2444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2444_run0 0 0 1 7 (-106546193237363) false).map Grid.toRows)
private def box27686_31_gram2444_left : Option (Grid 12) := box27686_31_gram2444_leftRows.map Grid.ofRows
private theorem box27686_31_gram2444_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2444_run0 0 0 1 7 (-106546193237363) false = box27686_31_gram2444_left := by decide +kernel

private def box27686_31_gram2444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2444_run0 0 0 1 7 (-106546193237363) true).map Grid.toRows)
private def box27686_31_gram2444_right : Option (Grid 12) := box27686_31_gram2444_rightRows.map Grid.ofRows
private theorem box27686_31_gram2444_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2444_run0 0 0 1 7 (-106546193237363) true = box27686_31_gram2444_right := by decide +kernel

private def box27686_31_gram2445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2444_left.bind (run row27686Orientation.signs 32 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a996b8b7a8b398b19861a5a6754375b18475a390a370a387938493b1938193ba8398739673a27382732173a073635253717351a34170314031a6218621762132a0a9409740914086b9b3a8b39891a561a5437587a396a375a390a370a3819398739573a2738273527391732173a073a65376536352547153717351a341403132a0a94097406320a6754375607587a375a390a370a3a2735273a07354715371a34154315031403132a0a94075a3a273a073a47163715371437132717531703132a0))).map Grid.toRows)
private def box27686_31_gram2445_run0 : Option (Grid 12) := box27686_31_gram2445_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2445_run0_eq : (box27686_31_gram2444_left.bind (run row27686Orientation.signs 32 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a996b8b7a8b398b19861a5a6754375b18475a390a370a387938493b1938193ba8398739673a27382732173a073635253717351a34170314031a6218621762132a0a9409740914086b9b3a8b39891a561a5437587a396a375a390a370a3819398739573a2738273527391732173a073a65376536352547153717351a341403132a0a94097406320a6754375607587a375a390a370a3a2735273a07354715371a34154315031403132a0a94075a3a273a073a47163715371437132717531703132a0)) = box27686_31_gram2445_run0 := by decide +kernel

private def box27686_31_gram2445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2445_run0.bind (run row27686Orientation.signs 32 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a996b8b7a8b398b19861a5a6754375b18475a390a370a387938493b1938193ba8398739673a27382732173a073635253717351a34170314031a6218621762132a0a9409740914086b9b3a8b39891a561a5437587a396a375a390a370a3819398739573a2738273527391732173a073a65376536352547153717351a341403132a0))).map Grid.toRows)
private def box27686_31_gram2445_run32 : Option (Grid 12) := box27686_31_gram2445_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2445_run32_eq : (box27686_31_gram2445_run0.bind (run row27686Orientation.signs 32 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a996b8b7a8b398b19861a5a6754375b18475a390a370a387938493b1938193ba8398739673a27382732173a073635253717351a34170314031a6218621762132a0a9409740914086b9b3a8b39891a561a5437587a396a375a390a370a3819398739573a2738273527391732173a073a65376536352547153717351a341403132a0)) = box27686_31_gram2445_run32 := by decide +kernel

private def box27686_31_gram2445_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2445_run32.bind (run row27686Orientation.signs 32 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a996b8b7a8b398b19861a5a6754375b18475a390a370a387938493b1938193ba8398739673a27382732173a073635253717351a34170314031a6218621762132a0))).map Grid.toRows)
private def box27686_31_gram2445_run64 : Option (Grid 12) := box27686_31_gram2445_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2445_run64_eq : (box27686_31_gram2445_run32.bind (run row27686Orientation.signs 32 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a996b8b7a8b398b19861a5a6754375b18475a390a370a387938493b1938193ba8398739673a27382732173a073635253717351a34170314031a6218621762132a0)) = box27686_31_gram2445_run64 := by decide +kernel

private def box27686_31_gram2445_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2445_run64.bind (run row27686Orientation.signs 21 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a9))).map Grid.toRows)
private def box27686_31_gram2445_run96 : Option (Grid 12) := box27686_31_gram2445_run96Rows.map Grid.ofRows
private theorem box27686_31_gram2445_run96_eq : (box27686_31_gram2445_run64.bind (run row27686Orientation.signs 21 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a9)) = box27686_31_gram2445_run96 := by decide +kernel

private theorem box27686_31_gram2445_run : box27686_31_gram2444_left.bind (run row27686Orientation.signs 117 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a996b8b7a8b398b19861a5a6754375b18475a390a370a387938493b1938193ba8398739673a27382732173a073635253717351a34170314031a6218621762132a0a9409740914086b9b3a8b39891a561a5437587a396a375a390a370a3819398739573a2738273527391732173a073a65376536352547153717351a341403132a0a94097406320a6754375607587a375a390a370a3a2735273a07354715371a34154315031403132a0a94075a3a273a073a47163715371437132717531703132a0) = box27686_31_gram2445_run96 :=
  run_from_eq row27686Orientation.signs 32 85 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a996b8b7a8b398b19861a5a6754375b18475a390a370a387938493b1938193ba8398739673a27382732173a073635253717351a34170314031a6218621762132a0a9409740914086b9b3a8b39891a561a5437587a396a375a390a370a3819398739573a2738273527391732173a073a65376536352547153717351a341403132a0a94097406320a6754375607587a375a390a370a3a2735273a07354715371a34154315031403132a0a94075a3a273a073a47163715371437132717531703132a0 box27686_31_gram2445_run0_eq (run_from_eq row27686Orientation.signs 32 53 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a996b8b7a8b398b19861a5a6754375b18475a390a370a387938493b1938193ba8398739673a27382732173a073635253717351a34170314031a6218621762132a0a9409740914086b9b3a8b39891a561a5437587a396a375a390a370a3819398739573a2738273527391732173a073a65376536352547153717351a341403132a0 box27686_31_gram2445_run32_eq (run_from_eq row27686Orientation.signs 32 21 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a996b8b7a8b398b19861a5a6754375b18475a390a370a387938493b1938193ba8398739673a27382732173a073635253717351a34170314031a6218621762132a0 box27686_31_gram2445_run64_eq (box27686_31_gram2445_run96_eq)))

def box27686_31_gram2445 : Tree 12 := .close 117 0x85b6b596b58696a3b5739573a653b732b7818571b2617351a341a6218621632132a0a940974086b963a996b8b7a8b398b19861a5a6754375b18475a390a370a387938493b1938193ba8398739673a27382732173a073635253717351a34170314031a6218621762132a0a9409740914086b9b3a8b39891a561a5437587a396a375a390a370a3819398739573a2738273527391732173a073a65376536352547153717351a341403132a0a94097406320a6754375607587a375a390a370a3a2735273a07354715371a34154315031403132a0a94075a3a273a073a47163715371437132717531703132a0
private theorem box27686_31_gram2445_checked : box27686_31_gram2445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2444_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2445_run (by decide +kernel)

private def box27686_31_gram2446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2444_right.bind (run row27686Orientation.signs 24 0xa273a341403132a043a775a390a3a273a34132a0a94043a7a273a07332a0a3414031a273a073a47153714371703132a0))).map Grid.toRows)
private def box27686_31_gram2446_run0 : Option (Grid 12) := box27686_31_gram2446_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2446_run0_eq : (box27686_31_gram2444_right.bind (run row27686Orientation.signs 24 0xa273a341403132a043a775a390a3a273a34132a0a94043a7a273a07332a0a3414031a273a073a47153714371703132a0)) = box27686_31_gram2446_run0 := by decide +kernel

private theorem box27686_31_gram2446_run : box27686_31_gram2444_right.bind (run row27686Orientation.signs 24 0xa273a341403132a043a775a390a3a273a34132a0a94043a7a273a07332a0a3414031a273a073a47153714371703132a0) = box27686_31_gram2446_run0 :=
  box27686_31_gram2446_run0_eq

private def box27686_31_gram2446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2446_run0 0 0 3 7 (39811208868844) false).map Grid.toRows)
private def box27686_31_gram2446_left : Option (Grid 12) := box27686_31_gram2446_leftRows.map Grid.ofRows
private theorem box27686_31_gram2446_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2446_run0 0 0 3 7 (39811208868844) false = box27686_31_gram2446_left := by decide +kernel

private def box27686_31_gram2446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2446_run0 0 0 3 7 (39811208868844) true).map Grid.toRows)
private def box27686_31_gram2446_right : Option (Grid 12) := box27686_31_gram2446_rightRows.map Grid.ofRows
private theorem box27686_31_gram2446_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2446_run0 0 0 3 7 (39811208868844) true = box27686_31_gram2446_right := by decide +kernel

private def box27686_31_gram2447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2446_left.bind (run row27686Orientation.signs 32 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b39761a5b265b184a62197409140b7a852b661a5a67575a392a390a3849381939873b573a273827391732173ba81a62132a0a94097409140b7a8b2a8b398b19884a743a790a381939873a2738273917321736152ba81b781b48185715471537132a0a94097409140b19887a375a390a38493b19381939873a273527391732173a0735371a341403132a0a94097409140b3a8b39843a7b18487a375a390a39873a273a0735371a341403132a0a940974043a787a375a38493a273a0734371703132a0))).map Grid.toRows)
private def box27686_31_gram2447_run0 : Option (Grid 12) := box27686_31_gram2447_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2447_run0_eq : (box27686_31_gram2446_left.bind (run row27686Orientation.signs 32 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b39761a5b265b184a62197409140b7a852b661a5a67575a392a390a3849381939873b573a273827391732173ba81a62132a0a94097409140b7a8b2a8b398b19884a743a790a381939873a2738273917321736152ba81b781b48185715471537132a0a94097409140b19887a375a390a38493b19381939873a273527391732173a0735371a341403132a0a94097409140b3a8b39843a7b18487a375a390a39873a273a0735371a341403132a0a940974043a787a375a38493a273a0734371703132a0)) = box27686_31_gram2447_run0 := by decide +kernel

private def box27686_31_gram2447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2447_run0.bind (run row27686Orientation.signs 32 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b39761a5b265b184a62197409140b7a852b661a5a67575a392a390a3849381939873b573a273827391732173ba81a62132a0a94097409140b7a8b2a8b398b19884a743a790a381939873a2738273917321736152ba81b781b48185715471537132a0a94097409140b19887a375a390a38493b19381939873a273527391732173a073))).map Grid.toRows)
private def box27686_31_gram2447_run32 : Option (Grid 12) := box27686_31_gram2447_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2447_run32_eq : (box27686_31_gram2447_run0.bind (run row27686Orientation.signs 32 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b39761a5b265b184a62197409140b7a852b661a5a67575a392a390a3849381939873b573a273827391732173ba81a62132a0a94097409140b7a8b2a8b398b19884a743a790a381939873a2738273917321736152ba81b781b48185715471537132a0a94097409140b19887a375a390a38493b19381939873a273527391732173a073)) = box27686_31_gram2447_run32 := by decide +kernel

private def box27686_31_gram2447_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2447_run32.bind (run row27686Orientation.signs 32 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b39761a5b265b184a62197409140b7a852b661a5a67575a392a390a3849381939873b573a273827391732173ba81a62132a0a94097409140b7a8b2a8b398b19884a7))).map Grid.toRows)
private def box27686_31_gram2447_run64 : Option (Grid 12) := box27686_31_gram2447_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2447_run64_eq : (box27686_31_gram2447_run32.bind (run row27686Orientation.signs 32 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b39761a5b265b184a62197409140b7a852b661a5a67575a392a390a3849381939873b573a273827391732173ba81a62132a0a94097409140b7a8b2a8b398b19884a7)) = box27686_31_gram2447_run64 := by decide +kernel

private def box27686_31_gram2447_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2447_run64.bind (run row27686Orientation.signs 32 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b397))).map Grid.toRows)
private def box27686_31_gram2447_run96 : Option (Grid 12) := box27686_31_gram2447_run96Rows.map Grid.ofRows
private theorem box27686_31_gram2447_run96_eq : (box27686_31_gram2447_run64.bind (run row27686Orientation.signs 32 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b397)) = box27686_31_gram2447_run96 := by decide +kernel

private def box27686_31_gram2447_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2447_run96.bind (run row27686Orientation.signs 5 0xb18686b561a5b17585b4))).map Grid.toRows)
private def box27686_31_gram2447_run128 : Option (Grid 12) := box27686_31_gram2447_run128Rows.map Grid.ofRows
private theorem box27686_31_gram2447_run128_eq : (box27686_31_gram2447_run96.bind (run row27686Orientation.signs 5 0xb18686b561a5b17585b4)) = box27686_31_gram2447_run128 := by decide +kernel

private theorem box27686_31_gram2447_run : box27686_31_gram2446_left.bind (run row27686Orientation.signs 133 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b39761a5b265b184a62197409140b7a852b661a5a67575a392a390a3849381939873b573a273827391732173ba81a62132a0a94097409140b7a8b2a8b398b19884a743a790a381939873a2738273917321736152ba81b781b48185715471537132a0a94097409140b19887a375a390a38493b19381939873a273527391732173a0735371a341403132a0a94097409140b3a8b39843a7b18487a375a390a39873a273a0735371a341403132a0a940974043a787a375a38493a273a0734371703132a0) = box27686_31_gram2447_run128 :=
  run_from_eq row27686Orientation.signs 32 101 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b39761a5b265b184a62197409140b7a852b661a5a67575a392a390a3849381939873b573a273827391732173ba81a62132a0a94097409140b7a8b2a8b398b19884a743a790a381939873a2738273917321736152ba81b781b48185715471537132a0a94097409140b19887a375a390a38493b19381939873a273527391732173a0735371a341403132a0a94097409140b3a8b39843a7b18487a375a390a39873a273a0735371a341403132a0a940974043a787a375a38493a273a0734371703132a0 box27686_31_gram2447_run0_eq (run_from_eq row27686Orientation.signs 32 69 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b39761a5b265b184a62197409140b7a852b661a5a67575a392a390a3849381939873b573a273827391732173ba81a62132a0a94097409140b7a8b2a8b398b19884a743a790a381939873a2738273917321736152ba81b781b48185715471537132a0a94097409140b19887a375a390a38493b19381939873a273527391732173a073 box27686_31_gram2447_run32_eq (run_from_eq row27686Orientation.signs 32 37 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b39761a5b265b184a62197409140b7a852b661a5a67575a392a390a3849381939873b573a273827391732173ba81a62132a0a94097409140b7a8b2a8b398b19884a7 box27686_31_gram2447_run64_eq (run_from_eq row27686Orientation.signs 32 5 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b397 box27686_31_gram2447_run96_eq (box27686_31_gram2447_run128_eq))))

def box27686_31_gram2447 : Tree 12 := .close 133 0xb18686b561a5b17585b4b493b1938193b573b3a2b562ba32b7328471b261a6218621b7a8b2a8b19885b652b661a5b375b57352739173ba92b792b162b261a621862192a0b2a8b198b39761a5b265b184a62197409140b7a852b661a5a67575a392a390a3849381939873b573a273827391732173ba81a62132a0a94097409140b7a8b2a8b398b19884a743a790a381939873a2738273917321736152ba81b781b48185715471537132a0a94097409140b19887a375a390a38493b19381939873a273527391732173a0735371a341403132a0a94097409140b3a8b39843a7b18487a375a390a39873a273a0735371a341403132a0a940974043a787a375a38493a273a0734371703132a0
private theorem box27686_31_gram2447_checked : box27686_31_gram2447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2446_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2447_run (by decide +kernel)

private def box27686_31_gram2448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2446_right.bind (run row27686Orientation.signs 32 0x529696a392a39573a2735273a653a621632132a0a940974063a996b861a5967575a390a398739573a27321735371a3414031a6218621762132a0a9409740954086b943a761a587a396a375a390a381939873a27382732173a073a6539143635276325371a341543150314031a62132a0a9409740914043a761a5a67587a375a390a3a27352732173a07376a263725371a3414031a62132a0a94043a775a3a2732173a0736371537132717531703132a0))).map Grid.toRows)
private def box27686_31_gram2448_run0 : Option (Grid 12) := box27686_31_gram2448_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2448_run0_eq : (box27686_31_gram2446_right.bind (run row27686Orientation.signs 32 0x529696a392a39573a2735273a653a621632132a0a940974063a996b861a5967575a390a398739573a27321735371a3414031a6218621762132a0a9409740954086b943a761a587a396a375a390a381939873a27382732173a073a6539143635276325371a341543150314031a62132a0a9409740914043a761a5a67587a375a390a3a27352732173a07376a263725371a3414031a62132a0a94043a775a3a2732173a0736371537132717531703132a0)) = box27686_31_gram2448_run0 := by decide +kernel

private def box27686_31_gram2448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2448_run0.bind (run row27686Orientation.signs 32 0x529696a392a39573a2735273a653a621632132a0a940974063a996b861a5967575a390a398739573a27321735371a3414031a6218621762132a0a9409740954086b943a761a587a396a375a390a381939873a27382732173a073a6539143635276325371a341543150314031a62132a0))).map Grid.toRows)
private def box27686_31_gram2448_run32 : Option (Grid 12) := box27686_31_gram2448_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2448_run32_eq : (box27686_31_gram2448_run0.bind (run row27686Orientation.signs 32 0x529696a392a39573a2735273a653a621632132a0a940974063a996b861a5967575a390a398739573a27321735371a3414031a6218621762132a0a9409740954086b943a761a587a396a375a390a381939873a27382732173a073a6539143635276325371a341543150314031a62132a0)) = box27686_31_gram2448_run32 := by decide +kernel

private def box27686_31_gram2448_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2448_run32.bind (run row27686Orientation.signs 24 0x529696a392a39573a2735273a653a621632132a0a940974063a996b861a5967575a390a398739573a27321735371a341))).map Grid.toRows)
private def box27686_31_gram2448_run64 : Option (Grid 12) := box27686_31_gram2448_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2448_run64_eq : (box27686_31_gram2448_run32.bind (run row27686Orientation.signs 24 0x529696a392a39573a2735273a653a621632132a0a940974063a996b861a5967575a390a398739573a27321735371a341)) = box27686_31_gram2448_run64 := by decide +kernel

private theorem box27686_31_gram2448_run : box27686_31_gram2446_right.bind (run row27686Orientation.signs 88 0x529696a392a39573a2735273a653a621632132a0a940974063a996b861a5967575a390a398739573a27321735371a3414031a6218621762132a0a9409740954086b943a761a587a396a375a390a381939873a27382732173a073a6539143635276325371a341543150314031a62132a0a9409740914043a761a5a67587a375a390a3a27352732173a07376a263725371a3414031a62132a0a94043a775a3a2732173a0736371537132717531703132a0) = box27686_31_gram2448_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x529696a392a39573a2735273a653a621632132a0a940974063a996b861a5967575a390a398739573a27321735371a3414031a6218621762132a0a9409740954086b943a761a587a396a375a390a381939873a27382732173a073a6539143635276325371a341543150314031a62132a0a9409740914043a761a5a67587a375a390a3a27352732173a07376a263725371a3414031a62132a0a94043a775a3a2732173a0736371537132717531703132a0 box27686_31_gram2448_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x529696a392a39573a2735273a653a621632132a0a940974063a996b861a5967575a390a398739573a27321735371a3414031a6218621762132a0a9409740954086b943a761a587a396a375a390a381939873a27382732173a073a6539143635276325371a341543150314031a62132a0 box27686_31_gram2448_run32_eq (box27686_31_gram2448_run64_eq))

def box27686_31_gram2448 : Tree 12 := .close 88 0x529696a392a39573a2735273a653a621632132a0a940974063a996b861a5967575a390a398739573a27321735371a3414031a6218621762132a0a9409740954086b943a761a587a396a375a390a381939873a27382732173a073a6539143635276325371a341543150314031a62132a0a9409740914043a761a5a67587a375a390a3a27352732173a07376a263725371a3414031a62132a0a94043a775a3a2732173a0736371537132717531703132a0
private theorem box27686_31_gram2448_checked : box27686_31_gram2448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2446_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2448_run (by decide +kernel)

def box27686_31_gram2446 : Tree 12 := .split 24 0xa273a341403132a043a775a390a3a273a34132a0a94043a7a273a07332a0a3414031a273a073a47153714371703132a0 3 7 (39811208868844) box27686_31_gram2447 box27686_31_gram2448
private theorem box27686_31_gram2446_checked : box27686_31_gram2446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2444_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2446_run box27686_31_gram2446_left_eq box27686_31_gram2446_right_eq box27686_31_gram2447_checked box27686_31_gram2448_checked

def box27686_31_gram2444 : Tree 12 := .split 25 0x403175a3a27392735371a34132a0984084a743a761a5a273a0738073a341327043a7a67587a375a370a382a1a471a051a341 1 7 (-106546193237363) box27686_31_gram2445 box27686_31_gram2446
private theorem box27686_31_gram2444_checked : box27686_31_gram2444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2432_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2444_run box27686_31_gram2444_left_eq box27686_31_gram2444_right_eq box27686_31_gram2445_checked box27686_31_gram2446_checked

def box27686_31_gram2432 : Tree 12 := .split 1 0x7031 1 10 (153676122173985) box27686_31_gram2433 box27686_31_gram2444
theorem box27686_31_gram2432_checked : box27686_31_gram2432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2412_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2432_run box27686_31_gram2432_left_eq box27686_31_gram2432_right_eq box27686_31_gram2433_checked box27686_31_gram2444_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
