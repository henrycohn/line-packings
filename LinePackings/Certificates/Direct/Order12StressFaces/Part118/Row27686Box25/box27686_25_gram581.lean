module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram569_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_25_gram581_run0 : Option (Grid 12) := box27686_25_gram581_run0Rows.map Grid.ofRows
private theorem box27686_25_gram581_run0_eq : (box27686_25_gram569_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_25_gram581_run0 := by decide +kernel

private theorem box27686_25_gram581_run : box27686_25_gram569_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_25_gram581_run0 :=
  box27686_25_gram581_run0_eq

private def box27686_25_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram581_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram581_left : Option (Grid 12) := box27686_25_gram581_leftRows.map Grid.ofRows
private theorem box27686_25_gram581_left_eq : splitChild? row27686Orientation.signs box27686_25_gram581_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram581_left := by decide +kernel

private def box27686_25_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram581_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram581_right : Option (Grid 12) := box27686_25_gram581_rightRows.map Grid.ofRows
private theorem box27686_25_gram581_right_eq : splitChild? row27686Orientation.signs box27686_25_gram581_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram581_right := by decide +kernel

private def box27686_25_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram581_left.bind (run row27686Orientation.signs 13 0x984084938073987184714031974087a38473a371437197417031))).map Grid.toRows)
private def box27686_25_gram582_run0 : Option (Grid 12) := box27686_25_gram582_run0Rows.map Grid.ofRows
private theorem box27686_25_gram582_run0_eq : (box27686_25_gram581_left.bind (run row27686Orientation.signs 13 0x984084938073987184714031974087a38473a371437197417031)) = box27686_25_gram582_run0 := by decide +kernel

private theorem box27686_25_gram582_run : box27686_25_gram581_left.bind (run row27686Orientation.signs 13 0x984084938073987184714031974087a38473a371437197417031) = box27686_25_gram582_run0 :=
  box27686_25_gram582_run0_eq

private def box27686_25_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram582_run0 0 0 1 10 (151801487603032) false).map Grid.toRows)
private def box27686_25_gram582_left : Option (Grid 12) := box27686_25_gram582_leftRows.map Grid.ofRows
private theorem box27686_25_gram582_left_eq : splitChild? row27686Orientation.signs box27686_25_gram582_run0 0 0 1 10 (151801487603032) false = box27686_25_gram582_left := by decide +kernel

private def box27686_25_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram582_run0 0 0 1 10 (151801487603032) true).map Grid.toRows)
private def box27686_25_gram582_right : Option (Grid 12) := box27686_25_gram582_rightRows.map Grid.ofRows
private theorem box27686_25_gram582_right_eq : splitChild? row27686Orientation.signs box27686_25_gram582_run0 0 0 1 10 (151801487603032) true = box27686_25_gram582_right := by decide +kernel

private def box27686_25_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram582_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_25_gram583_run0 : Option (Grid 12) := box27686_25_gram583_run0Rows.map Grid.ofRows
private theorem box27686_25_gram583_run0_eq : (box27686_25_gram582_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_25_gram583_run0 := by decide +kernel

private theorem box27686_25_gram583_run : box27686_25_gram582_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_25_gram583_run0 :=
  box27686_25_gram583_run0_eq

private def box27686_25_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram583_run0 0 0 3 7 (-9832174715745) false).map Grid.toRows)
private def box27686_25_gram583_left : Option (Grid 12) := box27686_25_gram583_leftRows.map Grid.ofRows
private theorem box27686_25_gram583_left_eq : splitChild? row27686Orientation.signs box27686_25_gram583_run0 0 0 3 7 (-9832174715745) false = box27686_25_gram583_left := by decide +kernel

private def box27686_25_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram583_run0 0 0 3 7 (-9832174715745) true).map Grid.toRows)
private def box27686_25_gram583_right : Option (Grid 12) := box27686_25_gram583_rightRows.map Grid.ofRows
private theorem box27686_25_gram583_right_eq : splitChild? row27686Orientation.signs box27686_25_gram583_run0 0 0 3 7 (-9832174715745) true = box27686_25_gram583_right := by decide +kernel

private def box27686_25_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram583_left.bind (run row27686Orientation.signs 32 0xa3b9a3b8b387b375ba93b793a940a9b8b7a8b3759073ba32b732b26597a3b573a9b8b7a8ba81b781a940b398b198b193987381739740b39887939873a273527391735371a04140313270974087a3a0739073a37143717031))).map Grid.toRows)
private def box27686_25_gram584_run0 : Option (Grid 12) := box27686_25_gram584_run0Rows.map Grid.ofRows
private theorem box27686_25_gram584_run0_eq : (box27686_25_gram583_left.bind (run row27686Orientation.signs 32 0xa3b9a3b8b387b375ba93b793a940a9b8b7a8b3759073ba32b732b26597a3b573a9b8b7a8ba81b781a940b398b198b193987381739740b39887939873a273527391735371a04140313270974087a3a0739073a37143717031)) = box27686_25_gram584_run0 := by decide +kernel

private def box27686_25_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram584_run0.bind (run row27686Orientation.signs 12 0xa3b9a3b8b387b375ba93b793a940a9b8b7a8b3759073ba32))).map Grid.toRows)
private def box27686_25_gram584_run32 : Option (Grid 12) := box27686_25_gram584_run32Rows.map Grid.ofRows
private theorem box27686_25_gram584_run32_eq : (box27686_25_gram584_run0.bind (run row27686Orientation.signs 12 0xa3b9a3b8b387b375ba93b793a940a9b8b7a8b3759073ba32)) = box27686_25_gram584_run32 := by decide +kernel

private theorem box27686_25_gram584_run : box27686_25_gram583_left.bind (run row27686Orientation.signs 44 0xa3b9a3b8b387b375ba93b793a940a9b8b7a8b3759073ba32b732b26597a3b573a9b8b7a8ba81b781a940b398b198b193987381739740b39887939873a273527391735371a04140313270974087a3a0739073a37143717031) = box27686_25_gram584_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa3b9a3b8b387b375ba93b793a940a9b8b7a8b3759073ba32b732b26597a3b573a9b8b7a8ba81b781a940b398b198b193987381739740b39887939873a273527391735371a04140313270974087a3a0739073a37143717031 box27686_25_gram584_run0_eq (box27686_25_gram584_run32_eq)

def box27686_25_gram584 : Tree 12 := .close 44 0xa3b9a3b8b387b375ba93b793a940a9b8b7a8b3759073ba32b732b26597a3b573a9b8b7a8ba81b781a940b398b198b193987381739740b39887939873a273527391735371a04140313270974087a3a0739073a37143717031
private theorem box27686_25_gram584_checked : box27686_25_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram583_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram584_run (by decide +kernel)

private def box27686_25_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram583_right.bind (run row27686Orientation.signs 18 0xb783a940b398b794879397839873974087a39073a051a341403132709740507343717031))).map Grid.toRows)
private def box27686_25_gram585_run0 : Option (Grid 12) := box27686_25_gram585_run0Rows.map Grid.ofRows
private theorem box27686_25_gram585_run0_eq : (box27686_25_gram583_right.bind (run row27686Orientation.signs 18 0xb783a940b398b794879397839873974087a39073a051a341403132709740507343717031)) = box27686_25_gram585_run0 := by decide +kernel

private theorem box27686_25_gram585_run : box27686_25_gram583_right.bind (run row27686Orientation.signs 18 0xb783a940b398b794879397839873974087a39073a051a341403132709740507343717031) = box27686_25_gram585_run0 :=
  box27686_25_gram585_run0_eq

private def box27686_25_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram585_run0 0 0 1 7 (-112192280715561) false).map Grid.toRows)
private def box27686_25_gram585_left : Option (Grid 12) := box27686_25_gram585_leftRows.map Grid.ofRows
private theorem box27686_25_gram585_left_eq : splitChild? row27686Orientation.signs box27686_25_gram585_run0 0 0 1 7 (-112192280715561) false = box27686_25_gram585_left := by decide +kernel

private def box27686_25_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram585_run0 0 0 1 7 (-112192280715561) true).map Grid.toRows)
private def box27686_25_gram585_right : Option (Grid 12) := box27686_25_gram585_rightRows.map Grid.ofRows
private theorem box27686_25_gram585_right_eq : splitChild? row27686Orientation.signs box27686_25_gram585_run0 0 0 1 7 (-112192280715561) true = box27686_25_gram585_right := by decide +kernel

private def box27686_25_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram585_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a882a7b26587939873b573a27382735273ba81b78153713270a9409740b198b79497a387a3b193a9838173914375a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram586_run0 : Option (Grid 12) := box27686_25_gram586_run0Rows.map Grid.ofRows
private theorem box27686_25_gram586_run0_eq : (box27686_25_gram585_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a882a7b26587939873b573a27382735273ba81b78153713270a9409740b198b79497a387a3b193a9838173914375a1a471a37143717031)) = box27686_25_gram586_run0 := by decide +kernel

private def box27686_25_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram586_run0.bind (run row27686Orientation.signs 2 0xb753b562))).map Grid.toRows)
private def box27686_25_gram586_run32 : Option (Grid 12) := box27686_25_gram586_run32Rows.map Grid.ofRows
private theorem box27686_25_gram586_run32_eq : (box27686_25_gram586_run0.bind (run row27686Orientation.signs 2 0xb753b562)) = box27686_25_gram586_run32 := by decide +kernel

private theorem box27686_25_gram586_run : box27686_25_gram585_left.bind (run row27686Orientation.signs 34 0xb753b562b732b3a9a9b8b7a8b2a882a7b26587939873b573a27382735273ba81b78153713270a9409740b198b79497a387a3b193a9838173914375a1a471a37143717031) = box27686_25_gram586_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb753b562b732b3a9a9b8b7a8b2a882a7b26587939873b573a27382735273ba81b78153713270a9409740b198b79497a387a3b193a9838173914375a1a471a37143717031 box27686_25_gram586_run0_eq (box27686_25_gram586_run32_eq)

def box27686_25_gram586 : Tree 12 := .close 34 0xb753b562b732b3a9a9b8b7a8b2a882a7b26587939873b573a27382735273ba81b78153713270a9409740b198b79497a387a3b193a9838173914375a1a471a37143717031
private theorem box27686_25_gram586_checked : box27686_25_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram585_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram586_run (by decide +kernel)

private def box27686_25_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram585_right.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a8b375b2659873b573a27382735273b792ba81537192a03270a9409740b198b265b79497a387a392a390a3b193a983b573a27352738173a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram587_run0 : Option (Grid 12) := box27686_25_gram587_run0Rows.map Grid.ofRows
private theorem box27686_25_gram587_run0_eq : (box27686_25_gram585_right.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a8b375b2659873b573a27382735273b792ba81537192a03270a9409740b198b265b79497a387a392a390a3b193a983b573a27352738173a073914375a1a471a371537143717031)) = box27686_25_gram587_run0 := by decide +kernel

private def box27686_25_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram587_run0.bind (run row27686Orientation.signs 9 0xb253b562b532b3a9a9b8b2a8b375b2659873))).map Grid.toRows)
private def box27686_25_gram587_run32 : Option (Grid 12) := box27686_25_gram587_run32Rows.map Grid.ofRows
private theorem box27686_25_gram587_run32_eq : (box27686_25_gram587_run0.bind (run row27686Orientation.signs 9 0xb253b562b532b3a9a9b8b2a8b375b2659873)) = box27686_25_gram587_run32 := by decide +kernel

private theorem box27686_25_gram587_run : box27686_25_gram585_right.bind (run row27686Orientation.signs 41 0xb253b562b532b3a9a9b8b2a8b375b2659873b573a27382735273b792ba81537192a03270a9409740b198b265b79497a387a392a390a3b193a983b573a27352738173a073914375a1a471a371537143717031) = box27686_25_gram587_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb253b562b532b3a9a9b8b2a8b375b2659873b573a27382735273b792ba81537192a03270a9409740b198b265b79497a387a392a390a3b193a983b573a27352738173a073914375a1a471a371537143717031 box27686_25_gram587_run0_eq (box27686_25_gram587_run32_eq)

def box27686_25_gram587 : Tree 12 := .close 41 0xb253b562b532b3a9a9b8b2a8b375b2659873b573a27382735273b792ba81537192a03270a9409740b198b265b79497a387a392a390a3b193a983b573a27352738173a073914375a1a471a371537143717031
private theorem box27686_25_gram587_checked : box27686_25_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram585_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram587_run (by decide +kernel)

def box27686_25_gram585 : Tree 12 := .split 18 0xb783a940b398b794879397839873974087a39073a051a341403132709740507343717031 1 7 (-112192280715561) box27686_25_gram586 box27686_25_gram587
private theorem box27686_25_gram585_checked : box27686_25_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram583_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram585_run box27686_25_gram585_left_eq box27686_25_gram585_right_eq box27686_25_gram586_checked box27686_25_gram587_checked

def box27686_25_gram583 : Tree 12 := .split 2 0x75a1a471 3 7 (-9832174715745) box27686_25_gram584 box27686_25_gram585
private theorem box27686_25_gram583_checked : box27686_25_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram582_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram583_run box27686_25_gram583_left_eq box27686_25_gram583_right_eq box27686_25_gram584_checked box27686_25_gram585_checked

private def box27686_25_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram582_right.bind (run row27686Orientation.signs 14 0x974090a3a0515031a94087a3a98350735371a341a04175a1a471a031))).map Grid.toRows)
private def box27686_25_gram588_run0 : Option (Grid 12) := box27686_25_gram588_run0Rows.map Grid.ofRows
private theorem box27686_25_gram588_run0_eq : (box27686_25_gram582_right.bind (run row27686Orientation.signs 14 0x974090a3a0515031a94087a3a98350735371a341a04175a1a471a031)) = box27686_25_gram588_run0 := by decide +kernel

private theorem box27686_25_gram588_run : box27686_25_gram582_right.bind (run row27686Orientation.signs 14 0x974090a3a0515031a94087a3a98350735371a341a04175a1a471a031) = box27686_25_gram588_run0 :=
  box27686_25_gram588_run0_eq

private def box27686_25_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram588_run0 0 0 3 7 (-9832174715745) false).map Grid.toRows)
private def box27686_25_gram588_left : Option (Grid 12) := box27686_25_gram588_leftRows.map Grid.ofRows
private theorem box27686_25_gram588_left_eq : splitChild? row27686Orientation.signs box27686_25_gram588_run0 0 0 3 7 (-9832174715745) false = box27686_25_gram588_left := by decide +kernel

private def box27686_25_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram588_run0 0 0 3 7 (-9832174715745) true).map Grid.toRows)
private def box27686_25_gram588_right : Option (Grid 12) := box27686_25_gram588_rightRows.map Grid.ofRows
private theorem box27686_25_gram588_right_eq : splitChild? row27686Orientation.signs box27686_25_gram588_run0 0 0 3 7 (-9832174715745) true = box27686_25_gram588_right := by decide +kernel

private def box27686_25_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram588_left.bind (run row27686Orientation.signs 32 0x73b5b79597a3b573b562b732a9b895b8b7a8b2a8b398b26587939873b573957385738273ba81b78185719740b7a8b398b1988793b193ba839873a2735273917381735371403132709740b39887a375a387939873a37143717031))).map Grid.toRows)
private def box27686_25_gram589_run0 : Option (Grid 12) := box27686_25_gram589_run0Rows.map Grid.ofRows
private theorem box27686_25_gram589_run0_eq : (box27686_25_gram588_left.bind (run row27686Orientation.signs 32 0x73b5b79597a3b573b562b732a9b895b8b7a8b2a8b398b26587939873b573957385738273ba81b78185719740b7a8b398b1988793b193ba839873a2735273917381735371403132709740b39887a375a387939873a37143717031)) = box27686_25_gram589_run0 := by decide +kernel

private def box27686_25_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram589_run0.bind (run row27686Orientation.signs 13 0x73b5b79597a3b573b562b732a9b895b8b7a8b2a8b398b2658793))).map Grid.toRows)
private def box27686_25_gram589_run32 : Option (Grid 12) := box27686_25_gram589_run32Rows.map Grid.ofRows
private theorem box27686_25_gram589_run32_eq : (box27686_25_gram589_run0.bind (run row27686Orientation.signs 13 0x73b5b79597a3b573b562b732a9b895b8b7a8b2a8b398b2658793)) = box27686_25_gram589_run32 := by decide +kernel

private theorem box27686_25_gram589_run : box27686_25_gram588_left.bind (run row27686Orientation.signs 45 0x73b5b79597a3b573b562b732a9b895b8b7a8b2a8b398b26587939873b573957385738273ba81b78185719740b7a8b398b1988793b193ba839873a2735273917381735371403132709740b39887a375a387939873a37143717031) = box27686_25_gram589_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x73b5b79597a3b573b562b732a9b895b8b7a8b2a8b398b26587939873b573957385738273ba81b78185719740b7a8b398b1988793b193ba839873a2735273917381735371403132709740b39887a375a387939873a37143717031 box27686_25_gram589_run0_eq (box27686_25_gram589_run32_eq)

def box27686_25_gram589 : Tree 12 := .close 45 0x73b5b79597a3b573b562b732a9b895b8b7a8b2a8b398b26587939873b573957385738273ba81b78185719740b7a8b398b1988793b193ba839873a2735273917381735371403132709740b39887a375a387939873a37143717031
private theorem box27686_25_gram589_checked : box27686_25_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram588_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram589_run (by decide +kernel)

private def box27686_25_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram588_right.bind (run row27686Orientation.signs 28 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba8398739740b3989873a2735273917340313270974043717031))).map Grid.toRows)
private def box27686_25_gram590_run0 : Option (Grid 12) := box27686_25_gram590_run0Rows.map Grid.ofRows
private theorem box27686_25_gram590_run0_eq : (box27686_25_gram588_right.bind (run row27686Orientation.signs 28 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba8398739740b3989873a2735273917340313270974043717031)) = box27686_25_gram590_run0 := by decide +kernel

private theorem box27686_25_gram590_run : box27686_25_gram588_right.bind (run row27686Orientation.signs 28 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba8398739740b3989873a2735273917340313270974043717031) = box27686_25_gram590_run0 :=
  box27686_25_gram590_run0_eq

def box27686_25_gram590 : Tree 12 := .close 28 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba8398739740b3989873a2735273917340313270974043717031
private theorem box27686_25_gram590_checked : box27686_25_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram588_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram590_run (by decide +kernel)

def box27686_25_gram588 : Tree 12 := .split 14 0x974090a3a0515031a94087a3a98350735371a341a04175a1a471a031 3 7 (-9832174715745) box27686_25_gram589 box27686_25_gram590
private theorem box27686_25_gram588_checked : box27686_25_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram582_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram588_run box27686_25_gram588_left_eq box27686_25_gram588_right_eq box27686_25_gram589_checked box27686_25_gram590_checked

def box27686_25_gram582 : Tree 12 := .split 13 0x984084938073987184714031974087a38473a371437197417031 1 10 (151801487603032) box27686_25_gram583 box27686_25_gram588
private theorem box27686_25_gram582_checked : box27686_25_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram581_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram582_run box27686_25_gram582_left_eq box27686_25_gram582_right_eq box27686_25_gram583_checked box27686_25_gram588_checked

private def box27686_25_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram581_right.bind (run row27686Orientation.signs 18 0x9840849398a384719731503140313270a94084a787a3a0738073a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram591_run0 : Option (Grid 12) := box27686_25_gram591_run0Rows.map Grid.ofRows
private theorem box27686_25_gram591_run0_eq : (box27686_25_gram581_right.bind (run row27686Orientation.signs 18 0x9840849398a384719731503140313270a94084a787a3a0738073a471a371537143717031)) = box27686_25_gram591_run0 := by decide +kernel

private theorem box27686_25_gram591_run : box27686_25_gram581_right.bind (run row27686Orientation.signs 18 0x9840849398a384719731503140313270a94084a787a3a0738073a471a371537143717031) = box27686_25_gram591_run0 :=
  box27686_25_gram591_run0_eq

private def box27686_25_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram591_run0 0 0 1 10 (151801487603032) false).map Grid.toRows)
private def box27686_25_gram591_left : Option (Grid 12) := box27686_25_gram591_leftRows.map Grid.ofRows
private theorem box27686_25_gram591_left_eq : splitChild? row27686Orientation.signs box27686_25_gram591_run0 0 0 1 10 (151801487603032) false = box27686_25_gram591_left := by decide +kernel

private def box27686_25_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram591_run0 0 0 1 10 (151801487603032) true).map Grid.toRows)
private def box27686_25_gram591_right : Option (Grid 12) := box27686_25_gram591_rightRows.map Grid.ofRows
private theorem box27686_25_gram591_right_eq : splitChild? row27686Orientation.signs box27686_25_gram591_run0 0 0 1 10 (151801487603032) true = box27686_25_gram591_right := by decide +kernel

private def box27686_25_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram591_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_25_gram592_run0 : Option (Grid 12) := box27686_25_gram592_run0Rows.map Grid.ofRows
private theorem box27686_25_gram592_run0_eq : (box27686_25_gram591_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_25_gram592_run0 := by decide +kernel

private theorem box27686_25_gram592_run : box27686_25_gram591_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_25_gram592_run0 :=
  box27686_25_gram592_run0_eq

private def box27686_25_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram592_run0 0 0 3 7 (-9832174715745) false).map Grid.toRows)
private def box27686_25_gram592_left : Option (Grid 12) := box27686_25_gram592_leftRows.map Grid.ofRows
private theorem box27686_25_gram592_left_eq : splitChild? row27686Orientation.signs box27686_25_gram592_run0 0 0 3 7 (-9832174715745) false = box27686_25_gram592_left := by decide +kernel

private def box27686_25_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram592_run0 0 0 3 7 (-9832174715745) true).map Grid.toRows)
private def box27686_25_gram592_right : Option (Grid 12) := box27686_25_gram592_rightRows.map Grid.ofRows
private theorem box27686_25_gram592_right_eq : splitChild? row27686Orientation.signs box27686_25_gram592_run0 0 0 3 7 (-9832174715745) true = box27686_25_gram592_right := by decide +kernel

private def box27686_25_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram592_left.bind (run row27686Orientation.signs 10 0x6320527360524031327075a35273537143717031))).map Grid.toRows)
private def box27686_25_gram593_run0 : Option (Grid 12) := box27686_25_gram593_run0Rows.map Grid.ofRows
private theorem box27686_25_gram593_run0_eq : (box27686_25_gram592_left.bind (run row27686Orientation.signs 10 0x6320527360524031327075a35273537143717031)) = box27686_25_gram593_run0 := by decide +kernel

private theorem box27686_25_gram593_run : box27686_25_gram592_left.bind (run row27686Orientation.signs 10 0x6320527360524031327075a35273537143717031) = box27686_25_gram593_run0 :=
  box27686_25_gram593_run0_eq

private def box27686_25_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram593_run0 0 0 1 7 (-100851307866963) false).map Grid.toRows)
private def box27686_25_gram593_left : Option (Grid 12) := box27686_25_gram593_leftRows.map Grid.ofRows
private theorem box27686_25_gram593_left_eq : splitChild? row27686Orientation.signs box27686_25_gram593_run0 0 0 1 7 (-100851307866963) false = box27686_25_gram593_left := by decide +kernel

private def box27686_25_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram593_run0 0 0 1 7 (-100851307866963) true).map Grid.toRows)
private def box27686_25_gram593_right : Option (Grid 12) := box27686_25_gram593_rightRows.map Grid.ofRows
private theorem box27686_25_gram593_right_eq : splitChild? row27686Orientation.signs box27686_25_gram593_run0 0 0 1 7 (-100851307866963) true = box27686_25_gram593_right := by decide +kernel

private def box27686_25_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram593_left.bind (run row27686Orientation.signs 32 0x85b9b59898b695b698739673b57395738573769263527632857153718621632192a0974086b9b39861a5b79492a38793b7839873a27382735273817321739073a65363529671874140313270a9409740914061a587a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram594_run0 : Option (Grid 12) := box27686_25_gram594_run0Rows.map Grid.ofRows
private theorem box27686_25_gram594_run0_eq : (box27686_25_gram593_left.bind (run row27686Orientation.signs 32 0x85b9b59898b695b698739673b57395738573769263527632857153718621632192a0974086b9b39861a5b79492a38793b7839873a27382735273817321739073a65363529671874140313270a9409740914061a587a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031)) = box27686_25_gram594_run0 := by decide +kernel

private def box27686_25_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram594_run0.bind (run row27686Orientation.signs 28 0x85b9b59898b695b698739673b57395738573769263527632857153718621632192a0974086b9b39861a5b79492a38793b7839873a2738273))).map Grid.toRows)
private def box27686_25_gram594_run32 : Option (Grid 12) := box27686_25_gram594_run32Rows.map Grid.ofRows
private theorem box27686_25_gram594_run32_eq : (box27686_25_gram594_run0.bind (run row27686Orientation.signs 28 0x85b9b59898b695b698739673b57395738573769263527632857153718621632192a0974086b9b39861a5b79492a38793b7839873a2738273)) = box27686_25_gram594_run32 := by decide +kernel

private theorem box27686_25_gram594_run : box27686_25_gram593_left.bind (run row27686Orientation.signs 60 0x85b9b59898b695b698739673b57395738573769263527632857153718621632192a0974086b9b39861a5b79492a38793b7839873a27382735273817321739073a65363529671874140313270a9409740914061a587a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031) = box27686_25_gram594_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x85b9b59898b695b698739673b57395738573769263527632857153718621632192a0974086b9b39861a5b79492a38793b7839873a27382735273817321739073a65363529671874140313270a9409740914061a587a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031 box27686_25_gram594_run0_eq (box27686_25_gram594_run32_eq)

def box27686_25_gram594 : Tree 12 := .close 60 0x85b9b59898b695b698739673b57395738573769263527632857153718621632192a0974086b9b39861a5b79492a38793b7839873a27382735273817321739073a65363529671874140313270a9409740914061a587a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_25_gram594_checked : box27686_25_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram593_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram594_run (by decide +kernel)

private def box27686_25_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram593_right.bind (run row27686Orientation.signs 32 0x529692a3967395735273769295626352763253719621632192a0a940961061a575a392a390a3a27352732173635260523270a9409740a0735073a6539143635275a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram595_run0 : Option (Grid 12) := box27686_25_gram595_run0Rows.map Grid.ofRows
private theorem box27686_25_gram595_run0_eq : (box27686_25_gram593_right.bind (run row27686Orientation.signs 32 0x529692a3967395735273769295626352763253719621632192a0a940961061a575a392a390a3a27352732173635260523270a9409740a0735073a6539143635275a1a471a371537143717031)) = box27686_25_gram595_run0 := by decide +kernel

private def box27686_25_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram595_run0.bind (run row27686Orientation.signs 6 0x529692a39673957352737692))).map Grid.toRows)
private def box27686_25_gram595_run32 : Option (Grid 12) := box27686_25_gram595_run32Rows.map Grid.ofRows
private theorem box27686_25_gram595_run32_eq : (box27686_25_gram595_run0.bind (run row27686Orientation.signs 6 0x529692a39673957352737692)) = box27686_25_gram595_run32 := by decide +kernel

private theorem box27686_25_gram595_run : box27686_25_gram593_right.bind (run row27686Orientation.signs 38 0x529692a3967395735273769295626352763253719621632192a0a940961061a575a392a390a3a27352732173635260523270a9409740a0735073a6539143635275a1a471a371537143717031) = box27686_25_gram595_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x529692a3967395735273769295626352763253719621632192a0a940961061a575a392a390a3a27352732173635260523270a9409740a0735073a6539143635275a1a471a371537143717031 box27686_25_gram595_run0_eq (box27686_25_gram595_run32_eq)

def box27686_25_gram595 : Tree 12 := .close 38 0x529692a3967395735273769295626352763253719621632192a0a940961061a575a392a390a3a27352732173635260523270a9409740a0735073a6539143635275a1a471a371537143717031
private theorem box27686_25_gram595_checked : box27686_25_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram593_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram595_run (by decide +kernel)

def box27686_25_gram593 : Tree 12 := .split 10 0x6320527360524031327075a35273537143717031 1 7 (-100851307866963) box27686_25_gram594 box27686_25_gram595
private theorem box27686_25_gram593_checked : box27686_25_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram592_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram593_run box27686_25_gram593_left_eq box27686_25_gram593_right_eq box27686_25_gram594_checked box27686_25_gram595_checked

private def box27686_25_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram592_right.bind (run row27686Orientation.signs 3 0x632060525273))).map Grid.toRows)
private def box27686_25_gram596_run0 : Option (Grid 12) := box27686_25_gram596_run0Rows.map Grid.ofRows
private theorem box27686_25_gram596_run0_eq : (box27686_25_gram592_right.bind (run row27686Orientation.signs 3 0x632060525273)) = box27686_25_gram596_run0 := by decide +kernel

private theorem box27686_25_gram596_run : box27686_25_gram592_right.bind (run row27686Orientation.signs 3 0x632060525273) = box27686_25_gram596_run0 :=
  box27686_25_gram596_run0_eq

private def box27686_25_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram596_run0 0 0 1 7 (-100851307866963) false).map Grid.toRows)
private def box27686_25_gram596_left : Option (Grid 12) := box27686_25_gram596_leftRows.map Grid.ofRows
private theorem box27686_25_gram596_left_eq : splitChild? row27686Orientation.signs box27686_25_gram596_run0 0 0 1 7 (-100851307866963) false = box27686_25_gram596_left := by decide +kernel

private def box27686_25_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram596_run0 0 0 1 7 (-100851307866963) true).map Grid.toRows)
private def box27686_25_gram596_right : Option (Grid 12) := box27686_25_gram596_rightRows.map Grid.ofRows
private theorem box27686_25_gram596_right_eq : splitChild? row27686Orientation.signs box27686_25_gram596_run0 0 0 1 7 (-100851307866963) true = box27686_25_gram596_right := by decide +kernel

private def box27686_25_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram596_left.bind (run row27686Orientation.signs 32 0x52969673957352737692635276325371632192a09670a940974075a392a390a3a27352732173635260525371a051503140313270a940a9835273a0735073765375a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram597_run0 : Option (Grid 12) := box27686_25_gram597_run0Rows.map Grid.ofRows
private theorem box27686_25_gram597_run0_eq : (box27686_25_gram596_left.bind (run row27686Orientation.signs 32 0x52969673957352737692635276325371632192a09670a940974075a392a390a3a27352732173635260525371a051503140313270a940a9835273a0735073765375a1a471a371537143717031)) = box27686_25_gram597_run0 := by decide +kernel

private def box27686_25_gram597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram597_run0.bind (run row27686Orientation.signs 6 0x529696739573527376926352))).map Grid.toRows)
private def box27686_25_gram597_run32 : Option (Grid 12) := box27686_25_gram597_run32Rows.map Grid.ofRows
private theorem box27686_25_gram597_run32_eq : (box27686_25_gram597_run0.bind (run row27686Orientation.signs 6 0x529696739573527376926352)) = box27686_25_gram597_run32 := by decide +kernel

private theorem box27686_25_gram597_run : box27686_25_gram596_left.bind (run row27686Orientation.signs 38 0x52969673957352737692635276325371632192a09670a940974075a392a390a3a27352732173635260525371a051503140313270a940a9835273a0735073765375a1a471a371537143717031) = box27686_25_gram597_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52969673957352737692635276325371632192a09670a940974075a392a390a3a27352732173635260525371a051503140313270a940a9835273a0735073765375a1a471a371537143717031 box27686_25_gram597_run0_eq (box27686_25_gram597_run32_eq)

def box27686_25_gram597 : Tree 12 := .close 38 0x52969673957352737692635276325371632192a09670a940974075a392a390a3a27352732173635260525371a051503140313270a940a9835273a0735073765375a1a471a371537143717031
private theorem box27686_25_gram597_checked : box27686_25_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram596_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram597_run (by decide +kernel)

private def box27686_25_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram596_right.bind (run row27686Orientation.signs 31 0x5296967395737692635292a0a9409740961061a592a3a2735273a65363526052503140313270a9405273a0739143904375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram598_run0 : Option (Grid 12) := box27686_25_gram598_run0Rows.map Grid.ofRows
private theorem box27686_25_gram598_run0_eq : (box27686_25_gram596_right.bind (run row27686Orientation.signs 31 0x5296967395737692635292a0a9409740961061a592a3a2735273a65363526052503140313270a9405273a0739143904375a1a471a3716371537143717031)) = box27686_25_gram598_run0 := by decide +kernel

private theorem box27686_25_gram598_run : box27686_25_gram596_right.bind (run row27686Orientation.signs 31 0x5296967395737692635292a0a9409740961061a592a3a2735273a65363526052503140313270a9405273a0739143904375a1a471a3716371537143717031) = box27686_25_gram598_run0 :=
  box27686_25_gram598_run0_eq

def box27686_25_gram598 : Tree 12 := .close 31 0x5296967395737692635292a0a9409740961061a592a3a2735273a65363526052503140313270a9405273a0739143904375a1a471a3716371537143717031
private theorem box27686_25_gram598_checked : box27686_25_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram596_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram598_run (by decide +kernel)

def box27686_25_gram596 : Tree 12 := .split 3 0x632060525273 1 7 (-100851307866963) box27686_25_gram597 box27686_25_gram598
private theorem box27686_25_gram596_checked : box27686_25_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram592_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram596_run box27686_25_gram596_left_eq box27686_25_gram596_right_eq box27686_25_gram597_checked box27686_25_gram598_checked

def box27686_25_gram592 : Tree 12 := .split 1 0x75a1 3 7 (-9832174715745) box27686_25_gram593 box27686_25_gram596
private theorem box27686_25_gram592_checked : box27686_25_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram591_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram592_run box27686_25_gram592_left_eq box27686_25_gram592_right_eq box27686_25_gram593_checked box27686_25_gram596_checked

private def box27686_25_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram591_right.bind (run row27686Orientation.signs 10 0xa031a94063206052a341a273527375a1a471a371))).map Grid.toRows)
private def box27686_25_gram599_run0 : Option (Grid 12) := box27686_25_gram599_run0Rows.map Grid.ofRows
private theorem box27686_25_gram599_run0_eq : (box27686_25_gram591_right.bind (run row27686Orientation.signs 10 0xa031a94063206052a341a273527375a1a471a371)) = box27686_25_gram599_run0 := by decide +kernel

private theorem box27686_25_gram599_run : box27686_25_gram591_right.bind (run row27686Orientation.signs 10 0xa031a94063206052a341a273527375a1a471a371) = box27686_25_gram599_run0 :=
  box27686_25_gram599_run0_eq

private def box27686_25_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram599_run0 0 0 3 7 (-9832174715745) false).map Grid.toRows)
private def box27686_25_gram599_left : Option (Grid 12) := box27686_25_gram599_leftRows.map Grid.ofRows
private theorem box27686_25_gram599_left_eq : splitChild? row27686Orientation.signs box27686_25_gram599_run0 0 0 3 7 (-9832174715745) false = box27686_25_gram599_left := by decide +kernel

private def box27686_25_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram599_run0 0 0 3 7 (-9832174715745) true).map Grid.toRows)
private def box27686_25_gram599_right : Option (Grid 12) := box27686_25_gram599_rightRows.map Grid.ofRows
private theorem box27686_25_gram599_right_eq : splitChild? row27686Orientation.signs box27686_25_gram599_run0 0 0 3 7 (-9832174715745) true = box27686_25_gram599_right := by decide +kernel

private def box27686_25_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram599_left.bind (run row27686Orientation.signs 32 0x529692a3967352737692956263527632962192a032a0961096b861a598739573a273527391732173a6536352605250318621632132a0a940974061a5a67592a390a3a2738273527381732173a653635287a1a031403132a0a94087a3a2735273a073a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram600_run0 : Option (Grid 12) := box27686_25_gram600_run0Rows.map Grid.ofRows
private theorem box27686_25_gram600_run0_eq : (box27686_25_gram599_left.bind (run row27686Orientation.signs 32 0x529692a3967352737692956263527632962192a032a0961096b861a598739573a273527391732173a6536352605250318621632132a0a940974061a5a67592a390a3a2738273527381732173a653635287a1a031403132a0a94087a3a2735273a073a3715371437170313270)) = box27686_25_gram600_run0 := by decide +kernel

private def box27686_25_gram600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram600_run0.bind (run row27686Orientation.signs 22 0x529692a3967352737692956263527632962192a032a0961096b861a598739573a273527391732173a6536352))).map Grid.toRows)
private def box27686_25_gram600_run32 : Option (Grid 12) := box27686_25_gram600_run32Rows.map Grid.ofRows
private theorem box27686_25_gram600_run32_eq : (box27686_25_gram600_run0.bind (run row27686Orientation.signs 22 0x529692a3967352737692956263527632962192a032a0961096b861a598739573a273527391732173a6536352)) = box27686_25_gram600_run32 := by decide +kernel

private theorem box27686_25_gram600_run : box27686_25_gram599_left.bind (run row27686Orientation.signs 54 0x529692a3967352737692956263527632962192a032a0961096b861a598739573a273527391732173a6536352605250318621632132a0a940974061a5a67592a390a3a2738273527381732173a653635287a1a031403132a0a94087a3a2735273a073a3715371437170313270) = box27686_25_gram600_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x529692a3967352737692956263527632962192a032a0961096b861a598739573a273527391732173a6536352605250318621632132a0a940974061a5a67592a390a3a2738273527381732173a653635287a1a031403132a0a94087a3a2735273a073a3715371437170313270 box27686_25_gram600_run0_eq (box27686_25_gram600_run32_eq)

def box27686_25_gram600 : Tree 12 := .close 54 0x529692a3967352737692956263527632962192a032a0961096b861a598739573a273527391732173a6536352605250318621632132a0a940974061a5a67592a390a3a2738273527381732173a653635287a1a031403132a0a94087a3a2735273a073a3715371437170313270
private theorem box27686_25_gram600_checked : box27686_25_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram599_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram600_run (by decide +kernel)

private def box27686_25_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram599_right.bind (run row27686Orientation.signs 32 0x529692a39673a2737692956263527632967196b861a592a3527376926352a621862192a032a0a940974086b961a592a390a398739573a2738273527391738173217387a19671a62132a0a9409740914061a587a390a3a273917381732173a6537653635287a15371a051a341403132a0a9409740a67587a375a390a3a2735273a0735073637153714371703132a0))).map Grid.toRows)
private def box27686_25_gram601_run0 : Option (Grid 12) := box27686_25_gram601_run0Rows.map Grid.ofRows
private theorem box27686_25_gram601_run0_eq : (box27686_25_gram599_right.bind (run row27686Orientation.signs 32 0x529692a39673a2737692956263527632967196b861a592a3527376926352a621862192a032a0a940974086b961a592a390a398739573a2738273527391738173217387a19671a62132a0a9409740914061a587a390a3a273917381732173a6537653635287a15371a051a341403132a0a9409740a67587a375a390a3a2735273a0735073637153714371703132a0)) = box27686_25_gram601_run0 := by decide +kernel

private def box27686_25_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram601_run0.bind (run row27686Orientation.signs 32 0x529692a39673a2737692956263527632967196b861a592a3527376926352a621862192a032a0a940974086b961a592a390a398739573a2738273527391738173217387a19671a62132a0a9409740))).map Grid.toRows)
private def box27686_25_gram601_run32 : Option (Grid 12) := box27686_25_gram601_run32Rows.map Grid.ofRows
private theorem box27686_25_gram601_run32_eq : (box27686_25_gram601_run0.bind (run row27686Orientation.signs 32 0x529692a39673a2737692956263527632967196b861a592a3527376926352a621862192a032a0a940974086b961a592a390a398739573a2738273527391738173217387a19671a62132a0a9409740)) = box27686_25_gram601_run32 := by decide +kernel

private def box27686_25_gram601_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram601_run32.bind (run row27686Orientation.signs 7 0x529692a39673a273769295626352))).map Grid.toRows)
private def box27686_25_gram601_run64 : Option (Grid 12) := box27686_25_gram601_run64Rows.map Grid.ofRows
private theorem box27686_25_gram601_run64_eq : (box27686_25_gram601_run32.bind (run row27686Orientation.signs 7 0x529692a39673a273769295626352)) = box27686_25_gram601_run64 := by decide +kernel

private theorem box27686_25_gram601_run : box27686_25_gram599_right.bind (run row27686Orientation.signs 71 0x529692a39673a2737692956263527632967196b861a592a3527376926352a621862192a032a0a940974086b961a592a390a398739573a2738273527391738173217387a19671a62132a0a9409740914061a587a390a3a273917381732173a6537653635287a15371a051a341403132a0a9409740a67587a375a390a3a2735273a0735073637153714371703132a0) = box27686_25_gram601_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x529692a39673a2737692956263527632967196b861a592a3527376926352a621862192a032a0a940974086b961a592a390a398739573a2738273527391738173217387a19671a62132a0a9409740914061a587a390a3a273917381732173a6537653635287a15371a051a341403132a0a9409740a67587a375a390a3a2735273a0735073637153714371703132a0 box27686_25_gram601_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x529692a39673a2737692956263527632967196b861a592a3527376926352a621862192a032a0a940974086b961a592a390a398739573a2738273527391738173217387a19671a62132a0a9409740 box27686_25_gram601_run32_eq (box27686_25_gram601_run64_eq))

def box27686_25_gram601 : Tree 12 := .close 71 0x529692a39673a2737692956263527632967196b861a592a3527376926352a621862192a032a0a940974086b961a592a390a398739573a2738273527391738173217387a19671a62132a0a9409740914061a587a390a3a273917381732173a6537653635287a15371a051a341403132a0a9409740a67587a375a390a3a2735273a0735073637153714371703132a0
private theorem box27686_25_gram601_checked : box27686_25_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram599_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram601_run (by decide +kernel)

def box27686_25_gram599 : Tree 12 := .split 10 0xa031a94063206052a341a273527375a1a471a371 3 7 (-9832174715745) box27686_25_gram600 box27686_25_gram601
private theorem box27686_25_gram599_checked : box27686_25_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram591_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram599_run box27686_25_gram599_left_eq box27686_25_gram599_right_eq box27686_25_gram600_checked box27686_25_gram601_checked

def box27686_25_gram591 : Tree 12 := .split 18 0x9840849398a384719731503140313270a94084a787a3a0738073a471a371537143717031 1 10 (151801487603032) box27686_25_gram592 box27686_25_gram599
private theorem box27686_25_gram591_checked : box27686_25_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram581_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram591_run box27686_25_gram591_left_eq box27686_25_gram591_right_eq box27686_25_gram592_checked box27686_25_gram599_checked

def box27686_25_gram581 : Tree 12 := .split 1 0x87a3 1 7 (-106521794291262) box27686_25_gram582 box27686_25_gram591
theorem box27686_25_gram581_checked : box27686_25_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram569_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram581_run box27686_25_gram581_left_eq box27686_25_gram581_right_eq box27686_25_gram582_checked box27686_25_gram591_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
