module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2200_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471))).map Grid.toRows)
private def box27686_30_gram2201_run0 : Option (Grid 12) := box27686_30_gram2201_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2201_run0_eq : (box27686_30_gram2200_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471)) = box27686_30_gram2201_run0 := by decide +kernel

private theorem box27686_30_gram2201_run : box27686_30_gram2200_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471) = box27686_30_gram2201_run0 :=
  box27686_30_gram2201_run0_eq

private def box27686_30_gram2201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2201_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
private def box27686_30_gram2201_left : Option (Grid 12) := box27686_30_gram2201_leftRows.map Grid.ofRows
private theorem box27686_30_gram2201_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2201_run0 0 0 3 7 (33540154705774) false = box27686_30_gram2201_left := by decide +kernel

private def box27686_30_gram2201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2201_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
private def box27686_30_gram2201_right : Option (Grid 12) := box27686_30_gram2201_rightRows.map Grid.ofRows
private theorem box27686_30_gram2201_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2201_run0 0 0 3 7 (33540154705774) true = box27686_30_gram2201_right := by decide +kernel

private def box27686_30_gram2202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2201_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_30_gram2202_run0 : Option (Grid 12) := box27686_30_gram2202_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2202_run0_eq : (box27686_30_gram2201_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_30_gram2202_run0 := by decide +kernel

private theorem box27686_30_gram2202_run : box27686_30_gram2201_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_30_gram2202_run0 :=
  box27686_30_gram2202_run0_eq

private def box27686_30_gram2202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2202_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram2202_left : Option (Grid 12) := box27686_30_gram2202_leftRows.map Grid.ofRows
private theorem box27686_30_gram2202_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2202_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2202_left := by decide +kernel

private def box27686_30_gram2202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2202_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram2202_right : Option (Grid 12) := box27686_30_gram2202_rightRows.map Grid.ofRows
private theorem box27686_30_gram2202_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2202_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2202_right := by decide +kernel

private def box27686_30_gram2203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2202_left.bind (run row27686Orientation.signs 12 0x98a098408493a9838073a94084a787a3a073a341a471a051))).map Grid.toRows)
private def box27686_30_gram2203_run0 : Option (Grid 12) := box27686_30_gram2203_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2203_run0_eq : (box27686_30_gram2202_left.bind (run row27686Orientation.signs 12 0x98a098408493a9838073a94084a787a3a073a341a471a051)) = box27686_30_gram2203_run0 := by decide +kernel

private theorem box27686_30_gram2203_run : box27686_30_gram2202_left.bind (run row27686Orientation.signs 12 0x98a098408493a9838073a94084a787a3a073a341a471a051) = box27686_30_gram2203_run0 :=
  box27686_30_gram2203_run0_eq

private def box27686_30_gram2203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2203_run0 0 0 1 7 (-106544671236398) false).map Grid.toRows)
private def box27686_30_gram2203_left : Option (Grid 12) := box27686_30_gram2203_leftRows.map Grid.ofRows
private theorem box27686_30_gram2203_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2203_run0 0 0 1 7 (-106544671236398) false = box27686_30_gram2203_left := by decide +kernel

private def box27686_30_gram2203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2203_run0 0 0 1 7 (-106544671236398) true).map Grid.toRows)
private def box27686_30_gram2203_right : Option (Grid 12) := box27686_30_gram2203_rightRows.map Grid.ofRows
private theorem box27686_30_gram2203_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2203_run0 0 0 1 7 (-106544671236398) true = box27686_30_gram2203_right := by decide +kernel

private def box27686_30_gram2204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2203_left.bind (run row27686Orientation.signs 12 0xa91091a4a094a084917497a38493a983a4718471a3714371))).map Grid.toRows)
private def box27686_30_gram2204_run0 : Option (Grid 12) := box27686_30_gram2204_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2204_run0_eq : (box27686_30_gram2203_left.bind (run row27686Orientation.signs 12 0xa91091a4a094a084917497a38493a983a4718471a3714371)) = box27686_30_gram2204_run0 := by decide +kernel

private theorem box27686_30_gram2204_run : box27686_30_gram2203_left.bind (run row27686Orientation.signs 12 0xa91091a4a094a084917497a38493a983a4718471a3714371) = box27686_30_gram2204_run0 :=
  box27686_30_gram2204_run0_eq

def box27686_30_gram2204 : Tree 12 := .close 12 0xa91091a4a094a084917497a38493a983a4718471a3714371
private theorem box27686_30_gram2204_checked : box27686_30_gram2204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2203_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2204_run (by decide +kernel)

private def box27686_30_gram2205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2203_right.bind (run row27686Orientation.signs 10 0xa09490a3a9839873a34140319740a47143717031))).map Grid.toRows)
private def box27686_30_gram2205_run0 : Option (Grid 12) := box27686_30_gram2205_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2205_run0_eq : (box27686_30_gram2203_right.bind (run row27686Orientation.signs 10 0xa09490a3a9839873a34140319740a47143717031)) = box27686_30_gram2205_run0 := by decide +kernel

private theorem box27686_30_gram2205_run : box27686_30_gram2203_right.bind (run row27686Orientation.signs 10 0xa09490a3a9839873a34140319740a47143717031) = box27686_30_gram2205_run0 :=
  box27686_30_gram2205_run0_eq

def box27686_30_gram2205 : Tree 12 := .close 10 0xa09490a3a9839873a34140319740a47143717031
private theorem box27686_30_gram2205_checked : box27686_30_gram2205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2203_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2205_run (by decide +kernel)

def box27686_30_gram2203 : Tree 12 := .split 12 0x98a098408493a9838073a94084a787a3a073a341a471a051 1 7 (-106544671236398) box27686_30_gram2204 box27686_30_gram2205
private theorem box27686_30_gram2203_checked : box27686_30_gram2203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2202_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2203_run box27686_30_gram2203_left_eq box27686_30_gram2203_right_eq box27686_30_gram2204_checked box27686_30_gram2205_checked

private def box27686_30_gram2206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2202_right.bind (run row27686Orientation.signs 8 0x98a387a3a341a940a073a471a051a341))).map Grid.toRows)
private def box27686_30_gram2206_run0 : Option (Grid 12) := box27686_30_gram2206_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2206_run0_eq : (box27686_30_gram2202_right.bind (run row27686Orientation.signs 8 0x98a387a3a341a940a073a471a051a341)) = box27686_30_gram2206_run0 := by decide +kernel

private theorem box27686_30_gram2206_run : box27686_30_gram2202_right.bind (run row27686Orientation.signs 8 0x98a387a3a341a940a073a471a051a341) = box27686_30_gram2206_run0 :=
  box27686_30_gram2206_run0_eq

private def box27686_30_gram2206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2206_run0 0 0 1 7 (-106544671236398) false).map Grid.toRows)
private def box27686_30_gram2206_left : Option (Grid 12) := box27686_30_gram2206_leftRows.map Grid.ofRows
private theorem box27686_30_gram2206_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2206_run0 0 0 1 7 (-106544671236398) false = box27686_30_gram2206_left := by decide +kernel

private def box27686_30_gram2206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2206_run0 0 0 1 7 (-106544671236398) true).map Grid.toRows)
private def box27686_30_gram2206_right : Option (Grid 12) := box27686_30_gram2206_rightRows.map Grid.ofRows
private theorem box27686_30_gram2206_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2206_run0 0 0 1 7 (-106544671236398) true = box27686_30_gram2206_right := by decide +kernel

private def box27686_30_gram2207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2206_left.bind (run row27686Orientation.signs 21 0x10a991a490a4a094917497a390a3a983a34198a0a940984084a78493a983a0738073a471a37143717031))).map Grid.toRows)
private def box27686_30_gram2207_run0 : Option (Grid 12) := box27686_30_gram2207_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2207_run0_eq : (box27686_30_gram2206_left.bind (run row27686Orientation.signs 21 0x10a991a490a4a094917497a390a3a983a34198a0a940984084a78493a983a0738073a471a37143717031)) = box27686_30_gram2207_run0 := by decide +kernel

private theorem box27686_30_gram2207_run : box27686_30_gram2206_left.bind (run row27686Orientation.signs 21 0x10a991a490a4a094917497a390a3a983a34198a0a940984084a78493a983a0738073a471a37143717031) = box27686_30_gram2207_run0 :=
  box27686_30_gram2207_run0_eq

def box27686_30_gram2207 : Tree 12 := .close 21 0x10a991a490a4a094917497a390a3a983a34198a0a940984084a78493a983a0738073a471a37143717031
private theorem box27686_30_gram2207_checked : box27686_30_gram2207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2206_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2207_run (by decide +kernel)

private def box27686_30_gram2208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2206_right.bind (run row27686Orientation.signs 32 0xb7a8b375b175b265ba73b573b732b265b573b792b7a8b265b5738273b792ba818741b398b198b1a5b26598a38193b573b792a9409740b26590a3b573b792b398b26598a3b573b79292a0a940b26590a3b573b7929740b7a8b398b26598a3b573ba81b781874192a0a940b7a8b398b19898a390a38793b1938193ba8391738471a940b398917498a397a392a390a38493a9839873a9409840974084a787a390a3a983a273927352732173a0735371a34140313270a940a073807375a1a47143717031))).map Grid.toRows)
private def box27686_30_gram2208_run0 : Option (Grid 12) := box27686_30_gram2208_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2208_run0_eq : (box27686_30_gram2206_right.bind (run row27686Orientation.signs 32 0xb7a8b375b175b265ba73b573b732b265b573b792b7a8b265b5738273b792ba818741b398b198b1a5b26598a38193b573b792a9409740b26590a3b573b792b398b26598a3b573b79292a0a940b26590a3b573b7929740b7a8b398b26598a3b573ba81b781874192a0a940b7a8b398b19898a390a38793b1938193ba8391738471a940b398917498a397a392a390a38493a9839873a9409840974084a787a390a3a983a273927352732173a0735371a34140313270a940a073807375a1a47143717031)) = box27686_30_gram2208_run0 := by decide +kernel

private def box27686_30_gram2208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2208_run0.bind (run row27686Orientation.signs 32 0xb7a8b375b175b265ba73b573b732b265b573b792b7a8b265b5738273b792ba818741b398b198b1a5b26598a38193b573b792a9409740b26590a3b573b792b398b26598a3b573b79292a0a940b26590a3b573b7929740b7a8b398b26598a3b573ba81b781874192a0a940b7a8b398b19898a390a38793b1938193ba8391738471a940))).map Grid.toRows)
private def box27686_30_gram2208_run32 : Option (Grid 12) := box27686_30_gram2208_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2208_run32_eq : (box27686_30_gram2208_run0.bind (run row27686Orientation.signs 32 0xb7a8b375b175b265ba73b573b732b265b573b792b7a8b265b5738273b792ba818741b398b198b1a5b26598a38193b573b792a9409740b26590a3b573b792b398b26598a3b573b79292a0a940b26590a3b573b7929740b7a8b398b26598a3b573ba81b781874192a0a940b7a8b398b19898a390a38793b1938193ba8391738471a940)) = box27686_30_gram2208_run32 := by decide +kernel

private def box27686_30_gram2208_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2208_run32.bind (run row27686Orientation.signs 32 0xb7a8b375b175b265ba73b573b732b265b573b792b7a8b265b5738273b792ba818741b398b198b1a5b26598a38193b573b792a9409740b26590a3b573b792b398b265))).map Grid.toRows)
private def box27686_30_gram2208_run64 : Option (Grid 12) := box27686_30_gram2208_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2208_run64_eq : (box27686_30_gram2208_run32.bind (run row27686Orientation.signs 32 0xb7a8b375b175b265ba73b573b732b265b573b792b7a8b265b5738273b792ba818741b398b198b1a5b26598a38193b573b792a9409740b26590a3b573b792b398b265)) = box27686_30_gram2208_run64 := by decide +kernel

private def box27686_30_gram2208_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2208_run64.bind (run row27686Orientation.signs 1 0xb7a8))).map Grid.toRows)
private def box27686_30_gram2208_run96 : Option (Grid 12) := box27686_30_gram2208_run96Rows.map Grid.ofRows
private theorem box27686_30_gram2208_run96_eq : (box27686_30_gram2208_run64.bind (run row27686Orientation.signs 1 0xb7a8)) = box27686_30_gram2208_run96 := by decide +kernel

private theorem box27686_30_gram2208_run : box27686_30_gram2206_right.bind (run row27686Orientation.signs 97 0xb7a8b375b175b265ba73b573b732b265b573b792b7a8b265b5738273b792ba818741b398b198b1a5b26598a38193b573b792a9409740b26590a3b573b792b398b26598a3b573b79292a0a940b26590a3b573b7929740b7a8b398b26598a3b573ba81b781874192a0a940b7a8b398b19898a390a38793b1938193ba8391738471a940b398917498a397a392a390a38493a9839873a9409840974084a787a390a3a983a273927352732173a0735371a34140313270a940a073807375a1a47143717031) = box27686_30_gram2208_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0xb7a8b375b175b265ba73b573b732b265b573b792b7a8b265b5738273b792ba818741b398b198b1a5b26598a38193b573b792a9409740b26590a3b573b792b398b26598a3b573b79292a0a940b26590a3b573b7929740b7a8b398b26598a3b573ba81b781874192a0a940b7a8b398b19898a390a38793b1938193ba8391738471a940b398917498a397a392a390a38493a9839873a9409840974084a787a390a3a983a273927352732173a0735371a34140313270a940a073807375a1a47143717031 box27686_30_gram2208_run0_eq (run_from_eq row27686Orientation.signs 32 33 0xb7a8b375b175b265ba73b573b732b265b573b792b7a8b265b5738273b792ba818741b398b198b1a5b26598a38193b573b792a9409740b26590a3b573b792b398b26598a3b573b79292a0a940b26590a3b573b7929740b7a8b398b26598a3b573ba81b781874192a0a940b7a8b398b19898a390a38793b1938193ba8391738471a940 box27686_30_gram2208_run32_eq (run_from_eq row27686Orientation.signs 32 1 0xb7a8b375b175b265ba73b573b732b265b573b792b7a8b265b5738273b792ba818741b398b198b1a5b26598a38193b573b792a9409740b26590a3b573b792b398b265 box27686_30_gram2208_run64_eq (box27686_30_gram2208_run96_eq)))

private def box27686_30_gram2208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2208_run96 0 0 3 7 (27674355206101) false).map Grid.toRows)
private def box27686_30_gram2208_left : Option (Grid 12) := box27686_30_gram2208_leftRows.map Grid.ofRows
private theorem box27686_30_gram2208_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2208_run96 0 0 3 7 (27674355206101) false = box27686_30_gram2208_left := by decide +kernel

private def box27686_30_gram2208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2208_run96 0 0 3 7 (27674355206101) true).map Grid.toRows)
private def box27686_30_gram2208_right : Option (Grid 12) := box27686_30_gram2208_rightRows.map Grid.ofRows
private theorem box27686_30_gram2208_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2208_run96 0 0 3 7 (27674355206101) true = box27686_30_gram2208_right := by decide +kernel

private def box27686_30_gram2209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2208_left.bind (run row27686Orientation.signs 10 0xa152a25152b6b573a27352732173b732b2813270))).map Grid.toRows)
private def box27686_30_gram2209_run0 : Option (Grid 12) := box27686_30_gram2209_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2209_run0_eq : (box27686_30_gram2208_left.bind (run row27686Orientation.signs 10 0xa152a25152b6b573a27352732173b732b2813270)) = box27686_30_gram2209_run0 := by decide +kernel

private theorem box27686_30_gram2209_run : box27686_30_gram2208_left.bind (run row27686Orientation.signs 10 0xa152a25152b6b573a27352732173b732b2813270) = box27686_30_gram2209_run0 :=
  box27686_30_gram2209_run0_eq

def box27686_30_gram2209 : Tree 12 := .close 10 0xa152a25152b6b573a27352732173b732b2813270
private theorem box27686_30_gram2209_checked : box27686_30_gram2209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2208_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2209_run (by decide +kernel)

private def box27686_30_gram2210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2208_right.bind (run row27686Orientation.signs 5 0x735252b6b573b732b281))).map Grid.toRows)
private def box27686_30_gram2210_run0 : Option (Grid 12) := box27686_30_gram2210_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2210_run0_eq : (box27686_30_gram2208_right.bind (run row27686Orientation.signs 5 0x735252b6b573b732b281)) = box27686_30_gram2210_run0 := by decide +kernel

private theorem box27686_30_gram2210_run : box27686_30_gram2208_right.bind (run row27686Orientation.signs 5 0x735252b6b573b732b281) = box27686_30_gram2210_run0 :=
  box27686_30_gram2210_run0_eq

def box27686_30_gram2210 : Tree 12 := .close 5 0x735252b6b573b732b281
private theorem box27686_30_gram2210_checked : box27686_30_gram2210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2208_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2210_run (by decide +kernel)

def box27686_30_gram2208 : Tree 12 := .split 97 0xb7a8b375b175b265ba73b573b732b265b573b792b7a8b265b5738273b792ba818741b398b198b1a5b26598a38193b573b792a9409740b26590a3b573b792b398b26598a3b573b79292a0a940b26590a3b573b7929740b7a8b398b26598a3b573ba81b781874192a0a940b7a8b398b19898a390a38793b1938193ba8391738471a940b398917498a397a392a390a38493a9839873a9409840974084a787a390a3a983a273927352732173a0735371a34140313270a940a073807375a1a47143717031 3 7 (27674355206101) box27686_30_gram2209 box27686_30_gram2210
private theorem box27686_30_gram2208_checked : box27686_30_gram2208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2206_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2208_run box27686_30_gram2208_left_eq box27686_30_gram2208_right_eq box27686_30_gram2209_checked box27686_30_gram2210_checked

def box27686_30_gram2206 : Tree 12 := .split 8 0x98a387a3a341a940a073a471a051a341 1 7 (-106544671236398) box27686_30_gram2207 box27686_30_gram2208
private theorem box27686_30_gram2206_checked : box27686_30_gram2206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2202_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2206_run box27686_30_gram2206_left_eq box27686_30_gram2206_right_eq box27686_30_gram2207_checked box27686_30_gram2208_checked

def box27686_30_gram2202 : Tree 12 := .split 4 0x4031507343717031 1 10 (130922616308685) box27686_30_gram2203 box27686_30_gram2206
private theorem box27686_30_gram2202_checked : box27686_30_gram2202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2201_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2202_run box27686_30_gram2202_left_eq box27686_30_gram2202_right_eq box27686_30_gram2203_checked box27686_30_gram2206_checked

private def box27686_30_gram2211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2201_right.bind (run row27686Orientation.signs 5 0x97404031507343717031))).map Grid.toRows)
private def box27686_30_gram2211_run0 : Option (Grid 12) := box27686_30_gram2211_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2211_run0_eq : (box27686_30_gram2201_right.bind (run row27686Orientation.signs 5 0x97404031507343717031)) = box27686_30_gram2211_run0 := by decide +kernel

private theorem box27686_30_gram2211_run : box27686_30_gram2201_right.bind (run row27686Orientation.signs 5 0x97404031507343717031) = box27686_30_gram2211_run0 :=
  box27686_30_gram2211_run0_eq

private def box27686_30_gram2211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2211_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram2211_left : Option (Grid 12) := box27686_30_gram2211_leftRows.map Grid.ofRows
private theorem box27686_30_gram2211_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2211_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2211_left := by decide +kernel

private def box27686_30_gram2211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2211_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram2211_right : Option (Grid 12) := box27686_30_gram2211_rightRows.map Grid.ofRows
private theorem box27686_30_gram2211_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2211_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2211_right := by decide +kernel

private def box27686_30_gram2212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2211_left.bind (run row27686Orientation.signs 28 0x71a8879381939873917397319174978387a18193917391749783987398a0a940984084a787a38493a983a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_30_gram2212_run0 : Option (Grid 12) := box27686_30_gram2212_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2212_run0_eq : (box27686_30_gram2211_left.bind (run row27686Orientation.signs 28 0x71a8879381939873917397319174978387a18193917391749783987398a0a940984084a787a38493a983a0738073a34187a3a471a051a341)) = box27686_30_gram2212_run0 := by decide +kernel

private theorem box27686_30_gram2212_run : box27686_30_gram2211_left.bind (run row27686Orientation.signs 28 0x71a8879381939873917397319174978387a18193917391749783987398a0a940984084a787a38493a983a0738073a34187a3a471a051a341) = box27686_30_gram2212_run0 :=
  box27686_30_gram2212_run0_eq

def box27686_30_gram2212 : Tree 12 := .close 28 0x71a8879381939873917397319174978387a18193917391749783987398a0a940984084a787a38493a983a0738073a34187a3a471a051a341
private theorem box27686_30_gram2212_checked : box27686_30_gram2212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2211_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2212_run (by decide +kernel)

private def box27686_30_gram2213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2211_right.bind (run row27686Orientation.signs 6 0x98a387a3a341a940a471a051))).map Grid.toRows)
private def box27686_30_gram2213_run0 : Option (Grid 12) := box27686_30_gram2213_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2213_run0_eq : (box27686_30_gram2211_right.bind (run row27686Orientation.signs 6 0x98a387a3a341a940a471a051)) = box27686_30_gram2213_run0 := by decide +kernel

private theorem box27686_30_gram2213_run : box27686_30_gram2211_right.bind (run row27686Orientation.signs 6 0x98a387a3a341a940a471a051) = box27686_30_gram2213_run0 :=
  box27686_30_gram2213_run0_eq

private def box27686_30_gram2213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2213_run0 0 0 1 7 (-106544671236398) false).map Grid.toRows)
private def box27686_30_gram2213_left : Option (Grid 12) := box27686_30_gram2213_leftRows.map Grid.ofRows
private theorem box27686_30_gram2213_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2213_run0 0 0 1 7 (-106544671236398) false = box27686_30_gram2213_left := by decide +kernel

private def box27686_30_gram2213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2213_run0 0 0 1 7 (-106544671236398) true).map Grid.toRows)
private def box27686_30_gram2213_right : Option (Grid 12) := box27686_30_gram2213_rightRows.map Grid.ofRows
private theorem box27686_30_gram2213_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2213_run0 0 0 1 7 (-106544671236398) true = box27686_30_gram2213_right := by decide +kernel

private def box27686_30_gram2214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2213_left.bind (run row27686Orientation.signs 15 0xa09490a3a493a983a34198a0a940984084a78493a0738073a47143717031))).map Grid.toRows)
private def box27686_30_gram2214_run0 : Option (Grid 12) := box27686_30_gram2214_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2214_run0_eq : (box27686_30_gram2213_left.bind (run row27686Orientation.signs 15 0xa09490a3a493a983a34198a0a940984084a78493a0738073a47143717031)) = box27686_30_gram2214_run0 := by decide +kernel

private theorem box27686_30_gram2214_run : box27686_30_gram2213_left.bind (run row27686Orientation.signs 15 0xa09490a3a493a983a34198a0a940984084a78493a0738073a47143717031) = box27686_30_gram2214_run0 :=
  box27686_30_gram2214_run0_eq

def box27686_30_gram2214 : Tree 12 := .close 15 0xa09490a3a493a983a34198a0a940984084a78493a0738073a47143717031
private theorem box27686_30_gram2214_checked : box27686_30_gram2214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2213_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2214_run (by decide +kernel)

private def box27686_30_gram2215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2213_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a8ba9852b6b26598a3b7a3b2a3b573ba81b7818741a940b398b198b18498a390a3b793b193819391738471a940b398917498a390a38493a98397839873a273527332a0a940984084a787a3a0735371a34140313270807375a1a47143717031))).map Grid.toRows)
private def box27686_30_gram2215_run0 : Option (Grid 12) := box27686_30_gram2215_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2215_run0_eq : (box27686_30_gram2213_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a8ba9852b6b26598a3b7a3b2a3b573ba81b7818741a940b398b198b18498a390a3b793b193819391738471a940b398917498a390a38493a98397839873a273527332a0a940984084a787a3a0735371a34140313270807375a1a47143717031)) = box27686_30_gram2215_run0 := by decide +kernel

private def box27686_30_gram2215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2215_run0.bind (run row27686Orientation.signs 21 0xb265b573b273b753b732b3a8ba9852b6b26598a3b7a3b2a3b573ba81b7818741a940b398b198b18498a3))).map Grid.toRows)
private def box27686_30_gram2215_run32 : Option (Grid 12) := box27686_30_gram2215_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2215_run32_eq : (box27686_30_gram2215_run0.bind (run row27686Orientation.signs 21 0xb265b573b273b753b732b3a8ba9852b6b26598a3b7a3b2a3b573ba81b7818741a940b398b198b18498a3)) = box27686_30_gram2215_run32 := by decide +kernel

private theorem box27686_30_gram2215_run : box27686_30_gram2213_right.bind (run row27686Orientation.signs 53 0xb265b573b273b753b732b3a8ba9852b6b26598a3b7a3b2a3b573ba81b7818741a940b398b198b18498a390a3b793b193819391738471a940b398917498a390a38493a98397839873a273527332a0a940984084a787a3a0735371a34140313270807375a1a47143717031) = box27686_30_gram2215_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb265b573b273b753b732b3a8ba9852b6b26598a3b7a3b2a3b573ba81b7818741a940b398b198b18498a390a3b793b193819391738471a940b398917498a390a38493a98397839873a273527332a0a940984084a787a3a0735371a34140313270807375a1a47143717031 box27686_30_gram2215_run0_eq (box27686_30_gram2215_run32_eq)

def box27686_30_gram2215 : Tree 12 := .close 53 0xb265b573b273b753b732b3a8ba9852b6b26598a3b7a3b2a3b573ba81b7818741a940b398b198b18498a390a3b793b193819391738471a940b398917498a390a38493a98397839873a273527332a0a940984084a787a3a0735371a34140313270807375a1a47143717031
private theorem box27686_30_gram2215_checked : box27686_30_gram2215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2213_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2215_run (by decide +kernel)

def box27686_30_gram2213 : Tree 12 := .split 6 0x98a387a3a341a940a471a051 1 7 (-106544671236398) box27686_30_gram2214 box27686_30_gram2215
private theorem box27686_30_gram2213_checked : box27686_30_gram2213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2211_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2213_run box27686_30_gram2213_left_eq box27686_30_gram2213_right_eq box27686_30_gram2214_checked box27686_30_gram2215_checked

def box27686_30_gram2211 : Tree 12 := .split 5 0x97404031507343717031 1 10 (130922616308685) box27686_30_gram2212 box27686_30_gram2213
private theorem box27686_30_gram2211_checked : box27686_30_gram2211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2201_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2211_run box27686_30_gram2211_left_eq box27686_30_gram2211_right_eq box27686_30_gram2212_checked box27686_30_gram2213_checked

def box27686_30_gram2201 : Tree 12 := .split 4 0x9741917375a1a471 3 7 (33540154705774) box27686_30_gram2202 box27686_30_gram2211
theorem box27686_30_gram2201_checked : box27686_30_gram2201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2200_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2201_run box27686_30_gram2201_left_eq box27686_30_gram2201_right_eq box27686_30_gram2202_checked box27686_30_gram2211_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
