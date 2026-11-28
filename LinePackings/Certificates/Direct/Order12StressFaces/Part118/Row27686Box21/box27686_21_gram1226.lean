module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1225_left.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_21_gram1226_run0 : Option (Grid 12) := box27686_21_gram1226_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1226_run0_eq : (box27686_21_gram1225_left.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_21_gram1226_run0 := by decide +kernel

private theorem box27686_21_gram1226_run : box27686_21_gram1225_left.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_21_gram1226_run0 :=
  box27686_21_gram1226_run0_eq

private def box27686_21_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1226_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram1226_left : Option (Grid 12) := box27686_21_gram1226_leftRows.map Grid.ofRows
private theorem box27686_21_gram1226_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1226_run0 0 0 3 7 (29869923550216) false = box27686_21_gram1226_left := by decide +kernel

private def box27686_21_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1226_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram1226_right : Option (Grid 12) := box27686_21_gram1226_rightRows.map Grid.ofRows
private theorem box27686_21_gram1226_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1226_run0 0 0 3 7 (29869923550216) true = box27686_21_gram1226_right := by decide +kernel

private theorem box27686_21_gram1227_run : box27686_21_gram1226_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1226_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1226_left

private def box27686_21_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1226_left 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1227_left : Option (Grid 12) := box27686_21_gram1227_leftRows.map Grid.ofRows
private theorem box27686_21_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1226_left 0 0 1 7 (-82107188418115) false = box27686_21_gram1227_left := by decide +kernel

private def box27686_21_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1226_left 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1227_right : Option (Grid 12) := box27686_21_gram1227_rightRows.map Grid.ofRows
private theorem box27686_21_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1226_left 0 0 1 7 (-82107188418115) true = box27686_21_gram1227_right := by decide +kernel

private def box27686_21_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1227_left.bind (run row27686Orientation.signs 21 0x8493984084a78793849380739871a940974087a32173a073a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram1228_run0 : Option (Grid 12) := box27686_21_gram1228_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1228_run0_eq : (box27686_21_gram1227_left.bind (run row27686Orientation.signs 21 0x8493984084a78793849380739871a940974087a32173a073a3419731403132709143a471a37143717031)) = box27686_21_gram1228_run0 := by decide +kernel

private theorem box27686_21_gram1228_run : box27686_21_gram1227_left.bind (run row27686Orientation.signs 21 0x8493984084a78793849380739871a940974087a32173a073a3419731403132709143a471a37143717031) = box27686_21_gram1228_run0 :=
  box27686_21_gram1228_run0_eq

private def box27686_21_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1228_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1228_left : Option (Grid 12) := box27686_21_gram1228_leftRows.map Grid.ofRows
private theorem box27686_21_gram1228_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1228_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1228_left := by decide +kernel

private def box27686_21_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1228_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1228_right : Option (Grid 12) := box27686_21_gram1228_rightRows.map Grid.ofRows
private theorem box27686_21_gram1228_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1228_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1228_right := by decide +kernel

private def box27686_21_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1228_left.bind (run row27686Orientation.signs 11 0x93a898a39873a940a09490a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_21_gram1229_run0 : Option (Grid 12) := box27686_21_gram1229_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1229_run0_eq : (box27686_21_gram1228_left.bind (run row27686Orientation.signs 11 0x93a898a39873a940a09490a3a983a073a471a371a341)) = box27686_21_gram1229_run0 := by decide +kernel

private theorem box27686_21_gram1229_run : box27686_21_gram1228_left.bind (run row27686Orientation.signs 11 0x93a898a39873a940a09490a3a983a073a471a371a341) = box27686_21_gram1229_run0 :=
  box27686_21_gram1229_run0_eq

def box27686_21_gram1229 : Tree 12 := .close 11 0x93a898a39873a940a09490a3a983a073a471a371a341
private theorem box27686_21_gram1229_checked : box27686_21_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1228_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1229_run (by decide +kernel)

private def box27686_21_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1228_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b375b265b5738273b792ba328741b7a8b375b265b5738173b792ba328741b265b5738173b7928741b265b573b792b398b2659873b5738173b7929740b26590a3b573a940b39890a3b7839873874192a0a9409740b398b79490a3978398738173a05187415031a940974087a392a390a3a983a27352738173a0735073847153718741a341a94084a787a3a07375a1a471a341))).map Grid.toRows)
private def box27686_21_gram1230_run0 : Option (Grid 12) := box27686_21_gram1230_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1230_run0_eq : (box27686_21_gram1228_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b375b265b5738273b792ba328741b7a8b375b265b5738173b792ba328741b265b5738173b7928741b265b573b792b398b2659873b5738173b7929740b26590a3b573a940b39890a3b7839873874192a0a9409740b398b79490a3978398738173a05187415031a940974087a392a390a3a983a27352738173a0735073847153718741a341a94084a787a3a07375a1a471a341)) = box27686_21_gram1230_run0 := by decide +kernel

private def box27686_21_gram1230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1230_run0.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b375b265b5738273b792ba328741b7a8b375b265b5738173b792ba328741b265b5738173b7928741b265b573b792b398b2659873b5738173b7929740b26590a3b573a940b39890a3b7839873874192a0a940))).map Grid.toRows)
private def box27686_21_gram1230_run32 : Option (Grid 12) := box27686_21_gram1230_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1230_run32_eq : (box27686_21_gram1230_run0.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b375b265b5738273b792ba328741b7a8b375b265b5738173b792ba328741b265b5738173b7928741b265b573b792b398b2659873b5738173b7929740b26590a3b573a940b39890a3b7839873874192a0a940)) = box27686_21_gram1230_run32 := by decide +kernel

private def box27686_21_gram1230_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1230_run32.bind (run row27686Orientation.signs 15 0xa15252b6b573b732b7a8b2a8b375b265b5738273b792ba328741b7a8b375))).map Grid.toRows)
private def box27686_21_gram1230_run64 : Option (Grid 12) := box27686_21_gram1230_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1230_run64_eq : (box27686_21_gram1230_run32.bind (run row27686Orientation.signs 15 0xa15252b6b573b732b7a8b2a8b375b265b5738273b792ba328741b7a8b375)) = box27686_21_gram1230_run64 := by decide +kernel

private theorem box27686_21_gram1230_run : box27686_21_gram1228_right.bind (run row27686Orientation.signs 79 0xa15252b6b573b732b7a8b2a8b375b265b5738273b792ba328741b7a8b375b265b5738173b792ba328741b265b5738173b7928741b265b573b792b398b2659873b5738173b7929740b26590a3b573a940b39890a3b7839873874192a0a9409740b398b79490a3978398738173a05187415031a940974087a392a390a3a983a27352738173a0735073847153718741a341a94084a787a3a07375a1a471a341) = box27686_21_gram1230_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xa15252b6b573b732b7a8b2a8b375b265b5738273b792ba328741b7a8b375b265b5738173b792ba328741b265b5738173b7928741b265b573b792b398b2659873b5738173b7929740b26590a3b573a940b39890a3b7839873874192a0a9409740b398b79490a3978398738173a05187415031a940974087a392a390a3a983a27352738173a0735073847153718741a341a94084a787a3a07375a1a471a341 box27686_21_gram1230_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xa15252b6b573b732b7a8b2a8b375b265b5738273b792ba328741b7a8b375b265b5738173b792ba328741b265b5738173b7928741b265b573b792b398b2659873b5738173b7929740b26590a3b573a940b39890a3b7839873874192a0a940 box27686_21_gram1230_run32_eq (box27686_21_gram1230_run64_eq))

def box27686_21_gram1230 : Tree 12 := .close 79 0xa15252b6b573b732b7a8b2a8b375b265b5738273b792ba328741b7a8b375b265b5738173b792ba328741b265b5738173b7928741b265b573b792b398b2659873b5738173b7929740b26590a3b573a940b39890a3b7839873874192a0a9409740b398b79490a3978398738173a05187415031a940974087a392a390a3a983a27352738173a0735073847153718741a341a94084a787a3a07375a1a471a341
private theorem box27686_21_gram1230_checked : box27686_21_gram1230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1228_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1230_run (by decide +kernel)

def box27686_21_gram1228 : Tree 12 := .split 21 0x8493984084a78793849380739871a940974087a32173a073a3419731403132709143a471a37143717031 1 10 (127832457398717) box27686_21_gram1229 box27686_21_gram1230
private theorem box27686_21_gram1228_checked : box27686_21_gram1228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1227_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1228_run box27686_21_gram1228_left_eq box27686_21_gram1228_right_eq box27686_21_gram1229_checked box27686_21_gram1230_checked

private def box27686_21_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1227_right.bind (run row27686Orientation.signs 13 0x84932173637298315031403132709143a471a371537143717031))).map Grid.toRows)
private def box27686_21_gram1231_run0 : Option (Grid 12) := box27686_21_gram1231_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1231_run0_eq : (box27686_21_gram1227_right.bind (run row27686Orientation.signs 13 0x84932173637298315031403132709143a471a371537143717031)) = box27686_21_gram1231_run0 := by decide +kernel

private theorem box27686_21_gram1231_run : box27686_21_gram1227_right.bind (run row27686Orientation.signs 13 0x84932173637298315031403132709143a471a371537143717031) = box27686_21_gram1231_run0 :=
  box27686_21_gram1231_run0_eq

private def box27686_21_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1231_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1231_left : Option (Grid 12) := box27686_21_gram1231_leftRows.map Grid.ofRows
private theorem box27686_21_gram1231_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1231_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1231_left := by decide +kernel

private def box27686_21_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1231_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1231_right : Option (Grid 12) := box27686_21_gram1231_rightRows.map Grid.ofRows
private theorem box27686_21_gram1231_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1231_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1231_right := by decide +kernel

private def box27686_21_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1231_left.bind (run row27686Orientation.signs 32 0xa654a693649354939683a6536492a38295626352648142818471826186b963b996b8b39861a598a396a392a3a2735273817396718741a621862192a03270a94063b996b8b39864a561a5917498a390a39783a273827381732173a073a65376536352a051705187415041503186213270a9409840974090a38493a983827352738173a073615284715471537170519741a341a9409840914084a7a67587a380a35273a0738073507387a175a1a471a371a341))).map Grid.toRows)
private def box27686_21_gram1232_run0 : Option (Grid 12) := box27686_21_gram1232_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1232_run0_eq : (box27686_21_gram1231_left.bind (run row27686Orientation.signs 32 0xa654a693649354939683a6536492a38295626352648142818471826186b963b996b8b39861a598a396a392a3a2735273817396718741a621862192a03270a94063b996b8b39864a561a5917498a390a39783a273827381732173a073a65376536352a051705187415041503186213270a9409840974090a38493a983827352738173a073615284715471537170519741a341a9409840914084a7a67587a380a35273a0738073507387a175a1a471a371a341)) = box27686_21_gram1232_run0 := by decide +kernel

private def box27686_21_gram1232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1232_run0.bind (run row27686Orientation.signs 32 0xa654a693649354939683a6536492a38295626352648142818471826186b963b996b8b39861a598a396a392a3a2735273817396718741a621862192a03270a94063b996b8b39864a561a5917498a390a39783a273827381732173a073a65376536352a051705187415041503186213270a940))).map Grid.toRows)
private def box27686_21_gram1232_run32 : Option (Grid 12) := box27686_21_gram1232_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1232_run32_eq : (box27686_21_gram1232_run0.bind (run row27686Orientation.signs 32 0xa654a693649354939683a6536492a38295626352648142818471826186b963b996b8b39861a598a396a392a3a2735273817396718741a621862192a03270a94063b996b8b39864a561a5917498a390a39783a273827381732173a073a65376536352a051705187415041503186213270a940)) = box27686_21_gram1232_run32 := by decide +kernel

private def box27686_21_gram1232_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1232_run32.bind (run row27686Orientation.signs 25 0xa654a693649354939683a6536492a38295626352648142818471826186b963b996b8b39861a598a396a392a3a27352738173))).map Grid.toRows)
private def box27686_21_gram1232_run64 : Option (Grid 12) := box27686_21_gram1232_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1232_run64_eq : (box27686_21_gram1232_run32.bind (run row27686Orientation.signs 25 0xa654a693649354939683a6536492a38295626352648142818471826186b963b996b8b39861a598a396a392a3a27352738173)) = box27686_21_gram1232_run64 := by decide +kernel

private theorem box27686_21_gram1232_run : box27686_21_gram1231_left.bind (run row27686Orientation.signs 89 0xa654a693649354939683a6536492a38295626352648142818471826186b963b996b8b39861a598a396a392a3a2735273817396718741a621862192a03270a94063b996b8b39864a561a5917498a390a39783a273827381732173a073a65376536352a051705187415041503186213270a9409840974090a38493a983827352738173a073615284715471537170519741a341a9409840914084a7a67587a380a35273a0738073507387a175a1a471a371a341) = box27686_21_gram1232_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0xa654a693649354939683a6536492a38295626352648142818471826186b963b996b8b39861a598a396a392a3a2735273817396718741a621862192a03270a94063b996b8b39864a561a5917498a390a39783a273827381732173a073a65376536352a051705187415041503186213270a9409840974090a38493a983827352738173a073615284715471537170519741a341a9409840914084a7a67587a380a35273a0738073507387a175a1a471a371a341 box27686_21_gram1232_run0_eq (run_from_eq row27686Orientation.signs 32 25 0xa654a693649354939683a6536492a38295626352648142818471826186b963b996b8b39861a598a396a392a3a2735273817396718741a621862192a03270a94063b996b8b39864a561a5917498a390a39783a273827381732173a073a65376536352a051705187415041503186213270a940 box27686_21_gram1232_run32_eq (box27686_21_gram1232_run64_eq))

def box27686_21_gram1232 : Tree 12 := .close 89 0xa654a693649354939683a6536492a38295626352648142818471826186b963b996b8b39861a598a396a392a3a2735273817396718741a621862192a03270a94063b996b8b39864a561a5917498a390a39783a273827381732173a073a65376536352a051705187415041503186213270a9409840974090a38493a983827352738173a073615284715471537170519741a341a9409840914084a7a67587a380a35273a0738073507387a175a1a471a371a341
private theorem box27686_21_gram1232_checked : box27686_21_gram1232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1231_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1232_run (by decide +kernel)

private def box27686_21_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1231_right.bind (run row27686Orientation.signs 32 0x61a58471a62161a581738741a62161a5a62161a58173a62161a58741a621a94061a58471a62161a5a62161a58493a6536352984087a3a27352738173a073807384715371a34184a787a375a1a471a341))).map Grid.toRows)
private def box27686_21_gram1233_run0 : Option (Grid 12) := box27686_21_gram1233_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1233_run0_eq : (box27686_21_gram1231_right.bind (run row27686Orientation.signs 32 0x61a58471a62161a581738741a62161a5a62161a58173a62161a58741a621a94061a58471a62161a5a62161a58493a6536352984087a3a27352738173a073807384715371a34184a787a375a1a471a341)) = box27686_21_gram1233_run0 := by decide +kernel

private def box27686_21_gram1233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1233_run0.bind (run row27686Orientation.signs 8 0x61a58471a62161a581738741a62161a5))).map Grid.toRows)
private def box27686_21_gram1233_run32 : Option (Grid 12) := box27686_21_gram1233_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1233_run32_eq : (box27686_21_gram1233_run0.bind (run row27686Orientation.signs 8 0x61a58471a62161a581738741a62161a5)) = box27686_21_gram1233_run32 := by decide +kernel

private theorem box27686_21_gram1233_run : box27686_21_gram1231_right.bind (run row27686Orientation.signs 40 0x61a58471a62161a581738741a62161a5a62161a58173a62161a58741a621a94061a58471a62161a5a62161a58493a6536352984087a3a27352738173a073807384715371a34184a787a375a1a471a341) = box27686_21_gram1233_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a58471a62161a581738741a62161a5a62161a58173a62161a58741a621a94061a58471a62161a5a62161a58493a6536352984087a3a27352738173a073807384715371a34184a787a375a1a471a341 box27686_21_gram1233_run0_eq (box27686_21_gram1233_run32_eq)

private def box27686_21_gram1233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1233_run32 0 0 3 7 (23937198398064) false).map Grid.toRows)
private def box27686_21_gram1233_left : Option (Grid 12) := box27686_21_gram1233_leftRows.map Grid.ofRows
private theorem box27686_21_gram1233_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1233_run32 0 0 3 7 (23937198398064) false = box27686_21_gram1233_left := by decide +kernel

private def box27686_21_gram1233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1233_run32 0 0 3 7 (23937198398064) true).map Grid.toRows)
private def box27686_21_gram1233_right : Option (Grid 12) := box27686_21_gram1233_rightRows.map Grid.ofRows
private theorem box27686_21_gram1233_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1233_run32 0 0 3 7 (23937198398064) true = box27686_21_gram1233_right := by decide +kernel

private def box27686_21_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1233_left.bind (run row27686Orientation.signs 32 0x719696a561a5a693a98397537692a38295629671957182617621632192a0a9409740914086b996b861a592a390a3a98397839873a2738273527381732173a073769296718741a3414031a621862192a03270a940974061a597a387a390a3a983a273827381732173a073765391436352a3715371437187417031a6213270))).map Grid.toRows)
private def box27686_21_gram1234_run0 : Option (Grid 12) := box27686_21_gram1234_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1234_run0_eq : (box27686_21_gram1233_left.bind (run row27686Orientation.signs 32 0x719696a561a5a693a98397537692a38295629671957182617621632192a0a9409740914086b996b861a592a390a3a98397839873a2738273527381732173a073769296718741a3414031a621862192a03270a940974061a597a387a390a3a983a273827381732173a073765391436352a3715371437187417031a6213270)) = box27686_21_gram1234_run0 := by decide +kernel

private def box27686_21_gram1234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1234_run0.bind (run row27686Orientation.signs 31 0x719696a561a5a693a98397537692a38295629671957182617621632192a0a9409740914086b996b861a592a390a3a98397839873a2738273527381732173))).map Grid.toRows)
private def box27686_21_gram1234_run32 : Option (Grid 12) := box27686_21_gram1234_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1234_run32_eq : (box27686_21_gram1234_run0.bind (run row27686Orientation.signs 31 0x719696a561a5a693a98397537692a38295629671957182617621632192a0a9409740914086b996b861a592a390a3a98397839873a2738273527381732173)) = box27686_21_gram1234_run32 := by decide +kernel

private theorem box27686_21_gram1234_run : box27686_21_gram1233_left.bind (run row27686Orientation.signs 63 0x719696a561a5a693a98397537692a38295629671957182617621632192a0a9409740914086b996b861a592a390a3a98397839873a2738273527381732173a073769296718741a3414031a621862192a03270a940974061a597a387a390a3a983a273827381732173a073765391436352a3715371437187417031a6213270) = box27686_21_gram1234_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x719696a561a5a693a98397537692a38295629671957182617621632192a0a9409740914086b996b861a592a390a3a98397839873a2738273527381732173a073769296718741a3414031a621862192a03270a940974061a597a387a390a3a983a273827381732173a073765391436352a3715371437187417031a6213270 box27686_21_gram1234_run0_eq (box27686_21_gram1234_run32_eq)

def box27686_21_gram1234 : Tree 12 := .close 63 0x719696a561a5a693a98397537692a38295629671957182617621632192a0a9409740914086b996b861a592a390a3a98397839873a2738273527381732173a073769296718741a3414031a621862192a03270a940974061a597a387a390a3a983a273827381732173a073765391436352a3715371437187417031a6213270
private theorem box27686_21_gram1234_checked : box27686_21_gram1234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1233_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1234_run (by decide +kernel)

private def box27686_21_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1233_right.bind (run row27686Orientation.signs 32 0x60828072607276916091608196718261862176219740914086b996b896a561a590a39873957382738173217380739671957187414031a62186213270a9409740914061a597a387a382a390a38493a983a273827381732173a073765391436352a3715371437187417031a6213270))).map Grid.toRows)
private def box27686_21_gram1235_run0 : Option (Grid 12) := box27686_21_gram1235_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1235_run0_eq : (box27686_21_gram1233_right.bind (run row27686Orientation.signs 32 0x60828072607276916091608196718261862176219740914086b996b896a561a590a39873957382738173217380739671957187414031a62186213270a9409740914061a597a387a382a390a38493a983a273827381732173a073765391436352a3715371437187417031a6213270)) = box27686_21_gram1235_run0 := by decide +kernel

private def box27686_21_gram1235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1235_run0.bind (run row27686Orientation.signs 23 0x60828072607276916091608196718261862176219740914086b996b896a561a590a3987395738273817321738073))).map Grid.toRows)
private def box27686_21_gram1235_run32 : Option (Grid 12) := box27686_21_gram1235_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1235_run32_eq : (box27686_21_gram1235_run0.bind (run row27686Orientation.signs 23 0x60828072607276916091608196718261862176219740914086b996b896a561a590a3987395738273817321738073)) = box27686_21_gram1235_run32 := by decide +kernel

private theorem box27686_21_gram1235_run : box27686_21_gram1233_right.bind (run row27686Orientation.signs 55 0x60828072607276916091608196718261862176219740914086b996b896a561a590a39873957382738173217380739671957187414031a62186213270a9409740914061a597a387a382a390a38493a983a273827381732173a073765391436352a3715371437187417031a6213270) = box27686_21_gram1235_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x60828072607276916091608196718261862176219740914086b996b896a561a590a39873957382738173217380739671957187414031a62186213270a9409740914061a597a387a382a390a38493a983a273827381732173a073765391436352a3715371437187417031a6213270 box27686_21_gram1235_run0_eq (box27686_21_gram1235_run32_eq)

def box27686_21_gram1235 : Tree 12 := .close 55 0x60828072607276916091608196718261862176219740914086b996b896a561a590a39873957382738173217380739671957187414031a62186213270a9409740914061a597a387a382a390a38493a983a273827381732173a073765391436352a3715371437187417031a6213270
private theorem box27686_21_gram1235_checked : box27686_21_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1233_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1235_run (by decide +kernel)

def box27686_21_gram1233 : Tree 12 := .split 40 0x61a58471a62161a581738741a62161a5a62161a58173a62161a58741a621a94061a58471a62161a5a62161a58493a6536352984087a3a27352738173a073807384715371a34184a787a375a1a471a341 3 7 (23937198398064) box27686_21_gram1234 box27686_21_gram1235
private theorem box27686_21_gram1233_checked : box27686_21_gram1233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1231_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1233_run box27686_21_gram1233_left_eq box27686_21_gram1233_right_eq box27686_21_gram1234_checked box27686_21_gram1235_checked

def box27686_21_gram1231 : Tree 12 := .split 13 0x84932173637298315031403132709143a471a371537143717031 1 10 (127832457398717) box27686_21_gram1232 box27686_21_gram1233
private theorem box27686_21_gram1231_checked : box27686_21_gram1231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1227_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1231_run box27686_21_gram1231_left_eq box27686_21_gram1231_right_eq box27686_21_gram1232_checked box27686_21_gram1233_checked

def box27686_21_gram1227 : Tree 12 := .split 0 0x0 1 7 (-82107188418115) box27686_21_gram1228 box27686_21_gram1231
private theorem box27686_21_gram1227_checked : box27686_21_gram1227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1226_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1227_run box27686_21_gram1227_left_eq box27686_21_gram1227_right_eq box27686_21_gram1228_checked box27686_21_gram1231_checked

private theorem box27686_21_gram1236_run : box27686_21_gram1226_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1226_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1226_right

private def box27686_21_gram1236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1226_right 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1236_left : Option (Grid 12) := box27686_21_gram1236_leftRows.map Grid.ofRows
private theorem box27686_21_gram1236_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1226_right 0 0 1 7 (-82107188418115) false = box27686_21_gram1236_left := by decide +kernel

private def box27686_21_gram1236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1226_right 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1236_right : Option (Grid 12) := box27686_21_gram1236_rightRows.map Grid.ofRows
private theorem box27686_21_gram1236_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1226_right 0 0 1 7 (-82107188418115) true = box27686_21_gram1236_right := by decide +kernel

private def box27686_21_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1236_left.bind (run row27686Orientation.signs 20 0x87938493819398739871a9409740914097a387a3a34140313270a940a0739143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram1237_run0 : Option (Grid 12) := box27686_21_gram1237_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1237_run0_eq : (box27686_21_gram1236_left.bind (run row27686Orientation.signs 20 0x87938493819398739871a9409740914097a387a3a34140313270a940a0739143a471a37143717031)) = box27686_21_gram1237_run0 := by decide +kernel

private theorem box27686_21_gram1237_run : box27686_21_gram1236_left.bind (run row27686Orientation.signs 20 0x87938493819398739871a9409740914097a387a3a34140313270a940a0739143a471a37143717031) = box27686_21_gram1237_run0 :=
  box27686_21_gram1237_run0_eq

private def box27686_21_gram1237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1237_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1237_left : Option (Grid 12) := box27686_21_gram1237_leftRows.map Grid.ofRows
private theorem box27686_21_gram1237_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1237_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1237_left := by decide +kernel

private def box27686_21_gram1237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1237_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1237_right : Option (Grid 12) := box27686_21_gram1237_rightRows.map Grid.ofRows
private theorem box27686_21_gram1237_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1237_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1237_right := by decide +kernel

private def box27686_21_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1237_left.bind (run row27686Orientation.signs 13 0x10a991a490a4a094a0849174a9839783a073807387a1a471a371))).map Grid.toRows)
private def box27686_21_gram1238_run0 : Option (Grid 12) := box27686_21_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1238_run0_eq : (box27686_21_gram1237_left.bind (run row27686Orientation.signs 13 0x10a991a490a4a094a0849174a9839783a073807387a1a471a371)) = box27686_21_gram1238_run0 := by decide +kernel

private theorem box27686_21_gram1238_run : box27686_21_gram1237_left.bind (run row27686Orientation.signs 13 0x10a991a490a4a094a0849174a9839783a073807387a1a471a371) = box27686_21_gram1238_run0 :=
  box27686_21_gram1238_run0_eq

def box27686_21_gram1238 : Tree 12 := .close 13 0x10a991a490a4a094a0849174a9839783a073807387a1a471a371
private theorem box27686_21_gram1238_checked : box27686_21_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1237_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1238_run (by decide +kernel)

private def box27686_21_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1237_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b793b19381939783a940b39884a798a387a390a3a983a341a9405273a07375a1a471a341))).map Grid.toRows)
private def box27686_21_gram1239_run0 : Option (Grid 12) := box27686_21_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1239_run0_eq : (box27686_21_gram1237_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b793b19381939783a940b39884a798a387a390a3a983a341a9405273a07375a1a471a341)) = box27686_21_gram1239_run0 := by decide +kernel

private theorem box27686_21_gram1239_run : box27686_21_gram1237_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b793b19381939783a940b39884a798a387a390a3a983a341a9405273a07375a1a471a341) = box27686_21_gram1239_run0 :=
  box27686_21_gram1239_run0_eq

def box27686_21_gram1239 : Tree 12 := .close 29 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b793b19381939783a940b39884a798a387a390a3a983a341a9405273a07375a1a471a341
private theorem box27686_21_gram1239_checked : box27686_21_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1237_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1239_run (by decide +kernel)

def box27686_21_gram1237 : Tree 12 := .split 20 0x87938493819398739871a9409740914097a387a3a34140313270a940a0739143a471a37143717031 1 10 (127832457398717) box27686_21_gram1238 box27686_21_gram1239
private theorem box27686_21_gram1237_checked : box27686_21_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1236_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1237_run box27686_21_gram1237_left_eq box27686_21_gram1237_right_eq box27686_21_gram1238_checked box27686_21_gram1239_checked

private def box27686_21_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1236_right.bind (run row27686Orientation.signs 14 0x8493987187a321736372a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram1240_run0 : Option (Grid 12) := box27686_21_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1240_run0_eq : (box27686_21_gram1236_right.bind (run row27686Orientation.signs 14 0x8493987187a321736372a3419731403132709143a471a37143717031)) = box27686_21_gram1240_run0 := by decide +kernel

private theorem box27686_21_gram1240_run : box27686_21_gram1236_right.bind (run row27686Orientation.signs 14 0x8493987187a321736372a3419731403132709143a471a37143717031) = box27686_21_gram1240_run0 :=
  box27686_21_gram1240_run0_eq

private def box27686_21_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1240_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1240_left : Option (Grid 12) := box27686_21_gram1240_leftRows.map Grid.ofRows
private theorem box27686_21_gram1240_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1240_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1240_left := by decide +kernel

private def box27686_21_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1240_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1240_right : Option (Grid 12) := box27686_21_gram1240_rightRows.map Grid.ofRows
private theorem box27686_21_gram1240_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1240_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1240_right := by decide +kernel

private def box27686_21_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1240_left.bind (run row27686Orientation.signs 32 0xa96596a3a693956263529571974063b996b852b6917498a3b2a39783b57387a1ba81b7818741862192a03270a940b19861a5b79490a3b193819382739173a073a6536352705187415031b398917498a387a38493a9839783a27352738173984384715371a3415041a940984084a7a67587a380a3a07375a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram1241_run0 : Option (Grid 12) := box27686_21_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1241_run0_eq : (box27686_21_gram1240_left.bind (run row27686Orientation.signs 32 0xa96596a3a693956263529571974063b996b852b6917498a3b2a39783b57387a1ba81b7818741862192a03270a940b19861a5b79490a3b193819382739173a073a6536352705187415031b398917498a387a38493a9839783a27352738173984384715371a3415041a940984084a7a67587a380a3a07375a154a1a471a371)) = box27686_21_gram1241_run0 := by decide +kernel

private def box27686_21_gram1241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1241_run0.bind (run row27686Orientation.signs 31 0xa96596a3a693956263529571974063b996b852b6917498a3b2a39783b57387a1ba81b7818741862192a03270a940b19861a5b79490a3b193819382739173))).map Grid.toRows)
private def box27686_21_gram1241_run32 : Option (Grid 12) := box27686_21_gram1241_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1241_run32_eq : (box27686_21_gram1241_run0.bind (run row27686Orientation.signs 31 0xa96596a3a693956263529571974063b996b852b6917498a3b2a39783b57387a1ba81b7818741862192a03270a940b19861a5b79490a3b193819382739173)) = box27686_21_gram1241_run32 := by decide +kernel

private theorem box27686_21_gram1241_run : box27686_21_gram1240_left.bind (run row27686Orientation.signs 63 0xa96596a3a693956263529571974063b996b852b6917498a3b2a39783b57387a1ba81b7818741862192a03270a940b19861a5b79490a3b193819382739173a073a6536352705187415031b398917498a387a38493a9839783a27352738173984384715371a3415041a940984084a7a67587a380a3a07375a154a1a471a371) = box27686_21_gram1241_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xa96596a3a693956263529571974063b996b852b6917498a3b2a39783b57387a1ba81b7818741862192a03270a940b19861a5b79490a3b193819382739173a073a6536352705187415031b398917498a387a38493a9839783a27352738173984384715371a3415041a940984084a7a67587a380a3a07375a154a1a471a371 box27686_21_gram1241_run0_eq (box27686_21_gram1241_run32_eq)

def box27686_21_gram1241 : Tree 12 := .close 63 0xa96596a3a693956263529571974063b996b852b6917498a3b2a39783b57387a1ba81b7818741862192a03270a940b19861a5b79490a3b193819382739173a073a6536352705187415031b398917498a387a38493a9839783a27352738173984384715371a3415041a940984084a7a67587a380a3a07375a154a1a471a371
private theorem box27686_21_gram1241_checked : box27686_21_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1240_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1241_run (by decide +kernel)

private def box27686_21_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1240_right.bind (run row27686Orientation.signs 32 0x819384719840819380738471874198408193807384718741984090a38193807384718741a9409840914090a381938073a94098408471a0515031914087a390a384938193a98398735273807350735371a341a94098409740914084a787a3a073807387a175a1a471a341))).map Grid.toRows)
private def box27686_21_gram1242_run0 : Option (Grid 12) := box27686_21_gram1242_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1242_run0_eq : (box27686_21_gram1240_right.bind (run row27686Orientation.signs 32 0x819384719840819380738471874198408193807384718741984090a38193807384718741a9409840914090a381938073a94098408471a0515031914087a390a384938193a98398735273807350735371a341a94098409740914084a787a3a073807387a175a1a471a341)) = box27686_21_gram1242_run0 := by decide +kernel

private def box27686_21_gram1242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1242_run0.bind (run row27686Orientation.signs 21 0x819384719840819380738471874198408193807384718741984090a38193807384718741a94098409140))).map Grid.toRows)
private def box27686_21_gram1242_run32 : Option (Grid 12) := box27686_21_gram1242_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1242_run32_eq : (box27686_21_gram1242_run0.bind (run row27686Orientation.signs 21 0x819384719840819380738471874198408193807384718741984090a38193807384718741a94098409140)) = box27686_21_gram1242_run32 := by decide +kernel

private theorem box27686_21_gram1242_run : box27686_21_gram1240_right.bind (run row27686Orientation.signs 53 0x819384719840819380738471874198408193807384718741984090a38193807384718741a9409840914090a381938073a94098408471a0515031914087a390a384938193a98398735273807350735371a341a94098409740914084a787a3a073807387a175a1a471a341) = box27686_21_gram1242_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x819384719840819380738471874198408193807384718741984090a38193807384718741a9409840914090a381938073a94098408471a0515031914087a390a384938193a98398735273807350735371a341a94098409740914084a787a3a073807387a175a1a471a341 box27686_21_gram1242_run0_eq (box27686_21_gram1242_run32_eq)

private def box27686_21_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1242_run32 0 0 3 7 (35802648702368) false).map Grid.toRows)
private def box27686_21_gram1242_left : Option (Grid 12) := box27686_21_gram1242_leftRows.map Grid.ofRows
private theorem box27686_21_gram1242_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1242_run32 0 0 3 7 (35802648702368) false = box27686_21_gram1242_left := by decide +kernel

private def box27686_21_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1242_run32 0 0 3 7 (35802648702368) true).map Grid.toRows)
private def box27686_21_gram1242_right : Option (Grid 12) := box27686_21_gram1242_rightRows.map Grid.ofRows
private theorem box27686_21_gram1242_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1242_run32 0 0 3 7 (35802648702368) true = box27686_21_gram1242_right := by decide +kernel

private def box27686_21_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1242_left.bind (run row27686Orientation.signs 32 0x529696a5a693956263529671957192a0a9409740914063b996b8b39861a598a392a390a3a9839873a2735273a0737692a3414031a621862192a03270a940974061a587a382a390a3a983a273827381732173a073a65391436352a37153714371874170313270))).map Grid.toRows)
private def box27686_21_gram1243_run0 : Option (Grid 12) := box27686_21_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1243_run0_eq : (box27686_21_gram1242_left.bind (run row27686Orientation.signs 32 0x529696a5a693956263529671957192a0a9409740914063b996b8b39861a598a392a390a3a9839873a2735273a0737692a3414031a621862192a03270a940974061a587a382a390a3a983a273827381732173a073a65391436352a37153714371874170313270)) = box27686_21_gram1243_run0 := by decide +kernel

private def box27686_21_gram1243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1243_run0.bind (run row27686Orientation.signs 19 0x529696a5a693956263529671957192a0a9409740914063b996b8b39861a598a392a390a3a983))).map Grid.toRows)
private def box27686_21_gram1243_run32 : Option (Grid 12) := box27686_21_gram1243_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1243_run32_eq : (box27686_21_gram1243_run0.bind (run row27686Orientation.signs 19 0x529696a5a693956263529671957192a0a9409740914063b996b8b39861a598a392a390a3a983)) = box27686_21_gram1243_run32 := by decide +kernel

private theorem box27686_21_gram1243_run : box27686_21_gram1242_left.bind (run row27686Orientation.signs 51 0x529696a5a693956263529671957192a0a9409740914063b996b8b39861a598a392a390a3a9839873a2735273a0737692a3414031a621862192a03270a940974061a587a382a390a3a983a273827381732173a073a65391436352a37153714371874170313270) = box27686_21_gram1243_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x529696a5a693956263529671957192a0a9409740914063b996b8b39861a598a392a390a3a9839873a2735273a0737692a3414031a621862192a03270a940974061a587a382a390a3a983a273827381732173a073a65391436352a37153714371874170313270 box27686_21_gram1243_run0_eq (box27686_21_gram1243_run32_eq)

def box27686_21_gram1243 : Tree 12 := .close 51 0x529696a5a693956263529671957192a0a9409740914063b996b8b39861a598a392a390a3a9839873a2735273a0737692a3414031a621862192a03270a940974061a587a382a390a3a983a273827381732173a073a65391436352a37153714371874170313270
private theorem box27686_21_gram1243_checked : box27686_21_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1242_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1243_run (by decide +kernel)

private def box27686_21_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1242_right.bind (run row27686Orientation.signs 32 0x52b652969675b2a3b573b792769295629671957176219740914096b8b39861a5b79498a392a397839873a27376924031a621862192a03270a940974061a597a387a382a390a3a983a273827381732173a073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1244_run0 : Option (Grid 12) := box27686_21_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1244_run0_eq : (box27686_21_gram1242_right.bind (run row27686Orientation.signs 32 0x52b652969675b2a3b573b792769295629671957176219740914096b8b39861a5b79498a392a397839873a27376924031a621862192a03270a940974061a597a387a382a390a3a983a273827381732173a073a6536352a3715371437170313270)) = box27686_21_gram1244_run0 := by decide +kernel

private def box27686_21_gram1244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1244_run0.bind (run row27686Orientation.signs 16 0x52b652969675b2a3b573b792769295629671957176219740914096b8b39861a5))).map Grid.toRows)
private def box27686_21_gram1244_run32 : Option (Grid 12) := box27686_21_gram1244_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1244_run32_eq : (box27686_21_gram1244_run0.bind (run row27686Orientation.signs 16 0x52b652969675b2a3b573b792769295629671957176219740914096b8b39861a5)) = box27686_21_gram1244_run32 := by decide +kernel

private theorem box27686_21_gram1244_run : box27686_21_gram1242_right.bind (run row27686Orientation.signs 48 0x52b652969675b2a3b573b792769295629671957176219740914096b8b39861a5b79498a392a397839873a27376924031a621862192a03270a940974061a597a387a382a390a3a983a273827381732173a073a6536352a3715371437170313270) = box27686_21_gram1244_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b652969675b2a3b573b792769295629671957176219740914096b8b39861a5b79498a392a397839873a27376924031a621862192a03270a940974061a597a387a382a390a3a983a273827381732173a073a6536352a3715371437170313270 box27686_21_gram1244_run0_eq (box27686_21_gram1244_run32_eq)

def box27686_21_gram1244 : Tree 12 := .close 48 0x52b652969675b2a3b573b792769295629671957176219740914096b8b39861a5b79498a392a397839873a27376924031a621862192a03270a940974061a597a387a382a390a3a983a273827381732173a073a6536352a3715371437170313270
private theorem box27686_21_gram1244_checked : box27686_21_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1242_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1244_run (by decide +kernel)

def box27686_21_gram1242 : Tree 12 := .split 53 0x819384719840819380738471874198408193807384718741984090a38193807384718741a9409840914090a381938073a94098408471a0515031914087a390a384938193a98398735273807350735371a341a94098409740914084a787a3a073807387a175a1a471a341 3 7 (35802648702368) box27686_21_gram1243 box27686_21_gram1244
private theorem box27686_21_gram1242_checked : box27686_21_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1240_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1242_run box27686_21_gram1242_left_eq box27686_21_gram1242_right_eq box27686_21_gram1243_checked box27686_21_gram1244_checked

def box27686_21_gram1240 : Tree 12 := .split 14 0x8493987187a321736372a3419731403132709143a471a37143717031 1 10 (127832457398717) box27686_21_gram1241 box27686_21_gram1242
private theorem box27686_21_gram1240_checked : box27686_21_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1236_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1240_run box27686_21_gram1240_left_eq box27686_21_gram1240_right_eq box27686_21_gram1241_checked box27686_21_gram1242_checked

def box27686_21_gram1236 : Tree 12 := .split 0 0x0 1 7 (-82107188418115) box27686_21_gram1237 box27686_21_gram1240
private theorem box27686_21_gram1236_checked : box27686_21_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1226_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1236_run box27686_21_gram1236_left_eq box27686_21_gram1236_right_eq box27686_21_gram1237_checked box27686_21_gram1240_checked

def box27686_21_gram1226 : Tree 12 := .split 2 0x75a1a941 3 7 (29869923550216) box27686_21_gram1227 box27686_21_gram1236
theorem box27686_21_gram1226_checked : box27686_21_gram1226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1225_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1226_run box27686_21_gram1226_left_eq box27686_21_gram1226_right_eq box27686_21_gram1227_checked box27686_21_gram1236_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
