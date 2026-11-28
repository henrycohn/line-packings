module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram432_right.bind (run row27686Orientation.signs 5 0x95415471a931437575a3))).map Grid.toRows)
private def box27686_15_gram440_run0 : Option (Grid 12) := box27686_15_gram440_run0Rows.map Grid.ofRows
private theorem box27686_15_gram440_run0_eq : (box27686_15_gram432_right.bind (run row27686Orientation.signs 5 0x95415471a931437575a3)) = box27686_15_gram440_run0 := by decide +kernel

private theorem box27686_15_gram440_run : box27686_15_gram432_right.bind (run row27686Orientation.signs 5 0x95415471a931437575a3) = box27686_15_gram440_run0 :=
  box27686_15_gram440_run0_eq

private def box27686_15_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram440_run0 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram440_left : Option (Grid 12) := box27686_15_gram440_leftRows.map Grid.ofRows
private theorem box27686_15_gram440_left_eq : splitChild? row27686Orientation.signs box27686_15_gram440_run0 0 0 1 7 (-91084123580941) false = box27686_15_gram440_left := by decide +kernel

private def box27686_15_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram440_run0 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram440_right : Option (Grid 12) := box27686_15_gram440_rightRows.map Grid.ofRows
private theorem box27686_15_gram440_right_eq : splitChild? row27686Orientation.signs box27686_15_gram440_run0 0 0 1 7 (-91084123580941) true = box27686_15_gram440_right := by decide +kernel

private def box27686_15_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram440_left.bind (run row27686Orientation.signs 3 0x504192303270))).map Grid.toRows)
private def box27686_15_gram441_run0 : Option (Grid 12) := box27686_15_gram441_run0Rows.map Grid.ofRows
private theorem box27686_15_gram441_run0_eq : (box27686_15_gram440_left.bind (run row27686Orientation.signs 3 0x504192303270)) = box27686_15_gram441_run0 := by decide +kernel

private theorem box27686_15_gram441_run : box27686_15_gram440_left.bind (run row27686Orientation.signs 3 0x504192303270) = box27686_15_gram441_run0 :=
  box27686_15_gram441_run0_eq

private def box27686_15_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram441_run0 0 0 1 10 (177243965460358) false).map Grid.toRows)
private def box27686_15_gram441_left : Option (Grid 12) := box27686_15_gram441_leftRows.map Grid.ofRows
private theorem box27686_15_gram441_left_eq : splitChild? row27686Orientation.signs box27686_15_gram441_run0 0 0 1 10 (177243965460358) false = box27686_15_gram441_left := by decide +kernel

private def box27686_15_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram441_run0 0 0 1 10 (177243965460358) true).map Grid.toRows)
private def box27686_15_gram441_right : Option (Grid 12) := box27686_15_gram441_rightRows.map Grid.ofRows
private theorem box27686_15_gram441_right_eq : splitChild? row27686Orientation.signs box27686_15_gram441_run0 0 0 1 10 (177243965460358) true = box27686_15_gram441_right := by decide +kernel

private def box27686_15_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram441_left.bind (run row27686Orientation.signs 9 0x98a3a341a94084a787a387a1a471a051a031))).map Grid.toRows)
private def box27686_15_gram442_run0 : Option (Grid 12) := box27686_15_gram442_run0Rows.map Grid.ofRows
private theorem box27686_15_gram442_run0_eq : (box27686_15_gram441_left.bind (run row27686Orientation.signs 9 0x98a3a341a94084a787a387a1a471a051a031)) = box27686_15_gram442_run0 := by decide +kernel

private theorem box27686_15_gram442_run : box27686_15_gram441_left.bind (run row27686Orientation.signs 9 0x98a3a341a94084a787a387a1a471a051a031) = box27686_15_gram442_run0 :=
  box27686_15_gram442_run0_eq

private def box27686_15_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram442_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram442_left : Option (Grid 12) := box27686_15_gram442_leftRows.map Grid.ofRows
private theorem box27686_15_gram442_left_eq : splitChild? row27686Orientation.signs box27686_15_gram442_run0 0 0 3 7 (3565060736462) false = box27686_15_gram442_left := by decide +kernel

private def box27686_15_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram442_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram442_right : Option (Grid 12) := box27686_15_gram442_rightRows.map Grid.ofRows
private theorem box27686_15_gram442_right_eq : splitChild? row27686Orientation.signs box27686_15_gram442_run0 0 0 3 7 (3565060736462) true = box27686_15_gram442_right := by decide +kernel

private def box27686_15_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram442_left.bind (run row27686Orientation.signs 11 0x97a3a94080a3a03175a3a073a3414031327043717031))).map Grid.toRows)
private def box27686_15_gram443_run0 : Option (Grid 12) := box27686_15_gram443_run0Rows.map Grid.ofRows
private theorem box27686_15_gram443_run0_eq : (box27686_15_gram442_left.bind (run row27686Orientation.signs 11 0x97a3a94080a3a03175a3a073a3414031327043717031)) = box27686_15_gram443_run0 := by decide +kernel

private theorem box27686_15_gram443_run : box27686_15_gram442_left.bind (run row27686Orientation.signs 11 0x97a3a94080a3a03175a3a073a3414031327043717031) = box27686_15_gram443_run0 :=
  box27686_15_gram443_run0_eq

private def box27686_15_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram443_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram443_left : Option (Grid 12) := box27686_15_gram443_leftRows.map Grid.ofRows
private theorem box27686_15_gram443_left_eq : splitChild? row27686Orientation.signs box27686_15_gram443_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram443_left := by decide +kernel

private def box27686_15_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram443_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram443_right : Option (Grid 12) := box27686_15_gram443_rightRows.map Grid.ofRows
private theorem box27686_15_gram443_right_eq : splitChild? row27686Orientation.signs box27686_15_gram443_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram443_right := by decide +kernel

private def box27686_15_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram443_left.bind (run row27686Orientation.signs 32 0xb7535372b562b732b2a852b6b265b573b792ba32b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b5738273b7a8b3988793ba83b783978398735273a0515031a9409740b39887a375a392a390a387939873a2735371a34140313270a9409840974087a390a38493a983a073507375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_15_gram444_run0 : Option (Grid 12) := box27686_15_gram444_run0Rows.map Grid.ofRows
private theorem box27686_15_gram444_run0_eq : (box27686_15_gram443_left.bind (run row27686Orientation.signs 32 0xb7535372b562b732b2a852b6b265b573b792ba32b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b5738273b7a8b3988793ba83b783978398735273a0515031a9409740b39887a375a392a390a387939873a2735371a34140313270a9409840974087a390a38493a983a073507375a1a4718471a37143717031)) = box27686_15_gram444_run0 := by decide +kernel

private def box27686_15_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram444_run0.bind (run row27686Orientation.signs 32 0xb7535372b562b732b2a852b6b265b573b792ba32b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b5738273b7a8b3988793ba83b78397839873))).map Grid.toRows)
private def box27686_15_gram444_run32 : Option (Grid 12) := box27686_15_gram444_run32Rows.map Grid.ofRows
private theorem box27686_15_gram444_run32_eq : (box27686_15_gram444_run0.bind (run row27686Orientation.signs 32 0xb7535372b562b732b2a852b6b265b573b792ba32b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b5738273b7a8b3988793ba83b78397839873)) = box27686_15_gram444_run32 := by decide +kernel

private theorem box27686_15_gram444_run : box27686_15_gram443_left.bind (run row27686Orientation.signs 64 0xb7535372b562b732b2a852b6b265b573b792ba32b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b5738273b7a8b3988793ba83b783978398735273a0515031a9409740b39887a375a392a390a387939873a2735371a34140313270a9409840974087a390a38493a983a073507375a1a4718471a37143717031) = box27686_15_gram444_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb7535372b562b732b2a852b6b265b573b792ba32b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b5738273b7a8b3988793ba83b783978398735273a0515031a9409740b39887a375a392a390a387939873a2735371a34140313270a9409840974087a390a38493a983a073507375a1a4718471a37143717031 box27686_15_gram444_run0_eq (box27686_15_gram444_run32_eq)

def box27686_15_gram444 : Tree 12 := .close 64 0xb7535372b562b732b2a852b6b265b573b792ba32b7a8b2a8b375b265b573b792ba3292a0a940b7a8b26590a3ba83b5738273b7a8b3988793ba83b783978398735273a0515031a9409740b39887a375a392a390a387939873a2735371a34140313270a9409840974087a390a38493a983a073507375a1a4718471a37143717031
private theorem box27686_15_gram444_checked : box27686_15_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram443_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram444_run (by decide +kernel)

private def box27686_15_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram443_right.bind (run row27686Orientation.signs 32 0xa965a6939673a953769295626352967196b861a5a621862186b961a592a3a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a398739573a2735273605287a15371503132a0a940974087a375a381a390a3a27352735371a341a031403132a0a940984075a390a380a3a273a0738073914387a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_15_gram445_run0 : Option (Grid 12) := box27686_15_gram445_run0Rows.map Grid.ofRows
private theorem box27686_15_gram445_run0_eq : (box27686_15_gram443_right.bind (run row27686Orientation.signs 32 0xa965a6939673a953769295626352967196b861a5a621862186b961a592a3a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a398739573a2735273605287a15371503132a0a940974087a375a381a390a3a27352735371a341a031403132a0a940984075a390a380a3a273a0738073914387a1a4718471a3716371537143717031)) = box27686_15_gram445_run0 := by decide +kernel

private def box27686_15_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram445_run0.bind (run row27686Orientation.signs 32 0xa965a6939673a953769295626352967196b861a5a621862186b961a592a3a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a398739573a2735273605287a15371))).map Grid.toRows)
private def box27686_15_gram445_run32 : Option (Grid 12) := box27686_15_gram445_run32Rows.map Grid.ofRows
private theorem box27686_15_gram445_run32_eq : (box27686_15_gram445_run0.bind (run row27686Orientation.signs 32 0xa965a6939673a953769295626352967196b861a5a621862186b961a592a3a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a398739573a2735273605287a15371)) = box27686_15_gram445_run32 := by decide +kernel

private def box27686_15_gram445_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram445_run32.bind (run row27686Orientation.signs 7 0xa965a6939673a953769295626352))).map Grid.toRows)
private def box27686_15_gram445_run64 : Option (Grid 12) := box27686_15_gram445_run64Rows.map Grid.ofRows
private theorem box27686_15_gram445_run64_eq : (box27686_15_gram445_run32.bind (run row27686Orientation.signs 7 0xa965a6939673a953769295626352)) = box27686_15_gram445_run64 := by decide +kernel

private theorem box27686_15_gram445_run : box27686_15_gram443_right.bind (run row27686Orientation.signs 71 0xa965a6939673a953769295626352967196b861a5a621862186b961a592a3a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a398739573a2735273605287a15371503132a0a940974087a375a381a390a3a27352735371a341a031403132a0a940984075a390a380a3a273a0738073914387a1a4718471a3716371537143717031) = box27686_15_gram445_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xa965a6939673a953769295626352967196b861a5a621862186b961a592a3a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a398739573a2735273605287a15371503132a0a940974087a375a381a390a3a27352735371a341a031403132a0a940984075a390a380a3a273a0738073914387a1a4718471a3716371537143717031 box27686_15_gram445_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xa965a6939673a953769295626352967196b861a5a621862186b961a592a3a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a398739573a2735273605287a15371 box27686_15_gram445_run32_eq (box27686_15_gram445_run64_eq))

def box27686_15_gram445 : Tree 12 := .close 71 0xa965a6939673a953769295626352967196b861a5a621862186b961a592a3a273827352732173a6537692635296a092a032a0a94097406320a67575a392a390a398739573a2735273605287a15371503132a0a940974087a375a381a390a3a27352735371a341a031403132a0a940984075a390a380a3a273a0738073914387a1a4718471a3716371537143717031
private theorem box27686_15_gram445_checked : box27686_15_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram443_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram445_run (by decide +kernel)

def box27686_15_gram443 : Tree 12 := .split 11 0x97a3a94080a3a03175a3a073a3414031327043717031 1 7 (-102650048262245) box27686_15_gram444 box27686_15_gram445
private theorem box27686_15_gram443_checked : box27686_15_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram442_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram443_run box27686_15_gram443_left_eq box27686_15_gram443_right_eq box27686_15_gram444_checked box27686_15_gram445_checked

private def box27686_15_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram442_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_15_gram446_run0 : Option (Grid 12) := box27686_15_gram446_run0Rows.map Grid.ofRows
private theorem box27686_15_gram446_run0_eq : (box27686_15_gram442_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_15_gram446_run0 := by decide +kernel

private theorem box27686_15_gram446_run : box27686_15_gram442_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_15_gram446_run0 :=
  box27686_15_gram446_run0_eq

private def box27686_15_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram446_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram446_left : Option (Grid 12) := box27686_15_gram446_leftRows.map Grid.ofRows
private theorem box27686_15_gram446_left_eq : splitChild? row27686Orientation.signs box27686_15_gram446_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram446_left := by decide +kernel

private def box27686_15_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram446_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram446_right : Option (Grid 12) := box27686_15_gram446_rightRows.map Grid.ofRows
private theorem box27686_15_gram446_right_eq : splitChild? row27686Orientation.signs box27686_15_gram446_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram446_right := by decide +kernel

private def box27686_15_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram446_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b7a8b2a8b398b792ba3292a0a940b2659873b5738273527353719740b7a8ba83b783b39875a390a38793978398735371a051a940974087a375a392a3a273a34140313270984097a38493a9838073507375a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_15_gram447_run0 : Option (Grid 12) := box27686_15_gram447_run0Rows.map Grid.ofRows
private theorem box27686_15_gram447_run0_eq : (box27686_15_gram446_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b7a8b2a8b398b792ba3292a0a940b2659873b5738273527353719740b7a8ba83b783b39875a390a38793978398735371a051a940974087a375a392a3a273a34140313270984097a38493a9838073507375a1a4718471a371537143717031)) = box27686_15_gram447_run0 := by decide +kernel

private def box27686_15_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram447_run0.bind (run row27686Orientation.signs 18 0x52b6b573b562b7a8b2a8b398b792ba3292a0a940b2659873b5738273527353719740b7a8))).map Grid.toRows)
private def box27686_15_gram447_run32 : Option (Grid 12) := box27686_15_gram447_run32Rows.map Grid.ofRows
private theorem box27686_15_gram447_run32_eq : (box27686_15_gram447_run0.bind (run row27686Orientation.signs 18 0x52b6b573b562b7a8b2a8b398b792ba3292a0a940b2659873b5738273527353719740b7a8)) = box27686_15_gram447_run32 := by decide +kernel

private theorem box27686_15_gram447_run : box27686_15_gram446_left.bind (run row27686Orientation.signs 50 0x52b6b573b562b7a8b2a8b398b792ba3292a0a940b2659873b5738273527353719740b7a8ba83b783b39875a390a38793978398735371a051a940974087a375a392a3a273a34140313270984097a38493a9838073507375a1a4718471a371537143717031) = box27686_15_gram447_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b6b573b562b7a8b2a8b398b792ba3292a0a940b2659873b5738273527353719740b7a8ba83b783b39875a390a38793978398735371a051a940974087a375a392a3a273a34140313270984097a38493a9838073507375a1a4718471a371537143717031 box27686_15_gram447_run0_eq (box27686_15_gram447_run32_eq)

def box27686_15_gram447 : Tree 12 := .close 50 0x52b6b573b562b7a8b2a8b398b792ba3292a0a940b2659873b5738273527353719740b7a8ba83b783b39875a390a38793978398735371a051a940974087a375a392a3a273a34140313270984097a38493a9838073507375a1a4718471a371537143717031
private theorem box27686_15_gram447_checked : box27686_15_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram446_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram447_run (by decide +kernel)

private def box27686_15_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram446_right.bind (run row27686Orientation.signs 32 0x527360525371503132a0a940b398b79475a3b7839873a27352735371a051503132a09740b39875a390a39873a2735371a940974087a375a381a390a3a9835371a341a03140313270a940984097a38493a07380735073914387a175a1a4718471a37143717031))).map Grid.toRows)
private def box27686_15_gram448_run0 : Option (Grid 12) := box27686_15_gram448_run0Rows.map Grid.ofRows
private theorem box27686_15_gram448_run0_eq : (box27686_15_gram446_right.bind (run row27686Orientation.signs 32 0x527360525371503132a0a940b398b79475a3b7839873a27352735371a051503132a09740b39875a390a39873a2735371a940974087a375a381a390a3a9835371a341a03140313270a940984097a38493a07380735073914387a175a1a4718471a37143717031)) = box27686_15_gram448_run0 := by decide +kernel

private def box27686_15_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram448_run0.bind (run row27686Orientation.signs 19 0x527360525371503132a0a940b398b79475a3b7839873a27352735371a051503132a09740b398))).map Grid.toRows)
private def box27686_15_gram448_run32 : Option (Grid 12) := box27686_15_gram448_run32Rows.map Grid.ofRows
private theorem box27686_15_gram448_run32_eq : (box27686_15_gram448_run0.bind (run row27686Orientation.signs 19 0x527360525371503132a0a940b398b79475a3b7839873a27352735371a051503132a09740b398)) = box27686_15_gram448_run32 := by decide +kernel

private theorem box27686_15_gram448_run : box27686_15_gram446_right.bind (run row27686Orientation.signs 51 0x527360525371503132a0a940b398b79475a3b7839873a27352735371a051503132a09740b39875a390a39873a2735371a940974087a375a381a390a3a9835371a341a03140313270a940984097a38493a07380735073914387a175a1a4718471a37143717031) = box27686_15_gram448_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x527360525371503132a0a940b398b79475a3b7839873a27352735371a051503132a09740b39875a390a39873a2735371a940974087a375a381a390a3a9835371a341a03140313270a940984097a38493a07380735073914387a175a1a4718471a37143717031 box27686_15_gram448_run0_eq (box27686_15_gram448_run32_eq)

private def box27686_15_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram448_run32 0 0 1 10 (168861818564560) false).map Grid.toRows)
private def box27686_15_gram448_left : Option (Grid 12) := box27686_15_gram448_leftRows.map Grid.ofRows
private theorem box27686_15_gram448_left_eq : splitChild? row27686Orientation.signs box27686_15_gram448_run32 0 0 1 10 (168861818564560) false = box27686_15_gram448_left := by decide +kernel

private def box27686_15_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram448_run32 0 0 1 10 (168861818564560) true).map Grid.toRows)
private def box27686_15_gram448_right : Option (Grid 12) := box27686_15_gram448_rightRows.map Grid.ofRows
private theorem box27686_15_gram448_right_eq : splitChild? row27686Orientation.signs box27686_15_gram448_run32 0 0 1 10 (168861818564560) true = box27686_15_gram448_right := by decide +kernel

private def box27686_15_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram448_left.bind (run row27686Orientation.signs 32 0x7693967376926372976276919671974063b996b861a592a390a376929671a651a621862192a032a0a94097409140b39861a5a621b3a861a592a381a390a39873a27382732173a6537692635232a0a9409740a67587a375a392a390a3a2735273a07375a1a471a3416320))).map Grid.toRows)
private def box27686_15_gram449_run0 : Option (Grid 12) := box27686_15_gram449_run0Rows.map Grid.ofRows
private theorem box27686_15_gram449_run0_eq : (box27686_15_gram448_left.bind (run row27686Orientation.signs 32 0x7693967376926372976276919671974063b996b861a592a390a376929671a651a621862192a032a0a94097409140b39861a5a621b3a861a592a381a390a39873a27382732173a6537692635232a0a9409740a67587a375a392a390a3a2735273a07375a1a471a3416320)) = box27686_15_gram449_run0 := by decide +kernel

private def box27686_15_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram449_run0.bind (run row27686Orientation.signs 21 0x7693967376926372976276919671974063b996b861a592a390a376929671a651a621862192a032a0a940))).map Grid.toRows)
private def box27686_15_gram449_run32 : Option (Grid 12) := box27686_15_gram449_run32Rows.map Grid.ofRows
private theorem box27686_15_gram449_run32_eq : (box27686_15_gram449_run0.bind (run row27686Orientation.signs 21 0x7693967376926372976276919671974063b996b861a592a390a376929671a651a621862192a032a0a940)) = box27686_15_gram449_run32 := by decide +kernel

private theorem box27686_15_gram449_run : box27686_15_gram448_left.bind (run row27686Orientation.signs 53 0x7693967376926372976276919671974063b996b861a592a390a376929671a651a621862192a032a0a94097409140b39861a5a621b3a861a592a381a390a39873a27382732173a6537692635232a0a9409740a67587a375a392a390a3a2735273a07375a1a471a3416320) = box27686_15_gram449_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x7693967376926372976276919671974063b996b861a592a390a376929671a651a621862192a032a0a94097409140b39861a5a621b3a861a592a381a390a39873a27382732173a6537692635232a0a9409740a67587a375a392a390a3a2735273a07375a1a471a3416320 box27686_15_gram449_run0_eq (box27686_15_gram449_run32_eq)

def box27686_15_gram449 : Tree 12 := .close 53 0x7693967376926372976276919671974063b996b861a592a390a376929671a651a621862192a032a0a94097409140b39861a5a621b3a861a592a381a390a39873a27382732173a6537692635232a0a9409740a67587a375a392a390a3a2735273a07375a1a471a3416320
private theorem box27686_15_gram449_checked : box27686_15_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram448_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram449_run (by decide +kernel)

private def box27686_15_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram448_right.bind (run row27686Orientation.signs 32 0xb162b261b2a8b1a8b19861a5b26591a381a321a3ba93b193ba83b57382735273217391435371a341a62132a0a9409840914084a743a761a5b375b79497a387a375a321a390a380a3a983b783b573a273a073a653635287a175a153a180a1a471a341a0316320))).map Grid.toRows)
private def box27686_15_gram450_run0 : Option (Grid 12) := box27686_15_gram450_run0Rows.map Grid.ofRows
private theorem box27686_15_gram450_run0_eq : (box27686_15_gram448_right.bind (run row27686Orientation.signs 32 0xb162b261b2a8b1a8b19861a5b26591a381a321a3ba93b193ba83b57382735273217391435371a341a62132a0a9409840914084a743a761a5b375b79497a387a375a321a390a380a3a983b783b573a273a073a653635287a175a153a180a1a471a341a0316320)) = box27686_15_gram450_run0 := by decide +kernel

private def box27686_15_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram450_run0.bind (run row27686Orientation.signs 19 0xb162b261b2a8b1a8b19861a5b26591a381a321a3ba93b193ba83b57382735273217391435371))).map Grid.toRows)
private def box27686_15_gram450_run32 : Option (Grid 12) := box27686_15_gram450_run32Rows.map Grid.ofRows
private theorem box27686_15_gram450_run32_eq : (box27686_15_gram450_run0.bind (run row27686Orientation.signs 19 0xb162b261b2a8b1a8b19861a5b26591a381a321a3ba93b193ba83b57382735273217391435371)) = box27686_15_gram450_run32 := by decide +kernel

private theorem box27686_15_gram450_run : box27686_15_gram448_right.bind (run row27686Orientation.signs 51 0xb162b261b2a8b1a8b19861a5b26591a381a321a3ba93b193ba83b57382735273217391435371a341a62132a0a9409840914084a743a761a5b375b79497a387a375a321a390a380a3a983b783b573a273a073a653635287a175a153a180a1a471a341a0316320) = box27686_15_gram450_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb162b261b2a8b1a8b19861a5b26591a381a321a3ba93b193ba83b57382735273217391435371a341a62132a0a9409840914084a743a761a5b375b79497a387a375a321a390a380a3a983b783b573a273a073a653635287a175a153a180a1a471a341a0316320 box27686_15_gram450_run0_eq (box27686_15_gram450_run32_eq)

def box27686_15_gram450 : Tree 12 := .close 51 0xb162b261b2a8b1a8b19861a5b26591a381a321a3ba93b193ba83b57382735273217391435371a341a62132a0a9409840914084a743a761a5b375b79497a387a375a321a390a380a3a983b783b573a273a073a653635287a175a153a180a1a471a341a0316320
private theorem box27686_15_gram450_checked : box27686_15_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram448_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram450_run (by decide +kernel)

def box27686_15_gram448 : Tree 12 := .split 51 0x527360525371503132a0a940b398b79475a3b7839873a27352735371a051503132a09740b39875a390a39873a2735371a940974087a375a381a390a3a9835371a341a03140313270a940984097a38493a07380735073914387a175a1a4718471a37143717031 1 10 (168861818564560) box27686_15_gram449 box27686_15_gram450
private theorem box27686_15_gram448_checked : box27686_15_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram446_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram448_run box27686_15_gram448_left_eq box27686_15_gram448_right_eq box27686_15_gram449_checked box27686_15_gram450_checked

def box27686_15_gram446 : Tree 12 := .split 1 0x87a3 1 7 (-102650048262245) box27686_15_gram447 box27686_15_gram448
private theorem box27686_15_gram446_checked : box27686_15_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram442_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram446_run box27686_15_gram446_left_eq box27686_15_gram446_right_eq box27686_15_gram447_checked box27686_15_gram448_checked

def box27686_15_gram442 : Tree 12 := .split 9 0x98a3a341a94084a787a387a1a471a051a031 3 7 (3565060736462) box27686_15_gram443 box27686_15_gram446
private theorem box27686_15_gram442_checked : box27686_15_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram441_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram442_run box27686_15_gram442_left_eq box27686_15_gram442_right_eq box27686_15_gram443_checked box27686_15_gram446_checked

private def box27686_15_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram441_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_15_gram451_run0 : Option (Grid 12) := box27686_15_gram451_run0Rows.map Grid.ofRows
private theorem box27686_15_gram451_run0_eq : (box27686_15_gram441_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_15_gram451_run0 := by decide +kernel

private theorem box27686_15_gram451_run : box27686_15_gram441_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_15_gram451_run0 :=
  box27686_15_gram451_run0_eq

def box27686_15_gram451 : Tree 12 := .close 1 0xa031
private theorem box27686_15_gram451_checked : box27686_15_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram441_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram451_run (by decide +kernel)

def box27686_15_gram441 : Tree 12 := .split 3 0x504192303270 1 10 (177243965460358) box27686_15_gram442 box27686_15_gram451
private theorem box27686_15_gram441_checked : box27686_15_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram440_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram441_run box27686_15_gram441_left_eq box27686_15_gram441_right_eq box27686_15_gram442_checked box27686_15_gram451_checked

private def box27686_15_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram440_right.bind (run row27686Orientation.signs 32 0xa940984075a371a390a380a350a3a273527387a1a4718471a341a03132a0a273a173a073a34132a0a94084a775a381a39283a273827387a1a471a341a03150314031327087a3a173a073a471a371537143717031))).map Grid.toRows)
private def box27686_15_gram452_run0 : Option (Grid 12) := box27686_15_gram452_run0Rows.map Grid.ofRows
private theorem box27686_15_gram452_run0_eq : (box27686_15_gram440_right.bind (run row27686Orientation.signs 32 0xa940984075a371a390a380a350a3a273527387a1a4718471a341a03132a0a273a173a073a34132a0a94084a775a381a39283a273827387a1a471a341a03150314031327087a3a173a073a471a371537143717031)) = box27686_15_gram452_run0 := by decide +kernel

private def box27686_15_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram452_run0.bind (run row27686Orientation.signs 10 0xa940984075a371a390a380a350a3a273527387a1))).map Grid.toRows)
private def box27686_15_gram452_run32 : Option (Grid 12) := box27686_15_gram452_run32Rows.map Grid.ofRows
private theorem box27686_15_gram452_run32_eq : (box27686_15_gram452_run0.bind (run row27686Orientation.signs 10 0xa940984075a371a390a380a350a3a273527387a1)) = box27686_15_gram452_run32 := by decide +kernel

private theorem box27686_15_gram452_run : box27686_15_gram440_right.bind (run row27686Orientation.signs 42 0xa940984075a371a390a380a350a3a273527387a1a4718471a341a03132a0a273a173a073a34132a0a94084a775a381a39283a273827387a1a471a341a03150314031327087a3a173a073a471a371537143717031) = box27686_15_gram452_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa940984075a371a390a380a350a3a273527387a1a4718471a341a03132a0a273a173a073a34132a0a94084a775a381a39283a273827387a1a471a341a03150314031327087a3a173a073a471a371537143717031 box27686_15_gram452_run0_eq (box27686_15_gram452_run32_eq)

private def box27686_15_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram452_run32 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram452_left : Option (Grid 12) := box27686_15_gram452_leftRows.map Grid.ofRows
private theorem box27686_15_gram452_left_eq : splitChild? row27686Orientation.signs box27686_15_gram452_run32 0 0 3 7 (3565060736462) false = box27686_15_gram452_left := by decide +kernel

private def box27686_15_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram452_run32 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram452_right : Option (Grid 12) := box27686_15_gram452_rightRows.map Grid.ofRows
private theorem box27686_15_gram452_right_eq : splitChild? row27686Orientation.signs box27686_15_gram452_run32 0 0 3 7 (3565060736462) true = box27686_15_gram452_right := by decide +kernel

private def box27686_15_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram452_left.bind (run row27686Orientation.signs 32 0xa651a6906190a960a9409140961060a996b898b696a561a5a67595a375a390a3a693a173a07391439562635260527632a47163715371a341a0317031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a371a321a390a380a38493a27382735273a1732173a0738073a6536352605287a1a47184715471a37153714371a03170315031403132a0a9409840632081a787a375a371a390a38493a2735273a173a07380736052a37153714371703132a0))).map Grid.toRows)
private def box27686_15_gram453_run0 : Option (Grid 12) := box27686_15_gram453_run0Rows.map Grid.ofRows
private theorem box27686_15_gram453_run0_eq : (box27686_15_gram452_left.bind (run row27686Orientation.signs 32 0xa651a6906190a960a9409140961060a996b898b696a561a5a67595a375a390a3a693a173a07391439562635260527632a47163715371a341a0317031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a371a321a390a380a38493a27382735273a1732173a0738073a6536352605287a1a47184715471a37153714371a03170315031403132a0a9409840632081a787a375a371a390a38493a2735273a173a07380736052a37153714371703132a0)) = box27686_15_gram453_run0 := by decide +kernel

private def box27686_15_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram453_run0.bind (run row27686Orientation.signs 32 0xa651a6906190a960a9409140961060a996b898b696a561a5a67595a375a390a3a693a173a07391439562635260527632a47163715371a341a0317031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a371a321a390a380a38493a27382735273a1732173a0738073a65363526052))).map Grid.toRows)
private def box27686_15_gram453_run32 : Option (Grid 12) := box27686_15_gram453_run32Rows.map Grid.ofRows
private theorem box27686_15_gram453_run32_eq : (box27686_15_gram453_run0.bind (run row27686Orientation.signs 32 0xa651a6906190a960a9409140961060a996b898b696a561a5a67595a375a390a3a693a173a07391439562635260527632a47163715371a341a0317031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a371a321a390a380a38493a27382735273a1732173a0738073a65363526052)) = box27686_15_gram453_run32 := by decide +kernel

private def box27686_15_gram453_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram453_run32.bind (run row27686Orientation.signs 30 0xa651a6906190a960a9409140961060a996b898b696a561a5a67595a375a390a3a693a173a07391439562635260527632a47163715371a341a0317031))).map Grid.toRows)
private def box27686_15_gram453_run64 : Option (Grid 12) := box27686_15_gram453_run64Rows.map Grid.ofRows
private theorem box27686_15_gram453_run64_eq : (box27686_15_gram453_run32.bind (run row27686Orientation.signs 30 0xa651a6906190a960a9409140961060a996b898b696a561a5a67595a375a390a3a693a173a07391439562635260527632a47163715371a341a0317031)) = box27686_15_gram453_run64 := by decide +kernel

private theorem box27686_15_gram453_run : box27686_15_gram452_left.bind (run row27686Orientation.signs 94 0xa651a6906190a960a9409140961060a996b898b696a561a5a67595a375a390a3a693a173a07391439562635260527632a47163715371a341a0317031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a371a321a390a380a38493a27382735273a1732173a0738073a6536352605287a1a47184715471a37153714371a03170315031403132a0a9409840632081a787a375a371a390a38493a2735273a173a07380736052a37153714371703132a0) = box27686_15_gram453_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0xa651a6906190a960a9409140961060a996b898b696a561a5a67595a375a390a3a693a173a07391439562635260527632a47163715371a341a0317031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a371a321a390a380a38493a27382735273a1732173a0738073a6536352605287a1a47184715471a37153714371a03170315031403132a0a9409840632081a787a375a371a390a38493a2735273a173a07380736052a37153714371703132a0 box27686_15_gram453_run0_eq (run_from_eq row27686Orientation.signs 32 30 0xa651a6906190a960a9409140961060a996b898b696a561a5a67595a375a390a3a693a173a07391439562635260527632a47163715371a341a0317031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a371a321a390a380a38493a27382735273a1732173a0738073a65363526052 box27686_15_gram453_run32_eq (box27686_15_gram453_run64_eq))

def box27686_15_gram453 : Tree 12 := .close 94 0xa651a6906190a960a9409140961060a996b898b696a561a5a67595a375a390a3a693a173a07391439562635260527632a47163715371a341a0317031503140318621632196a092a032a0a9409840954043a761a5a67575a392a352a381a371a321a390a380a38493a27382735273a1732173a0738073a6536352605287a1a47184715471a37153714371a03170315031403132a0a9409840632081a787a375a371a390a38493a2735273a173a07380736052a37153714371703132a0
private theorem box27686_15_gram453_checked : box27686_15_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram452_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram453_run (by decide +kernel)

private def box27686_15_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram452_right.bind (run row27686Orientation.signs 30 0x8273527391436052403132a0a940914043a787a375a3a2735273a073a341a031403132a0a471a341632043a775a390a3a273a173a0736052703132a0))).map Grid.toRows)
private def box27686_15_gram454_run0 : Option (Grid 12) := box27686_15_gram454_run0Rows.map Grid.ofRows
private theorem box27686_15_gram454_run0_eq : (box27686_15_gram452_right.bind (run row27686Orientation.signs 30 0x8273527391436052403132a0a940914043a787a375a3a2735273a073a341a031403132a0a471a341632043a775a390a3a273a173a0736052703132a0)) = box27686_15_gram454_run0 := by decide +kernel

private theorem box27686_15_gram454_run : box27686_15_gram452_right.bind (run row27686Orientation.signs 30 0x8273527391436052403132a0a940914043a787a375a3a2735273a073a341a031403132a0a471a341632043a775a390a3a273a173a0736052703132a0) = box27686_15_gram454_run0 :=
  box27686_15_gram454_run0_eq

private def box27686_15_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram454_run0 0 0 1 7 (-79567352042667) false).map Grid.toRows)
private def box27686_15_gram454_left : Option (Grid 12) := box27686_15_gram454_leftRows.map Grid.ofRows
private theorem box27686_15_gram454_left_eq : splitChild? row27686Orientation.signs box27686_15_gram454_run0 0 0 1 7 (-79567352042667) false = box27686_15_gram454_left := by decide +kernel

private def box27686_15_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram454_run0 0 0 1 7 (-79567352042667) true).map Grid.toRows)
private def box27686_15_gram454_right : Option (Grid 12) := box27686_15_gram454_rightRows.map Grid.ofRows
private theorem box27686_15_gram454_right_eq : splitChild? row27686Orientation.signs box27686_15_gram454_run0 0 0 1 7 (-79567352042667) true = box27686_15_gram454_right := by decide +kernel

private def box27686_15_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram454_left.bind (run row27686Orientation.signs 32 0x926595745273975395629652967154715371762192a032a0a94097409540914096b875a392a390a39873a2735273217376929562a47154715371a341a03150314031862196a092a032a0a9409840974043a761a5a67587a375a392a381a390a3a2735273a1732173a073a6536352a471a3715371437197417031))).map Grid.toRows)
private def box27686_15_gram455_run0 : Option (Grid 12) := box27686_15_gram455_run0Rows.map Grid.ofRows
private theorem box27686_15_gram455_run0_eq : (box27686_15_gram454_left.bind (run row27686Orientation.signs 32 0x926595745273975395629652967154715371762192a032a0a94097409540914096b875a392a390a39873a2735273217376929562a47154715371a341a03150314031862196a092a032a0a9409840974043a761a5a67587a375a392a381a390a3a2735273a1732173a073a6536352a471a3715371437197417031)) = box27686_15_gram455_run0 := by decide +kernel

private def box27686_15_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram455_run0.bind (run row27686Orientation.signs 29 0x926595745273975395629652967154715371762192a032a0a94097409540914096b875a392a390a39873a2735273217376929562a47154715371))).map Grid.toRows)
private def box27686_15_gram455_run32 : Option (Grid 12) := box27686_15_gram455_run32Rows.map Grid.ofRows
private theorem box27686_15_gram455_run32_eq : (box27686_15_gram455_run0.bind (run row27686Orientation.signs 29 0x926595745273975395629652967154715371762192a032a0a94097409540914096b875a392a390a39873a2735273217376929562a47154715371)) = box27686_15_gram455_run32 := by decide +kernel

private theorem box27686_15_gram455_run : box27686_15_gram454_left.bind (run row27686Orientation.signs 61 0x926595745273975395629652967154715371762192a032a0a94097409540914096b875a392a390a39873a2735273217376929562a47154715371a341a03150314031862196a092a032a0a9409840974043a761a5a67587a375a392a381a390a3a2735273a1732173a073a6536352a471a3715371437197417031) = box27686_15_gram455_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x926595745273975395629652967154715371762192a032a0a94097409540914096b875a392a390a39873a2735273217376929562a47154715371a341a03150314031862196a092a032a0a9409840974043a761a5a67587a375a392a381a390a3a2735273a1732173a073a6536352a471a3715371437197417031 box27686_15_gram455_run0_eq (box27686_15_gram455_run32_eq)

def box27686_15_gram455 : Tree 12 := .close 61 0x926595745273975395629652967154715371762192a032a0a94097409540914096b875a392a390a39873a2735273217376929562a47154715371a341a03150314031862196a092a032a0a9409840974043a761a5a67587a375a392a381a390a3a2735273a1732173a073a6536352a471a3715371437197417031
private theorem box27686_15_gram455_checked : box27686_15_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram454_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram455_run (by decide +kernel)

private def box27686_15_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram454_right.bind (run row27686Orientation.signs 32 0x961060a996b898b696a561a5a67575a390a3a693954391439562635260527632547153714371a341a0315031862196a092a032a0a940984084a743a781a761a5a67587a375a352a371a321a390a380a3a2735273a1732173a0738073a653635287a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_15_gram456_run0 : Option (Grid 12) := box27686_15_gram456_run0Rows.map Grid.ofRows
private theorem box27686_15_gram456_run0_eq : (box27686_15_gram454_right.bind (run row27686Orientation.signs 32 0x961060a996b898b696a561a5a67575a390a3a693954391439562635260527632547153714371a341a0315031862196a092a032a0a940984084a743a781a761a5a67587a375a352a371a321a390a380a3a2735273a1732173a0738073a653635287a1a4718471a3716371537143717031)) = box27686_15_gram456_run0 := by decide +kernel

private def box27686_15_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram456_run0.bind (run row27686Orientation.signs 24 0x961060a996b898b696a561a5a67575a390a3a693954391439562635260527632547153714371a341a0315031862196a0))).map Grid.toRows)
private def box27686_15_gram456_run32 : Option (Grid 12) := box27686_15_gram456_run32Rows.map Grid.ofRows
private theorem box27686_15_gram456_run32_eq : (box27686_15_gram456_run0.bind (run row27686Orientation.signs 24 0x961060a996b898b696a561a5a67575a390a3a693954391439562635260527632547153714371a341a0315031862196a0)) = box27686_15_gram456_run32 := by decide +kernel

private theorem box27686_15_gram456_run : box27686_15_gram454_right.bind (run row27686Orientation.signs 56 0x961060a996b898b696a561a5a67575a390a3a693954391439562635260527632547153714371a341a0315031862196a092a032a0a940984084a743a781a761a5a67587a375a352a371a321a390a380a3a2735273a1732173a0738073a653635287a1a4718471a3716371537143717031) = box27686_15_gram456_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x961060a996b898b696a561a5a67575a390a3a693954391439562635260527632547153714371a341a0315031862196a092a032a0a940984084a743a781a761a5a67587a375a352a371a321a390a380a3a2735273a1732173a0738073a653635287a1a4718471a3716371537143717031 box27686_15_gram456_run0_eq (box27686_15_gram456_run32_eq)

def box27686_15_gram456 : Tree 12 := .close 56 0x961060a996b898b696a561a5a67575a390a3a693954391439562635260527632547153714371a341a0315031862196a092a032a0a940984084a743a781a761a5a67587a375a352a371a321a390a380a3a2735273a1732173a0738073a653635287a1a4718471a3716371537143717031
private theorem box27686_15_gram456_checked : box27686_15_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram454_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram456_run (by decide +kernel)

def box27686_15_gram454 : Tree 12 := .split 30 0x8273527391436052403132a0a940914043a787a375a3a2735273a073a341a031403132a0a471a341632043a775a390a3a273a173a0736052703132a0 1 7 (-79567352042667) box27686_15_gram455 box27686_15_gram456
private theorem box27686_15_gram454_checked : box27686_15_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram452_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram454_run box27686_15_gram454_left_eq box27686_15_gram454_right_eq box27686_15_gram455_checked box27686_15_gram456_checked

def box27686_15_gram452 : Tree 12 := .split 42 0xa940984075a371a390a380a350a3a273527387a1a4718471a341a03132a0a273a173a073a34132a0a94084a775a381a39283a273827387a1a471a341a03150314031327087a3a173a073a471a371537143717031 3 7 (3565060736462) box27686_15_gram453 box27686_15_gram454
private theorem box27686_15_gram452_checked : box27686_15_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram440_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram452_run box27686_15_gram452_left_eq box27686_15_gram452_right_eq box27686_15_gram453_checked box27686_15_gram454_checked

def box27686_15_gram440 : Tree 12 := .split 5 0x95415471a931437575a3 1 7 (-91084123580941) box27686_15_gram441 box27686_15_gram452
theorem box27686_15_gram440_checked : box27686_15_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram432_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram440_run box27686_15_gram440_left_eq box27686_15_gram440_right_eq box27686_15_gram441_checked box27686_15_gram452_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
