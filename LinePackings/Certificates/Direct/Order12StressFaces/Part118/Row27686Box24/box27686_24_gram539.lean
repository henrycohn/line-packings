module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram527_right.bind (run row27686Orientation.signs 2 0xa0737031))).map Grid.toRows)
private def box27686_24_gram539_run0 : Option (Grid 12) := box27686_24_gram539_run0Rows.map Grid.ofRows
private theorem box27686_24_gram539_run0_eq : (box27686_24_gram527_right.bind (run row27686Orientation.signs 2 0xa0737031)) = box27686_24_gram539_run0 := by decide +kernel

private theorem box27686_24_gram539_run : box27686_24_gram527_right.bind (run row27686Orientation.signs 2 0xa0737031) = box27686_24_gram539_run0 :=
  box27686_24_gram539_run0_eq

private def box27686_24_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram539_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram539_left : Option (Grid 12) := box27686_24_gram539_leftRows.map Grid.ofRows
private theorem box27686_24_gram539_left_eq : splitChild? row27686Orientation.signs box27686_24_gram539_run0 0 0 1 10 (151587809946824) false = box27686_24_gram539_left := by decide +kernel

private def box27686_24_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram539_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram539_right : Option (Grid 12) := box27686_24_gram539_rightRows.map Grid.ofRows
private theorem box27686_24_gram539_right_eq : splitChild? row27686Orientation.signs box27686_24_gram539_run0 0 0 1 10 (151587809946824) true = box27686_24_gram539_right := by decide +kernel

private def box27686_24_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram539_left.bind (run row27686Orientation.signs 7 0xa94084a787a3a04187a1a471a341))).map Grid.toRows)
private def box27686_24_gram540_run0 : Option (Grid 12) := box27686_24_gram540_run0Rows.map Grid.ofRows
private theorem box27686_24_gram540_run0_eq : (box27686_24_gram539_left.bind (run row27686Orientation.signs 7 0xa94084a787a3a04187a1a471a341)) = box27686_24_gram540_run0 := by decide +kernel

private theorem box27686_24_gram540_run : box27686_24_gram539_left.bind (run row27686Orientation.signs 7 0xa94084a787a3a04187a1a471a341) = box27686_24_gram540_run0 :=
  box27686_24_gram540_run0_eq

private def box27686_24_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram540_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram540_left : Option (Grid 12) := box27686_24_gram540_leftRows.map Grid.ofRows
private theorem box27686_24_gram540_left_eq : splitChild? row27686Orientation.signs box27686_24_gram540_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram540_left := by decide +kernel

private def box27686_24_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram540_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram540_right : Option (Grid 12) := box27686_24_gram540_rightRows.map Grid.ofRows
private theorem box27686_24_gram540_right_eq : splitChild? row27686Orientation.signs box27686_24_gram540_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram540_right := by decide +kernel

private def box27686_24_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram540_left.bind (run row27686Orientation.signs 13 0x984080a384938471a041403198a387a375a1a471a37143719741))).map Grid.toRows)
private def box27686_24_gram541_run0 : Option (Grid 12) := box27686_24_gram541_run0Rows.map Grid.ofRows
private theorem box27686_24_gram541_run0_eq : (box27686_24_gram540_left.bind (run row27686Orientation.signs 13 0x984080a384938471a041403198a387a375a1a471a37143719741)) = box27686_24_gram541_run0 := by decide +kernel

private theorem box27686_24_gram541_run : box27686_24_gram540_left.bind (run row27686Orientation.signs 13 0x984080a384938471a041403198a387a375a1a471a37143719741) = box27686_24_gram541_run0 :=
  box27686_24_gram541_run0_eq

private def box27686_24_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram541_run0 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram541_left : Option (Grid 12) := box27686_24_gram541_leftRows.map Grid.ofRows
private theorem box27686_24_gram541_left_eq : splitChild? row27686Orientation.signs box27686_24_gram541_run0 0 0 3 7 (-10290783233313) false = box27686_24_gram541_left := by decide +kernel

private def box27686_24_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram541_run0 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram541_right : Option (Grid 12) := box27686_24_gram541_rightRows.map Grid.ofRows
private theorem box27686_24_gram541_right_eq : splitChild? row27686Orientation.signs box27686_24_gram541_run0 0 0 3 7 (-10290783233313) true = box27686_24_gram541_right := by decide +kernel

private def box27686_24_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram541_left.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b265b573ba32b73252b6b265b573b7a8b2a8ba81b781a940b398b198b1939083987382739173817380739740b39887939873a27352739073a04140313270974087a3a371537143717031))).map Grid.toRows)
private def box27686_24_gram542_run0 : Option (Grid 12) := box27686_24_gram542_run0Rows.map Grid.ofRows
private theorem box27686_24_gram542_run0_eq : (box27686_24_gram541_left.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b265b573ba32b73252b6b265b573b7a8b2a8ba81b781a940b398b198b1939083987382739173817380739740b39887939873a27352739073a04140313270974087a3a371537143717031)) = box27686_24_gram542_run0 := by decide +kernel

private def box27686_24_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram542_run0.bind (run row27686Orientation.signs 11 0xb253b562b3a9a9b8b2a852b6b265b573ba32b73252b6))).map Grid.toRows)
private def box27686_24_gram542_run32 : Option (Grid 12) := box27686_24_gram542_run32Rows.map Grid.ofRows
private theorem box27686_24_gram542_run32_eq : (box27686_24_gram542_run0.bind (run row27686Orientation.signs 11 0xb253b562b3a9a9b8b2a852b6b265b573ba32b73252b6)) = box27686_24_gram542_run32 := by decide +kernel

private theorem box27686_24_gram542_run : box27686_24_gram541_left.bind (run row27686Orientation.signs 43 0xb253b562b3a9a9b8b2a852b6b265b573ba32b73252b6b265b573b7a8b2a8ba81b781a940b398b198b1939083987382739173817380739740b39887939873a27352739073a04140313270974087a3a371537143717031) = box27686_24_gram542_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb253b562b3a9a9b8b2a852b6b265b573ba32b73252b6b265b573b7a8b2a8ba81b781a940b398b198b1939083987382739173817380739740b39887939873a27352739073a04140313270974087a3a371537143717031 box27686_24_gram542_run0_eq (box27686_24_gram542_run32_eq)

def box27686_24_gram542 : Tree 12 := .close 43 0xb253b562b3a9a9b8b2a852b6b265b573ba32b73252b6b265b573b7a8b2a8ba81b781a940b398b198b1939083987382739173817380739740b39887939873a27352739073a04140313270974087a3a371537143717031
private theorem box27686_24_gram542_checked : box27686_24_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram541_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram542_run (by decide +kernel)

private def box27686_24_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram541_right.bind (run row27686Orientation.signs 19 0xb7a8ba81b193b7838173b39887939873974087a391739073403132709740a371537143717031))).map Grid.toRows)
private def box27686_24_gram543_run0 : Option (Grid 12) := box27686_24_gram543_run0Rows.map Grid.ofRows
private theorem box27686_24_gram543_run0_eq : (box27686_24_gram541_right.bind (run row27686Orientation.signs 19 0xb7a8ba81b193b7838173b39887939873974087a391739073403132709740a371537143717031)) = box27686_24_gram543_run0 := by decide +kernel

private theorem box27686_24_gram543_run : box27686_24_gram541_right.bind (run row27686Orientation.signs 19 0xb7a8ba81b193b7838173b39887939873974087a391739073403132709740a371537143717031) = box27686_24_gram543_run0 :=
  box27686_24_gram543_run0_eq

private def box27686_24_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram543_run0 0 0 1 10 (145906007743989) false).map Grid.toRows)
private def box27686_24_gram543_left : Option (Grid 12) := box27686_24_gram543_leftRows.map Grid.ofRows
private theorem box27686_24_gram543_left_eq : splitChild? row27686Orientation.signs box27686_24_gram543_run0 0 0 1 10 (145906007743989) false = box27686_24_gram543_left := by decide +kernel

private def box27686_24_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram543_run0 0 0 1 10 (145906007743989) true).map Grid.toRows)
private def box27686_24_gram543_right : Option (Grid 12) := box27686_24_gram543_rightRows.map Grid.ofRows
private theorem box27686_24_gram543_right_eq : splitChild? row27686Orientation.signs box27686_24_gram543_run0 0 0 1 10 (145906007743989) true = box27686_24_gram543_right := by decide +kernel

private def box27686_24_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram543_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573ba32b3a9a341a940b265b79497a3a983b573a2735273a07375a1a471a371))).map Grid.toRows)
private def box27686_24_gram544_run0 : Option (Grid 12) := box27686_24_gram544_run0Rows.map Grid.ofRows
private theorem box27686_24_gram544_run0_eq : (box27686_24_gram543_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573ba32b3a9a341a940b265b79497a3a983b573a2735273a07375a1a471a371)) = box27686_24_gram544_run0 := by decide +kernel

private theorem box27686_24_gram544_run : box27686_24_gram543_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b573ba32b3a9a341a940b265b79497a3a983b573a2735273a07375a1a471a371) = box27686_24_gram544_run0 :=
  box27686_24_gram544_run0_eq

def box27686_24_gram544 : Tree 12 := .close 18 0x52b6b2a3b573ba32b3a9a341a940b265b79497a3a983b573a2735273a07375a1a471a371
private theorem box27686_24_gram544_checked : box27686_24_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram543_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram544_run (by decide +kernel)

private def box27686_24_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram543_right.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b5738273ba32b732b781a940b7a8b398b198b26587a3b1939873b573a2735273ba325371a341a041b7a8b375b26587a3b573a273527375a1ba81a471a341))).map Grid.toRows)
private def box27686_24_gram545_run0 : Option (Grid 12) := box27686_24_gram545_run0Rows.map Grid.ofRows
private theorem box27686_24_gram545_run0_eq : (box27686_24_gram543_right.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b5738273ba32b732b781a940b7a8b398b198b26587a3b1939873b573a2735273ba325371a341a041b7a8b375b26587a3b573a273527375a1ba81a471a341)) = box27686_24_gram545_run0 := by decide +kernel

private def box27686_24_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram545_run0.bind (run row27686Orientation.signs 7 0xb253b562b3a9a9b8b2a852b6b375))).map Grid.toRows)
private def box27686_24_gram545_run32 : Option (Grid 12) := box27686_24_gram545_run32Rows.map Grid.ofRows
private theorem box27686_24_gram545_run32_eq : (box27686_24_gram545_run0.bind (run row27686Orientation.signs 7 0xb253b562b3a9a9b8b2a852b6b375)) = box27686_24_gram545_run32 := by decide +kernel

private theorem box27686_24_gram545_run : box27686_24_gram543_right.bind (run row27686Orientation.signs 39 0xb253b562b3a9a9b8b2a852b6b375b265b5738273ba32b732b781a940b7a8b398b198b26587a3b1939873b573a2735273ba325371a341a041b7a8b375b26587a3b573a273527375a1ba81a471a341) = box27686_24_gram545_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb253b562b3a9a9b8b2a852b6b375b265b5738273ba32b732b781a940b7a8b398b198b26587a3b1939873b573a2735273ba325371a341a041b7a8b375b26587a3b573a273527375a1ba81a471a341 box27686_24_gram545_run0_eq (box27686_24_gram545_run32_eq)

def box27686_24_gram545 : Tree 12 := .close 39 0xb253b562b3a9a9b8b2a852b6b375b265b5738273ba32b732b781a940b7a8b398b198b26587a3b1939873b573a2735273ba325371a341a041b7a8b375b26587a3b573a273527375a1ba81a471a341
private theorem box27686_24_gram545_checked : box27686_24_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram543_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram545_run (by decide +kernel)

def box27686_24_gram543 : Tree 12 := .split 19 0xb7a8ba81b193b7838173b39887939873974087a391739073403132709740a371537143717031 1 10 (145906007743989) box27686_24_gram544 box27686_24_gram545
private theorem box27686_24_gram543_checked : box27686_24_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram541_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram543_run box27686_24_gram543_left_eq box27686_24_gram543_right_eq box27686_24_gram544_checked box27686_24_gram545_checked

def box27686_24_gram541 : Tree 12 := .split 13 0x984080a384938471a041403198a387a375a1a471a37143719741 3 7 (-10290783233313) box27686_24_gram542 box27686_24_gram543
private theorem box27686_24_gram541_checked : box27686_24_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram540_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram541_run box27686_24_gram541_left_eq box27686_24_gram541_right_eq box27686_24_gram542_checked box27686_24_gram543_checked

private def box27686_24_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram540_right.bind (run row27686Orientation.signs 18 0x6052503198408493527380738471537197414031327098a387a387a175a1a37143717031))).map Grid.toRows)
private def box27686_24_gram546_run0 : Option (Grid 12) := box27686_24_gram546_run0Rows.map Grid.ofRows
private theorem box27686_24_gram546_run0_eq : (box27686_24_gram540_right.bind (run row27686Orientation.signs 18 0x6052503198408493527380738471537197414031327098a387a387a175a1a37143717031)) = box27686_24_gram546_run0 := by decide +kernel

private theorem box27686_24_gram546_run : box27686_24_gram540_right.bind (run row27686Orientation.signs 18 0x6052503198408493527380738471537197414031327098a387a387a175a1a37143717031) = box27686_24_gram546_run0 :=
  box27686_24_gram546_run0_eq

private def box27686_24_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram546_run0 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram546_left : Option (Grid 12) := box27686_24_gram546_leftRows.map Grid.ofRows
private theorem box27686_24_gram546_left_eq : splitChild? row27686Orientation.signs box27686_24_gram546_run0 0 0 3 7 (-10290783233313) false = box27686_24_gram546_left := by decide +kernel

private def box27686_24_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram546_run0 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram546_right : Option (Grid 12) := box27686_24_gram546_rightRows.map Grid.ofRows
private theorem box27686_24_gram546_right_eq : splitChild? row27686Orientation.signs box27686_24_gram546_run0 0 0 3 7 (-10290783233313) true = box27686_24_gram546_right := by decide +kernel

private def box27686_24_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram546_left.bind (run row27686Orientation.signs 30 0xb794b783763297409140b39887939083987391738073635297408793908398735273807353718041403132709740632087a375a38493a37143717031))).map Grid.toRows)
private def box27686_24_gram547_run0 : Option (Grid 12) := box27686_24_gram547_run0Rows.map Grid.ofRows
private theorem box27686_24_gram547_run0_eq : (box27686_24_gram546_left.bind (run row27686Orientation.signs 30 0xb794b783763297409140b39887939083987391738073635297408793908398735273807353718041403132709740632087a375a38493a37143717031)) = box27686_24_gram547_run0 := by decide +kernel

private theorem box27686_24_gram547_run : box27686_24_gram546_left.bind (run row27686Orientation.signs 30 0xb794b783763297409140b39887939083987391738073635297408793908398735273807353718041403132709740632087a375a38493a37143717031) = box27686_24_gram547_run0 :=
  box27686_24_gram547_run0_eq

private def box27686_24_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram547_run0 0 0 1 7 (-100451590121312) false).map Grid.toRows)
private def box27686_24_gram547_left : Option (Grid 12) := box27686_24_gram547_leftRows.map Grid.ofRows
private theorem box27686_24_gram547_left_eq : splitChild? row27686Orientation.signs box27686_24_gram547_run0 0 0 1 7 (-100451590121312) false = box27686_24_gram547_left := by decide +kernel

private def box27686_24_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram547_run0 0 0 1 7 (-100451590121312) true).map Grid.toRows)
private def box27686_24_gram547_right : Option (Grid 12) := box27686_24_gram547_rightRows.map Grid.ofRows
private theorem box27686_24_gram547_right_eq : splitChild? row27686Orientation.signs box27686_24_gram547_run0 0 0 1 7 (-100451590121312) true = box27686_24_gram547_right := by decide +kernel

private def box27686_24_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram547_left.bind (run row27686Orientation.signs 32 0x529692a39673957352737692635276325371632192a0a9409740961061a575a392a3a27352739173217390736052503140313270a9409740a073a65375a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram548_run0 : Option (Grid 12) := box27686_24_gram548_run0Rows.map Grid.ofRows
private theorem box27686_24_gram548_run0_eq : (box27686_24_gram547_left.bind (run row27686Orientation.signs 32 0x529692a39673957352737692635276325371632192a0a9409740961061a575a392a3a27352739173217390736052503140313270a9409740a073a65375a1a471a371537143717031)) = box27686_24_gram548_run0 := by decide +kernel

private def box27686_24_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram548_run0.bind (run row27686Orientation.signs 4 0x529692a396739573))).map Grid.toRows)
private def box27686_24_gram548_run32 : Option (Grid 12) := box27686_24_gram548_run32Rows.map Grid.ofRows
private theorem box27686_24_gram548_run32_eq : (box27686_24_gram548_run0.bind (run row27686Orientation.signs 4 0x529692a396739573)) = box27686_24_gram548_run32 := by decide +kernel

private theorem box27686_24_gram548_run : box27686_24_gram547_left.bind (run row27686Orientation.signs 36 0x529692a39673957352737692635276325371632192a0a9409740961061a575a392a3a27352739173217390736052503140313270a9409740a073a65375a1a471a371537143717031) = box27686_24_gram548_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x529692a39673957352737692635276325371632192a0a9409740961061a575a392a3a27352739173217390736052503140313270a9409740a073a65375a1a471a371537143717031 box27686_24_gram548_run0_eq (box27686_24_gram548_run32_eq)

def box27686_24_gram548 : Tree 12 := .close 36 0x529692a39673957352737692635276325371632192a0a9409740961061a575a392a3a27352739173217390736052503140313270a9409740a073a65375a1a471a371537143717031
private theorem box27686_24_gram548_checked : box27686_24_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram547_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram548_run (by decide +kernel)

private def box27686_24_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram547_right.bind (run row27686Orientation.signs 32 0x926592a3967395735273a953975376929562965263525371962192a0a940974095b675a392a390a3b5739573a27352732173b79296715371a0515031403192a03270a9409740914061a5b265b79475a390a3a983b573a2735273a0735073a65376539143635275a1a471a37163715371437197417031))).map Grid.toRows)
private def box27686_24_gram549_run0 : Option (Grid 12) := box27686_24_gram549_run0Rows.map Grid.ofRows
private theorem box27686_24_gram549_run0_eq : (box27686_24_gram547_right.bind (run row27686Orientation.signs 32 0x926592a3967395735273a953975376929562965263525371962192a0a940974095b675a392a390a3b5739573a27352732173b79296715371a0515031403192a03270a9409740914061a5b265b79475a390a3a983b573a2735273a0735073a65376539143635275a1a471a37163715371437197417031)) = box27686_24_gram549_run0 := by decide +kernel

private def box27686_24_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram549_run0.bind (run row27686Orientation.signs 27 0x926592a3967395735273a953975376929562965263525371962192a0a940974095b675a392a390a3b5739573a27352732173b7929671))).map Grid.toRows)
private def box27686_24_gram549_run32 : Option (Grid 12) := box27686_24_gram549_run32Rows.map Grid.ofRows
private theorem box27686_24_gram549_run32_eq : (box27686_24_gram549_run0.bind (run row27686Orientation.signs 27 0x926592a3967395735273a953975376929562965263525371962192a0a940974095b675a392a390a3b5739573a27352732173b7929671)) = box27686_24_gram549_run32 := by decide +kernel

private theorem box27686_24_gram549_run : box27686_24_gram547_right.bind (run row27686Orientation.signs 59 0x926592a3967395735273a953975376929562965263525371962192a0a940974095b675a392a390a3b5739573a27352732173b79296715371a0515031403192a03270a9409740914061a5b265b79475a390a3a983b573a2735273a0735073a65376539143635275a1a471a37163715371437197417031) = box27686_24_gram549_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x926592a3967395735273a953975376929562965263525371962192a0a940974095b675a392a390a3b5739573a27352732173b79296715371a0515031403192a03270a9409740914061a5b265b79475a390a3a983b573a2735273a0735073a65376539143635275a1a471a37163715371437197417031 box27686_24_gram549_run0_eq (box27686_24_gram549_run32_eq)

def box27686_24_gram549 : Tree 12 := .close 59 0x926592a3967395735273a953975376929562965263525371962192a0a940974095b675a392a390a3b5739573a27352732173b79296715371a0515031403192a03270a9409740914061a5b265b79475a390a3a983b573a2735273a0735073a65376539143635275a1a471a37163715371437197417031
private theorem box27686_24_gram549_checked : box27686_24_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram547_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram549_run (by decide +kernel)

def box27686_24_gram547 : Tree 12 := .split 30 0xb794b783763297409140b39887939083987391738073635297408793908398735273807353718041403132709740632087a375a38493a37143717031 1 7 (-100451590121312) box27686_24_gram548 box27686_24_gram549
private theorem box27686_24_gram547_checked : box27686_24_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram546_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram547_run box27686_24_gram547_left_eq box27686_24_gram547_right_eq box27686_24_gram548_checked box27686_24_gram549_checked

private def box27686_24_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram546_right.bind (run row27686Orientation.signs 25 0x61a5a62161a5a62161a5a62161a5a62161a5a27352732173a653635240313270a94063205273a073a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram550_run0 : Option (Grid 12) := box27686_24_gram550_run0Rows.map Grid.ofRows
private theorem box27686_24_gram550_run0_eq : (box27686_24_gram546_right.bind (run row27686Orientation.signs 25 0x61a5a62161a5a62161a5a62161a5a62161a5a27352732173a653635240313270a94063205273a073a3715371437170313270)) = box27686_24_gram550_run0 := by decide +kernel

private theorem box27686_24_gram550_run : box27686_24_gram546_right.bind (run row27686Orientation.signs 25 0x61a5a62161a5a62161a5a62161a5a62161a5a27352732173a653635240313270a94063205273a073a3715371437170313270) = box27686_24_gram550_run0 :=
  box27686_24_gram550_run0_eq

private def box27686_24_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram550_run0 0 0 1 7 (-100451590121312) false).map Grid.toRows)
private def box27686_24_gram550_left : Option (Grid 12) := box27686_24_gram550_leftRows.map Grid.ofRows
private theorem box27686_24_gram550_left_eq : splitChild? row27686Orientation.signs box27686_24_gram550_run0 0 0 1 7 (-100451590121312) false = box27686_24_gram550_left := by decide +kernel

private def box27686_24_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram550_run0 0 0 1 7 (-100451590121312) true).map Grid.toRows)
private def box27686_24_gram550_right : Option (Grid 12) := box27686_24_gram550_rightRows.map Grid.ofRows
private theorem box27686_24_gram550_right_eq : splitChild? row27686Orientation.signs box27686_24_gram550_run0 0 0 1 7 (-100451590121312) true = box27686_24_gram550_right := by decide +kernel

private def box27686_24_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram550_left.bind (run row27686Orientation.signs 32 0x94535372956296525471529692a396739573a27352737692635276329671537192a03270a9409740914061a575a392a390a3a983a2735273a07376539143635275a1a471a3716371537143717031a621))).map Grid.toRows)
private def box27686_24_gram551_run0 : Option (Grid 12) := box27686_24_gram551_run0Rows.map Grid.ofRows
private theorem box27686_24_gram551_run0_eq : (box27686_24_gram550_left.bind (run row27686Orientation.signs 32 0x94535372956296525471529692a396739573a27352737692635276329671537192a03270a9409740914061a575a392a390a3a983a2735273a07376539143635275a1a471a3716371537143717031a621)) = box27686_24_gram551_run0 := by decide +kernel

private def box27686_24_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram551_run0.bind (run row27686Orientation.signs 8 0x94535372956296525471529692a39673))).map Grid.toRows)
private def box27686_24_gram551_run32 : Option (Grid 12) := box27686_24_gram551_run32Rows.map Grid.ofRows
private theorem box27686_24_gram551_run32_eq : (box27686_24_gram551_run0.bind (run row27686Orientation.signs 8 0x94535372956296525471529692a39673)) = box27686_24_gram551_run32 := by decide +kernel

private theorem box27686_24_gram551_run : box27686_24_gram550_left.bind (run row27686Orientation.signs 40 0x94535372956296525471529692a396739573a27352737692635276329671537192a03270a9409740914061a575a392a390a3a983a2735273a07376539143635275a1a471a3716371537143717031a621) = box27686_24_gram551_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x94535372956296525471529692a396739573a27352737692635276329671537192a03270a9409740914061a575a392a390a3a983a2735273a07376539143635275a1a471a3716371537143717031a621 box27686_24_gram551_run0_eq (box27686_24_gram551_run32_eq)

def box27686_24_gram551 : Tree 12 := .close 40 0x94535372956296525471529692a396739573a27352737692635276329671537192a03270a9409740914061a575a392a390a3a983a2735273a07376539143635275a1a471a3716371537143717031a621
private theorem box27686_24_gram551_checked : box27686_24_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram550_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram551_run (by decide +kernel)

private def box27686_24_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram550_right.bind (run row27686Orientation.signs 28 0x52969673957376926352974092a352739671403192a03270a940974061a5a073765391439043635275a1a471a3716371537143717031a621))).map Grid.toRows)
private def box27686_24_gram552_run0 : Option (Grid 12) := box27686_24_gram552_run0Rows.map Grid.ofRows
private theorem box27686_24_gram552_run0_eq : (box27686_24_gram550_right.bind (run row27686Orientation.signs 28 0x52969673957376926352974092a352739671403192a03270a940974061a5a073765391439043635275a1a471a3716371537143717031a621)) = box27686_24_gram552_run0 := by decide +kernel

private theorem box27686_24_gram552_run : box27686_24_gram550_right.bind (run row27686Orientation.signs 28 0x52969673957376926352974092a352739671403192a03270a940974061a5a073765391439043635275a1a471a3716371537143717031a621) = box27686_24_gram552_run0 :=
  box27686_24_gram552_run0_eq

def box27686_24_gram552 : Tree 12 := .close 28 0x52969673957376926352974092a352739671403192a03270a940974061a5a073765391439043635275a1a471a3716371537143717031a621
private theorem box27686_24_gram552_checked : box27686_24_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram550_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram552_run (by decide +kernel)

def box27686_24_gram550 : Tree 12 := .split 25 0x61a5a62161a5a62161a5a62161a5a62161a5a27352732173a653635240313270a94063205273a073a3715371437170313270 1 7 (-100451590121312) box27686_24_gram551 box27686_24_gram552
private theorem box27686_24_gram550_checked : box27686_24_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram546_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram550_run box27686_24_gram550_left_eq box27686_24_gram550_right_eq box27686_24_gram551_checked box27686_24_gram552_checked

def box27686_24_gram546 : Tree 12 := .split 18 0x6052503198408493527380738471537197414031327098a387a387a175a1a37143717031 3 7 (-10290783233313) box27686_24_gram547 box27686_24_gram550
private theorem box27686_24_gram546_checked : box27686_24_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram540_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram546_run box27686_24_gram546_left_eq box27686_24_gram546_right_eq box27686_24_gram547_checked box27686_24_gram550_checked

def box27686_24_gram540 : Tree 12 := .split 7 0xa94084a787a3a04187a1a471a341 1 7 (-106133392324147) box27686_24_gram541 box27686_24_gram546
private theorem box27686_24_gram540_checked : box27686_24_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram539_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram540_run box27686_24_gram540_left_eq box27686_24_gram540_right_eq box27686_24_gram541_checked box27686_24_gram546_checked

private def box27686_24_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram539_right.bind (run row27686Orientation.signs 13 0x984080a38493a03198a3a341a94084a787a387a1a471a341a031))).map Grid.toRows)
private def box27686_24_gram553_run0 : Option (Grid 12) := box27686_24_gram553_run0Rows.map Grid.ofRows
private theorem box27686_24_gram553_run0_eq : (box27686_24_gram539_right.bind (run row27686Orientation.signs 13 0x984080a38493a03198a3a341a94084a787a387a1a471a341a031)) = box27686_24_gram553_run0 := by decide +kernel

private theorem box27686_24_gram553_run : box27686_24_gram539_right.bind (run row27686Orientation.signs 13 0x984080a38493a03198a3a341a94084a787a387a1a471a341a031) = box27686_24_gram553_run0 :=
  box27686_24_gram553_run0_eq

private def box27686_24_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram553_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram553_left : Option (Grid 12) := box27686_24_gram553_leftRows.map Grid.ofRows
private theorem box27686_24_gram553_left_eq : splitChild? row27686Orientation.signs box27686_24_gram553_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram553_left := by decide +kernel

private def box27686_24_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram553_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram553_right : Option (Grid 12) := box27686_24_gram553_rightRows.map Grid.ofRows
private theorem box27686_24_gram553_right_eq : splitChild? row27686Orientation.signs box27686_24_gram553_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram553_right := by decide +kernel

private def box27686_24_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram553_left.bind (run row27686Orientation.signs 18 0xa940974087a390a3a341a0414031a94098408493a073807375a1a4718471437197417031))).map Grid.toRows)
private def box27686_24_gram554_run0 : Option (Grid 12) := box27686_24_gram554_run0Rows.map Grid.ofRows
private theorem box27686_24_gram554_run0_eq : (box27686_24_gram553_left.bind (run row27686Orientation.signs 18 0xa940974087a390a3a341a0414031a94098408493a073807375a1a4718471437197417031)) = box27686_24_gram554_run0 := by decide +kernel

private theorem box27686_24_gram554_run : box27686_24_gram553_left.bind (run row27686Orientation.signs 18 0xa940974087a390a3a341a0414031a94098408493a073807375a1a4718471437197417031) = box27686_24_gram554_run0 :=
  box27686_24_gram554_run0_eq

private def box27686_24_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram554_run0 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram554_left : Option (Grid 12) := box27686_24_gram554_leftRows.map Grid.ofRows
private theorem box27686_24_gram554_left_eq : splitChild? row27686Orientation.signs box27686_24_gram554_run0 0 0 3 7 (-10290783233313) false = box27686_24_gram554_left := by decide +kernel

private def box27686_24_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram554_run0 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram554_right : Option (Grid 12) := box27686_24_gram554_rightRows.map Grid.ofRows
private theorem box27686_24_gram554_right_eq : splitChild? row27686Orientation.signs box27686_24_gram554_run0 0 0 3 7 (-10290783233313) true = box27686_24_gram554_right := by decide +kernel

private def box27686_24_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram554_left.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173537132709740b39887a375a390a39873a37153717031))).map Grid.toRows)
private def box27686_24_gram555_run0 : Option (Grid 12) := box27686_24_gram555_run0Rows.map Grid.ofRows
private theorem box27686_24_gram555_run0_eq : (box27686_24_gram554_left.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173537132709740b39887a375a390a39873a37153717031)) = box27686_24_gram555_run0 := by decide +kernel

private def box27686_24_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram555_run0.bind (run row27686Orientation.signs 2 0xb753b562))).map Grid.toRows)
private def box27686_24_gram555_run32 : Option (Grid 12) := box27686_24_gram555_run32Rows.map Grid.ofRows
private theorem box27686_24_gram555_run32_eq : (box27686_24_gram555_run0.bind (run row27686Orientation.signs 2 0xb753b562)) = box27686_24_gram555_run32 := by decide +kernel

private theorem box27686_24_gram555_run : box27686_24_gram554_left.bind (run row27686Orientation.signs 34 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173537132709740b39887a375a390a39873a37153717031) = box27686_24_gram555_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173537132709740b39887a375a390a39873a37153717031 box27686_24_gram555_run0_eq (box27686_24_gram555_run32_eq)

def box27686_24_gram555 : Tree 12 := .close 34 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173537132709740b39887a375a390a39873a37153717031
private theorem box27686_24_gram555_checked : box27686_24_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram554_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram555_run (by decide +kernel)

private def box27686_24_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram554_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b781b7a8b2a8b398b19882738173ba81b1988793b1939873a27352739173817332709740b39887a390a3879397839873a0737031))).map Grid.toRows)
private def box27686_24_gram556_run0 : Option (Grid 12) := box27686_24_gram556_run0Rows.map Grid.ofRows
private theorem box27686_24_gram556_run0_eq : (box27686_24_gram554_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b781b7a8b2a8b398b19882738173ba81b1988793b1939873a27352739173817332709740b39887a390a3879397839873a0737031)) = box27686_24_gram556_run0 := by decide +kernel

private theorem box27686_24_gram556_run : box27686_24_gram554_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b781b7a8b2a8b398b19882738173ba81b1988793b1939873a27352739173817332709740b39887a390a3879397839873a0737031) = box27686_24_gram556_run0 :=
  box27686_24_gram556_run0_eq

def box27686_24_gram556 : Tree 12 := .close 29 0x52b6b265b573b781b7a8b2a8b398b19882738173ba81b1988793b1939873a27352739173817332709740b39887a390a3879397839873a0737031
private theorem box27686_24_gram556_checked : box27686_24_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram554_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram556_run (by decide +kernel)

def box27686_24_gram554 : Tree 12 := .split 18 0xa940974087a390a3a341a0414031a94098408493a073807375a1a4718471437197417031 3 7 (-10290783233313) box27686_24_gram555 box27686_24_gram556
private theorem box27686_24_gram554_checked : box27686_24_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram553_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram554_run box27686_24_gram554_left_eq box27686_24_gram554_right_eq box27686_24_gram555_checked box27686_24_gram556_checked

private def box27686_24_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram553_right.bind (run row27686Orientation.signs 29 0xa9409740632090a3a273605287a1a03132a0a940a2735273a341503140313270984087a380a38493a07375a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_24_gram557_run0 : Option (Grid 12) := box27686_24_gram557_run0Rows.map Grid.ofRows
private theorem box27686_24_gram557_run0_eq : (box27686_24_gram553_right.bind (run row27686Orientation.signs 29 0xa9409740632090a3a273605287a1a03132a0a940a2735273a341503140313270984087a380a38493a07375a1a4718471a3715371437197417031)) = box27686_24_gram557_run0 := by decide +kernel

private theorem box27686_24_gram557_run : box27686_24_gram553_right.bind (run row27686Orientation.signs 29 0xa9409740632090a3a273605287a1a03132a0a940a2735273a341503140313270984087a380a38493a07375a1a4718471a3715371437197417031) = box27686_24_gram557_run0 :=
  box27686_24_gram557_run0_eq

private def box27686_24_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram557_run0 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram557_left : Option (Grid 12) := box27686_24_gram557_leftRows.map Grid.ofRows
private theorem box27686_24_gram557_left_eq : splitChild? row27686Orientation.signs box27686_24_gram557_run0 0 0 3 7 (-10290783233313) false = box27686_24_gram557_left := by decide +kernel

private def box27686_24_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram557_run0 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram557_right : Option (Grid 12) := box27686_24_gram557_rightRows.map Grid.ofRows
private theorem box27686_24_gram557_right_eq : splitChild? row27686Orientation.signs box27686_24_gram557_run0 0 0 3 7 (-10290783233313) true = box27686_24_gram557_right := by decide +kernel

private def box27686_24_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram557_left.bind (run row27686Orientation.signs 32 0x9265967352739753769295627632962192a09140961096b861a592a390a3987363526052a6218621632132a0a94061a5a6759573a273827352739173817321735073a653635287a15371a03132a0974087a375a390a3a27352738173a073a371537170313270))).map Grid.toRows)
private def box27686_24_gram558_run0 : Option (Grid 12) := box27686_24_gram558_run0Rows.map Grid.ofRows
private theorem box27686_24_gram558_run0_eq : (box27686_24_gram557_left.bind (run row27686Orientation.signs 32 0x9265967352739753769295627632962192a09140961096b861a592a390a3987363526052a6218621632132a0a94061a5a6759573a273827352739173817321735073a653635287a15371a03132a0974087a375a390a3a27352738173a073a371537170313270)) = box27686_24_gram558_run0 := by decide +kernel

private def box27686_24_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram558_run0.bind (run row27686Orientation.signs 19 0x9265967352739753769295627632962192a09140961096b861a592a390a3987363526052a621))).map Grid.toRows)
private def box27686_24_gram558_run32 : Option (Grid 12) := box27686_24_gram558_run32Rows.map Grid.ofRows
private theorem box27686_24_gram558_run32_eq : (box27686_24_gram558_run0.bind (run row27686Orientation.signs 19 0x9265967352739753769295627632962192a09140961096b861a592a390a3987363526052a621)) = box27686_24_gram558_run32 := by decide +kernel

private theorem box27686_24_gram558_run : box27686_24_gram557_left.bind (run row27686Orientation.signs 51 0x9265967352739753769295627632962192a09140961096b861a592a390a3987363526052a6218621632132a0a94061a5a6759573a273827352739173817321735073a653635287a15371a03132a0974087a375a390a3a27352738173a073a371537170313270) = box27686_24_gram558_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x9265967352739753769295627632962192a09140961096b861a592a390a3987363526052a6218621632132a0a94061a5a6759573a273827352739173817321735073a653635287a15371a03132a0974087a375a390a3a27352738173a073a371537170313270 box27686_24_gram558_run0_eq (box27686_24_gram558_run32_eq)

def box27686_24_gram558 : Tree 12 := .close 51 0x9265967352739753769295627632962192a09140961096b861a592a390a3987363526052a6218621632132a0a94061a5a6759573a273827352739173817321735073a653635287a15371a03132a0974087a375a390a3a27352738173a073a371537170313270
private theorem box27686_24_gram558_checked : box27686_24_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram557_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram558_run (by decide +kernel)

private def box27686_24_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram557_right.bind (run row27686Orientation.signs 32 0x9265967397537692956263527691967163b996b861a5b3755273b79276929671a621862192a032a086b996b8b39861a5b26592a39873b5739573a2738273527391738173217387a19671a051a621862132a0a94097409140b39861a5b79487a390a3b7839873a27382739173817321735073a6537653635287a15371a051a341403132a0a9409740b398a67587a375a390a39873a27352738173a0735073637153714371703132a0))).map Grid.toRows)
private def box27686_24_gram559_run0 : Option (Grid 12) := box27686_24_gram559_run0Rows.map Grid.ofRows
private theorem box27686_24_gram559_run0_eq : (box27686_24_gram557_right.bind (run row27686Orientation.signs 32 0x9265967397537692956263527691967163b996b861a5b3755273b79276929671a621862192a032a086b996b8b39861a5b26592a39873b5739573a2738273527391738173217387a19671a051a621862132a0a94097409140b39861a5b79487a390a3b7839873a27382739173817321735073a6537653635287a15371a051a341403132a0a9409740b398a67587a375a390a39873a27352738173a0735073637153714371703132a0)) = box27686_24_gram559_run0 := by decide +kernel

private def box27686_24_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram559_run0.bind (run row27686Orientation.signs 32 0x9265967397537692956263527691967163b996b861a5b3755273b79276929671a621862192a032a086b996b8b39861a5b26592a39873b5739573a2738273527391738173217387a19671a051a621862132a0a94097409140b39861a5b79487a390a3b7839873a273))).map Grid.toRows)
private def box27686_24_gram559_run32 : Option (Grid 12) := box27686_24_gram559_run32Rows.map Grid.ofRows
private theorem box27686_24_gram559_run32_eq : (box27686_24_gram559_run0.bind (run row27686Orientation.signs 32 0x9265967397537692956263527691967163b996b861a5b3755273b79276929671a621862192a032a086b996b8b39861a5b26592a39873b5739573a2738273527391738173217387a19671a051a621862132a0a94097409140b39861a5b79487a390a3b7839873a273)) = box27686_24_gram559_run32 := by decide +kernel

private def box27686_24_gram559_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram559_run32.bind (run row27686Orientation.signs 20 0x9265967397537692956263527691967163b996b861a5b3755273b79276929671a621862192a032a0))).map Grid.toRows)
private def box27686_24_gram559_run64 : Option (Grid 12) := box27686_24_gram559_run64Rows.map Grid.ofRows
private theorem box27686_24_gram559_run64_eq : (box27686_24_gram559_run32.bind (run row27686Orientation.signs 20 0x9265967397537692956263527691967163b996b861a5b3755273b79276929671a621862192a032a0)) = box27686_24_gram559_run64 := by decide +kernel

private theorem box27686_24_gram559_run : box27686_24_gram557_right.bind (run row27686Orientation.signs 84 0x9265967397537692956263527691967163b996b861a5b3755273b79276929671a621862192a032a086b996b8b39861a5b26592a39873b5739573a2738273527391738173217387a19671a051a621862132a0a94097409140b39861a5b79487a390a3b7839873a27382739173817321735073a6537653635287a15371a051a341403132a0a9409740b398a67587a375a390a39873a27352738173a0735073637153714371703132a0) = box27686_24_gram559_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x9265967397537692956263527691967163b996b861a5b3755273b79276929671a621862192a032a086b996b8b39861a5b26592a39873b5739573a2738273527391738173217387a19671a051a621862132a0a94097409140b39861a5b79487a390a3b7839873a27382739173817321735073a6537653635287a15371a051a341403132a0a9409740b398a67587a375a390a39873a27352738173a0735073637153714371703132a0 box27686_24_gram559_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x9265967397537692956263527691967163b996b861a5b3755273b79276929671a621862192a032a086b996b8b39861a5b26592a39873b5739573a2738273527391738173217387a19671a051a621862132a0a94097409140b39861a5b79487a390a3b7839873a273 box27686_24_gram559_run32_eq (box27686_24_gram559_run64_eq))

def box27686_24_gram559 : Tree 12 := .close 84 0x9265967397537692956263527691967163b996b861a5b3755273b79276929671a621862192a032a086b996b8b39861a5b26592a39873b5739573a2738273527391738173217387a19671a051a621862132a0a94097409140b39861a5b79487a390a3b7839873a27382739173817321735073a6537653635287a15371a051a341403132a0a9409740b398a67587a375a390a39873a27352738173a0735073637153714371703132a0
private theorem box27686_24_gram559_checked : box27686_24_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram557_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram559_run (by decide +kernel)

def box27686_24_gram557 : Tree 12 := .split 29 0xa9409740632090a3a273605287a1a03132a0a940a2735273a341503140313270984087a380a38493a07375a1a4718471a3715371437197417031 3 7 (-10290783233313) box27686_24_gram558 box27686_24_gram559
private theorem box27686_24_gram557_checked : box27686_24_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram553_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram557_run box27686_24_gram557_left_eq box27686_24_gram557_right_eq box27686_24_gram558_checked box27686_24_gram559_checked

def box27686_24_gram553 : Tree 12 := .split 13 0x984080a38493a03198a3a341a94084a787a387a1a471a341a031 1 7 (-106133392324147) box27686_24_gram554 box27686_24_gram557
private theorem box27686_24_gram553_checked : box27686_24_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram539_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram553_run box27686_24_gram553_left_eq box27686_24_gram553_right_eq box27686_24_gram554_checked box27686_24_gram557_checked

def box27686_24_gram539 : Tree 12 := .split 2 0xa0737031 1 10 (151587809946824) box27686_24_gram540 box27686_24_gram553
theorem box27686_24_gram539_checked : box27686_24_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram527_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram539_run box27686_24_gram539_left_eq box27686_24_gram539_right_eq box27686_24_gram540_checked box27686_24_gram553_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
