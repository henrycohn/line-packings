module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram400_right.bind (run row27686Orientation.signs 5 0x9541a931923043a775a3))).map Grid.toRows)
private def box27686_13_gram410_run0 : Option (Grid 12) := box27686_13_gram410_run0Rows.map Grid.ofRows
private theorem box27686_13_gram410_run0_eq : (box27686_13_gram400_right.bind (run row27686Orientation.signs 5 0x9541a931923043a775a3)) = box27686_13_gram410_run0 := by decide +kernel

private theorem box27686_13_gram410_run : box27686_13_gram400_right.bind (run row27686Orientation.signs 5 0x9541a931923043a775a3) = box27686_13_gram410_run0 :=
  box27686_13_gram410_run0_eq

private def box27686_13_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram410_run0 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram410_left : Option (Grid 12) := box27686_13_gram410_leftRows.map Grid.ofRows
private theorem box27686_13_gram410_left_eq : splitChild? row27686Orientation.signs box27686_13_gram410_run0 0 0 1 7 (-90268420643306) false = box27686_13_gram410_left := by decide +kernel

private def box27686_13_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram410_run0 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram410_right : Option (Grid 12) := box27686_13_gram410_rightRows.map Grid.ofRows
private theorem box27686_13_gram410_right_eq : splitChild? row27686Orientation.signs box27686_13_gram410_run0 0 0 1 7 (-90268420643306) true = box27686_13_gram410_right := by decide +kernel

private def box27686_13_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram410_left.bind (run row27686Orientation.signs 2 0x50415471))).map Grid.toRows)
private def box27686_13_gram411_run0 : Option (Grid 12) := box27686_13_gram411_run0Rows.map Grid.ofRows
private theorem box27686_13_gram411_run0_eq : (box27686_13_gram410_left.bind (run row27686Orientation.signs 2 0x50415471)) = box27686_13_gram411_run0 := by decide +kernel

private theorem box27686_13_gram411_run : box27686_13_gram410_left.bind (run row27686Orientation.signs 2 0x50415471) = box27686_13_gram411_run0 :=
  box27686_13_gram411_run0_eq

private def box27686_13_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram411_run0 0 0 1 10 (177341945049397) false).map Grid.toRows)
private def box27686_13_gram411_left : Option (Grid 12) := box27686_13_gram411_leftRows.map Grid.ofRows
private theorem box27686_13_gram411_left_eq : splitChild? row27686Orientation.signs box27686_13_gram411_run0 0 0 1 10 (177341945049397) false = box27686_13_gram411_left := by decide +kernel

private def box27686_13_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram411_run0 0 0 1 10 (177341945049397) true).map Grid.toRows)
private def box27686_13_gram411_right : Option (Grid 12) := box27686_13_gram411_rightRows.map Grid.ofRows
private theorem box27686_13_gram411_right_eq : splitChild? row27686Orientation.signs box27686_13_gram411_run0 0 0 1 10 (177341945049397) true = box27686_13_gram411_right := by decide +kernel

private def box27686_13_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram411_left.bind (run row27686Orientation.signs 8 0x98a3a341a94084a787a387a1a471a051))).map Grid.toRows)
private def box27686_13_gram412_run0 : Option (Grid 12) := box27686_13_gram412_run0Rows.map Grid.ofRows
private theorem box27686_13_gram412_run0_eq : (box27686_13_gram411_left.bind (run row27686Orientation.signs 8 0x98a3a341a94084a787a387a1a471a051)) = box27686_13_gram412_run0 := by decide +kernel

private theorem box27686_13_gram412_run : box27686_13_gram411_left.bind (run row27686Orientation.signs 8 0x98a3a341a94084a787a387a1a471a051) = box27686_13_gram412_run0 :=
  box27686_13_gram412_run0_eq

private def box27686_13_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram412_run0 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram412_left : Option (Grid 12) := box27686_13_gram412_leftRows.map Grid.ofRows
private theorem box27686_13_gram412_left_eq : splitChild? row27686Orientation.signs box27686_13_gram412_run0 0 0 3 7 (2716152159483) false = box27686_13_gram412_left := by decide +kernel

private def box27686_13_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram412_run0 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram412_right : Option (Grid 12) := box27686_13_gram412_rightRows.map Grid.ofRows
private theorem box27686_13_gram412_right_eq : splitChild? row27686Orientation.signs box27686_13_gram412_run0 0 0 3 7 (2716152159483) true = box27686_13_gram412_right := by decide +kernel

private def box27686_13_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram412_left.bind (run row27686Orientation.signs 7 0x4031327087a375a3914343717031))).map Grid.toRows)
private def box27686_13_gram413_run0 : Option (Grid 12) := box27686_13_gram413_run0Rows.map Grid.ofRows
private theorem box27686_13_gram413_run0_eq : (box27686_13_gram412_left.bind (run row27686Orientation.signs 7 0x4031327087a375a3914343717031)) = box27686_13_gram413_run0 := by decide +kernel

private theorem box27686_13_gram413_run : box27686_13_gram412_left.bind (run row27686Orientation.signs 7 0x4031327087a375a3914343717031) = box27686_13_gram413_run0 :=
  box27686_13_gram413_run0_eq

private def box27686_13_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram413_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram413_left : Option (Grid 12) := box27686_13_gram413_leftRows.map Grid.ofRows
private theorem box27686_13_gram413_left_eq : splitChild? row27686Orientation.signs box27686_13_gram413_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram413_left := by decide +kernel

private def box27686_13_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram413_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram413_right : Option (Grid 12) := box27686_13_gram413_rightRows.map Grid.ofRows
private theorem box27686_13_gram413_right_eq : splitChild? row27686Orientation.signs box27686_13_gram413_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram413_right := by decide +kernel

private def box27686_13_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram413_left.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a852b6b265b2a3b573b3a2b792ba32b265b573827392a0b7a8b3988793ba83b783987352739740b39875a392a390a387939873a273a04140313270a9409840974087a3a983a073807375a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_13_gram414_run0 : Option (Grid 12) := box27686_13_gram414_run0Rows.map Grid.ofRows
private theorem box27686_13_gram414_run0_eq : (box27686_13_gram413_left.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a852b6b265b2a3b573b3a2b792ba32b265b573827392a0b7a8b3988793ba83b783987352739740b39875a392a390a387939873a273a04140313270a9409840974087a3a983a073807375a1a4718471a3715371437197417031)) = box27686_13_gram414_run0 := by decide +kernel

private def box27686_13_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram414_run0.bind (run row27686Orientation.signs 17 0xb753b562b732b7a8b2a852b6b265b2a3b573b3a2b792ba32b265b573827392a0b7a8))).map Grid.toRows)
private def box27686_13_gram414_run32 : Option (Grid 12) := box27686_13_gram414_run32Rows.map Grid.ofRows
private theorem box27686_13_gram414_run32_eq : (box27686_13_gram414_run0.bind (run row27686Orientation.signs 17 0xb753b562b732b7a8b2a852b6b265b2a3b573b3a2b792ba32b265b573827392a0b7a8)) = box27686_13_gram414_run32 := by decide +kernel

private theorem box27686_13_gram414_run : box27686_13_gram413_left.bind (run row27686Orientation.signs 49 0xb753b562b732b7a8b2a852b6b265b2a3b573b3a2b792ba32b265b573827392a0b7a8b3988793ba83b783987352739740b39875a392a390a387939873a273a04140313270a9409840974087a3a983a073807375a1a4718471a3715371437197417031) = box27686_13_gram414_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb753b562b732b7a8b2a852b6b265b2a3b573b3a2b792ba32b265b573827392a0b7a8b3988793ba83b783987352739740b39875a392a390a387939873a273a04140313270a9409840974087a3a983a073807375a1a4718471a3715371437197417031 box27686_13_gram414_run0_eq (box27686_13_gram414_run32_eq)

def box27686_13_gram414 : Tree 12 := .close 49 0xb753b562b732b7a8b2a852b6b265b2a3b573b3a2b792ba32b265b573827392a0b7a8b3988793ba83b783987352739740b39875a392a390a387939873a273a04140313270a9409840974087a3a983a073807375a1a4718471a3715371437197417031
private theorem box27686_13_gram414_checked : box27686_13_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram413_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram414_run (by decide +kernel)

private def box27686_13_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram413_right.bind (run row27686Orientation.signs 32 0x956296b892659562967186b996b861a592a39573a27352737692a621862196a092a032a0a9409740914061a5a67575a392a390a39873a273827381732173a6536352605287a1537132a0a9409740632075a390a3a2735273817360525371a0315031403132a0a940984087a375a3a2735273a073807387a175a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_13_gram415_run0 : Option (Grid 12) := box27686_13_gram415_run0Rows.map Grid.ofRows
private theorem box27686_13_gram415_run0_eq : (box27686_13_gram413_right.bind (run row27686Orientation.signs 32 0x956296b892659562967186b996b861a592a39573a27352737692a621862196a092a032a0a9409740914061a5a67575a392a390a39873a273827381732173a6536352605287a1537132a0a9409740632075a390a3a2735273817360525371a0315031403132a0a940984087a375a3a2735273a073807387a175a1a4718471a3715371437197417031)) = box27686_13_gram415_run0 := by decide +kernel

private def box27686_13_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram415_run0.bind (run row27686Orientation.signs 32 0x956296b892659562967186b996b861a592a39573a27352737692a621862196a092a032a0a9409740914061a5a67575a392a390a39873a273827381732173a6536352605287a15371))).map Grid.toRows)
private def box27686_13_gram415_run32 : Option (Grid 12) := box27686_13_gram415_run32Rows.map Grid.ofRows
private theorem box27686_13_gram415_run32_eq : (box27686_13_gram415_run0.bind (run row27686Orientation.signs 32 0x956296b892659562967186b996b861a592a39573a27352737692a621862196a092a032a0a9409740914061a5a67575a392a390a39873a273827381732173a6536352605287a15371)) = box27686_13_gram415_run32 := by decide +kernel

private def box27686_13_gram415_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram415_run32.bind (run row27686Orientation.signs 4 0x956296b892659562))).map Grid.toRows)
private def box27686_13_gram415_run64 : Option (Grid 12) := box27686_13_gram415_run64Rows.map Grid.ofRows
private theorem box27686_13_gram415_run64_eq : (box27686_13_gram415_run32.bind (run row27686Orientation.signs 4 0x956296b892659562)) = box27686_13_gram415_run64 := by decide +kernel

private theorem box27686_13_gram415_run : box27686_13_gram413_right.bind (run row27686Orientation.signs 68 0x956296b892659562967186b996b861a592a39573a27352737692a621862196a092a032a0a9409740914061a5a67575a392a390a39873a273827381732173a6536352605287a1537132a0a9409740632075a390a3a2735273817360525371a0315031403132a0a940984087a375a3a2735273a073807387a175a1a4718471a3715371437197417031) = box27686_13_gram415_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x956296b892659562967186b996b861a592a39573a27352737692a621862196a092a032a0a9409740914061a5a67575a392a390a39873a273827381732173a6536352605287a1537132a0a9409740632075a390a3a2735273817360525371a0315031403132a0a940984087a375a3a2735273a073807387a175a1a4718471a3715371437197417031 box27686_13_gram415_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x956296b892659562967186b996b861a592a39573a27352737692a621862196a092a032a0a9409740914061a5a67575a392a390a39873a273827381732173a6536352605287a15371 box27686_13_gram415_run32_eq (box27686_13_gram415_run64_eq))

def box27686_13_gram415 : Tree 12 := .close 68 0x956296b892659562967186b996b861a592a39573a27352737692a621862196a092a032a0a9409740914061a5a67575a392a390a39873a273827381732173a6536352605287a1537132a0a9409740632075a390a3a2735273817360525371a0315031403132a0a940984087a375a3a2735273a073807387a175a1a4718471a3715371437197417031
private theorem box27686_13_gram415_checked : box27686_13_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram413_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram415_run (by decide +kernel)

def box27686_13_gram413 : Tree 12 := .split 7 0x4031327087a375a3914343717031 1 7 (-101878972027680) box27686_13_gram414 box27686_13_gram415
private theorem box27686_13_gram413_checked : box27686_13_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram412_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram413_run box27686_13_gram413_left_eq box27686_13_gram413_right_eq box27686_13_gram414_checked box27686_13_gram415_checked

private def box27686_13_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram412_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_13_gram416_run0 : Option (Grid 12) := box27686_13_gram416_run0Rows.map Grid.ofRows
private theorem box27686_13_gram416_run0_eq : (box27686_13_gram412_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_13_gram416_run0 := by decide +kernel

private theorem box27686_13_gram416_run : box27686_13_gram412_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_13_gram416_run0 :=
  box27686_13_gram416_run0_eq

private def box27686_13_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram416_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram416_left : Option (Grid 12) := box27686_13_gram416_leftRows.map Grid.ofRows
private theorem box27686_13_gram416_left_eq : splitChild? row27686Orientation.signs box27686_13_gram416_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram416_left := by decide +kernel

private def box27686_13_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram416_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram416_right : Option (Grid 12) := box27686_13_gram416_rightRows.map Grid.ofRows
private theorem box27686_13_gram416_right_eq : splitChild? row27686Orientation.signs box27686_13_gram416_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram416_right := by decide +kernel

private def box27686_13_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram416_left.bind (run row27686Orientation.signs 32 0xb75475b3b493b753b562b732b7a8b2a8b39852b6b375b265b2a39873b5738273b3a2b792ba3292a0a9409740b7a8b398b26590a38793ba739873b5735273a0515031a9409740b7a8b39875a38793ba83b7839873907354715371a05150319740b39875a387939783987390735371974087a375a392a390a3a9839783a273a34140313270a94098408493a0738073a4718471a371437197417031))).map Grid.toRows)
private def box27686_13_gram417_run0 : Option (Grid 12) := box27686_13_gram417_run0Rows.map Grid.ofRows
private theorem box27686_13_gram417_run0_eq : (box27686_13_gram416_left.bind (run row27686Orientation.signs 32 0xb75475b3b493b753b562b732b7a8b2a8b39852b6b375b265b2a39873b5738273b3a2b792ba3292a0a9409740b7a8b398b26590a38793ba739873b5735273a0515031a9409740b7a8b39875a38793ba83b7839873907354715371a05150319740b39875a387939783987390735371974087a375a392a390a3a9839783a273a34140313270a94098408493a0738073a4718471a371437197417031)) = box27686_13_gram417_run0 := by decide +kernel

private def box27686_13_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram417_run0.bind (run row27686Orientation.signs 32 0xb75475b3b493b753b562b732b7a8b2a8b39852b6b375b265b2a39873b5738273b3a2b792ba3292a0a9409740b7a8b398b26590a38793ba739873b5735273a0515031a9409740b7a8b39875a38793ba83b7839873907354715371))).map Grid.toRows)
private def box27686_13_gram417_run32 : Option (Grid 12) := box27686_13_gram417_run32Rows.map Grid.ofRows
private theorem box27686_13_gram417_run32_eq : (box27686_13_gram417_run0.bind (run row27686Orientation.signs 32 0xb75475b3b493b753b562b732b7a8b2a8b39852b6b375b265b2a39873b5738273b3a2b792ba3292a0a9409740b7a8b398b26590a38793ba739873b5735273a0515031a9409740b7a8b39875a38793ba83b7839873907354715371)) = box27686_13_gram417_run32 := by decide +kernel

private def box27686_13_gram417_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram417_run32.bind (run row27686Orientation.signs 13 0xb75475b3b493b753b562b732b7a8b2a8b39852b6b375b265b2a3))).map Grid.toRows)
private def box27686_13_gram417_run64 : Option (Grid 12) := box27686_13_gram417_run64Rows.map Grid.ofRows
private theorem box27686_13_gram417_run64_eq : (box27686_13_gram417_run32.bind (run row27686Orientation.signs 13 0xb75475b3b493b753b562b732b7a8b2a8b39852b6b375b265b2a3)) = box27686_13_gram417_run64 := by decide +kernel

private theorem box27686_13_gram417_run : box27686_13_gram416_left.bind (run row27686Orientation.signs 77 0xb75475b3b493b753b562b732b7a8b2a8b39852b6b375b265b2a39873b5738273b3a2b792ba3292a0a9409740b7a8b398b26590a38793ba739873b5735273a0515031a9409740b7a8b39875a38793ba83b7839873907354715371a05150319740b39875a387939783987390735371974087a375a392a390a3a9839783a273a34140313270a94098408493a0738073a4718471a371437197417031) = box27686_13_gram417_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0xb75475b3b493b753b562b732b7a8b2a8b39852b6b375b265b2a39873b5738273b3a2b792ba3292a0a9409740b7a8b398b26590a38793ba739873b5735273a0515031a9409740b7a8b39875a38793ba83b7839873907354715371a05150319740b39875a387939783987390735371974087a375a392a390a3a9839783a273a34140313270a94098408493a0738073a4718471a371437197417031 box27686_13_gram417_run0_eq (run_from_eq row27686Orientation.signs 32 13 0xb75475b3b493b753b562b732b7a8b2a8b39852b6b375b265b2a39873b5738273b3a2b792ba3292a0a9409740b7a8b398b26590a38793ba739873b5735273a0515031a9409740b7a8b39875a38793ba83b7839873907354715371 box27686_13_gram417_run32_eq (box27686_13_gram417_run64_eq))

def box27686_13_gram417 : Tree 12 := .close 77 0xb75475b3b493b753b562b732b7a8b2a8b39852b6b375b265b2a39873b5738273b3a2b792ba3292a0a9409740b7a8b398b26590a38793ba739873b5735273a0515031a9409740b7a8b39875a38793ba83b7839873907354715371a05150319740b39875a387939783987390735371974087a375a392a390a3a9839783a273a34140313270a94098408493a0738073a4718471a371437197417031
private theorem box27686_13_gram417_checked : box27686_13_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram416_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram417_run (by decide +kernel)

private def box27686_13_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram416_right.bind (run row27686Orientation.signs 32 0x9765975476a3a6939673a95397537692637297629562769196715471974096b861a590a37692a651a621862186b996b861a59671a651a621862161a5a67575a392a382735273769282a196715371a62192a0a9409740914061a592a390a3217376a2a0515031a62132a0a94061a5a67575a390a398739573a2732173a65363525371a051503132a0a94097406320a2735273605232a075a390a3a27352735371a051503132a0a94087a375a381a390a3a273a0735371a34140313270a940984097a375a38493a983a07380739143a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_13_gram418_run0 : Option (Grid 12) := box27686_13_gram418_run0Rows.map Grid.ofRows
private theorem box27686_13_gram418_run0_eq : (box27686_13_gram416_right.bind (run row27686Orientation.signs 32 0x9765975476a3a6939673a95397537692637297629562769196715471974096b861a590a37692a651a621862186b996b861a59671a651a621862161a5a67575a392a382735273769282a196715371a62192a0a9409740914061a592a390a3217376a2a0515031a62132a0a94061a5a67575a390a398739573a2732173a65363525371a051503132a0a94097406320a2735273605232a075a390a3a27352735371a051503132a0a94087a375a381a390a3a273a0735371a34140313270a940984097a375a38493a983a07380739143a4718471a3716371537143717031)) = box27686_13_gram418_run0 := by decide +kernel

private def box27686_13_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram418_run0.bind (run row27686Orientation.signs 32 0x9765975476a3a6939673a95397537692637297629562769196715471974096b861a590a37692a651a621862186b996b861a59671a651a621862161a5a67575a392a382735273769282a196715371a62192a0a9409740914061a592a390a3217376a2a0515031a62132a0a94061a5a67575a390a398739573a2732173a65363525371a051503132a0a94097406320a2735273605232a075a390a3a273))).map Grid.toRows)
private def box27686_13_gram418_run32 : Option (Grid 12) := box27686_13_gram418_run32Rows.map Grid.ofRows
private theorem box27686_13_gram418_run32_eq : (box27686_13_gram418_run0.bind (run row27686Orientation.signs 32 0x9765975476a3a6939673a95397537692637297629562769196715471974096b861a590a37692a651a621862186b996b861a59671a651a621862161a5a67575a392a382735273769282a196715371a62192a0a9409740914061a592a390a3217376a2a0515031a62132a0a94061a5a67575a390a398739573a2732173a65363525371a051503132a0a94097406320a2735273605232a075a390a3a273)) = box27686_13_gram418_run32 := by decide +kernel

private def box27686_13_gram418_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram418_run32.bind (run row27686Orientation.signs 32 0x9765975476a3a6939673a95397537692637297629562769196715471974096b861a590a37692a651a621862186b996b861a59671a651a621862161a5a67575a392a382735273769282a196715371a62192a0a9409740914061a592a3))).map Grid.toRows)
private def box27686_13_gram418_run64 : Option (Grid 12) := box27686_13_gram418_run64Rows.map Grid.ofRows
private theorem box27686_13_gram418_run64_eq : (box27686_13_gram418_run32.bind (run row27686Orientation.signs 32 0x9765975476a3a6939673a95397537692637297629562769196715471974096b861a590a37692a651a621862186b996b861a59671a651a621862161a5a67575a392a382735273769282a196715371a62192a0a9409740914061a592a3)) = box27686_13_gram418_run64 := by decide +kernel

private def box27686_13_gram418_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram418_run64.bind (run row27686Orientation.signs 14 0x9765975476a3a6939673a95397537692637297629562769196715471))).map Grid.toRows)
private def box27686_13_gram418_run96 : Option (Grid 12) := box27686_13_gram418_run96Rows.map Grid.ofRows
private theorem box27686_13_gram418_run96_eq : (box27686_13_gram418_run64.bind (run row27686Orientation.signs 14 0x9765975476a3a6939673a95397537692637297629562769196715471)) = box27686_13_gram418_run96 := by decide +kernel

private theorem box27686_13_gram418_run : box27686_13_gram416_right.bind (run row27686Orientation.signs 110 0x9765975476a3a6939673a95397537692637297629562769196715471974096b861a590a37692a651a621862186b996b861a59671a651a621862161a5a67575a392a382735273769282a196715371a62192a0a9409740914061a592a390a3217376a2a0515031a62132a0a94061a5a67575a390a398739573a2732173a65363525371a051503132a0a94097406320a2735273605232a075a390a3a27352735371a051503132a0a94087a375a381a390a3a273a0735371a34140313270a940984097a375a38493a983a07380739143a4718471a3716371537143717031) = box27686_13_gram418_run96 :=
  run_from_eq row27686Orientation.signs 32 78 0x9765975476a3a6939673a95397537692637297629562769196715471974096b861a590a37692a651a621862186b996b861a59671a651a621862161a5a67575a392a382735273769282a196715371a62192a0a9409740914061a592a390a3217376a2a0515031a62132a0a94061a5a67575a390a398739573a2732173a65363525371a051503132a0a94097406320a2735273605232a075a390a3a27352735371a051503132a0a94087a375a381a390a3a273a0735371a34140313270a940984097a375a38493a983a07380739143a4718471a3716371537143717031 box27686_13_gram418_run0_eq (run_from_eq row27686Orientation.signs 32 46 0x9765975476a3a6939673a95397537692637297629562769196715471974096b861a590a37692a651a621862186b996b861a59671a651a621862161a5a67575a392a382735273769282a196715371a62192a0a9409740914061a592a390a3217376a2a0515031a62132a0a94061a5a67575a390a398739573a2732173a65363525371a051503132a0a94097406320a2735273605232a075a390a3a273 box27686_13_gram418_run32_eq (run_from_eq row27686Orientation.signs 32 14 0x9765975476a3a6939673a95397537692637297629562769196715471974096b861a590a37692a651a621862186b996b861a59671a651a621862161a5a67575a392a382735273769282a196715371a62192a0a9409740914061a592a3 box27686_13_gram418_run64_eq (box27686_13_gram418_run96_eq)))

def box27686_13_gram418 : Tree 12 := .close 110 0x9765975476a3a6939673a95397537692637297629562769196715471974096b861a590a37692a651a621862186b996b861a59671a651a621862161a5a67575a392a382735273769282a196715371a62192a0a9409740914061a592a390a3217376a2a0515031a62132a0a94061a5a67575a390a398739573a2732173a65363525371a051503132a0a94097406320a2735273605232a075a390a3a27352735371a051503132a0a94087a375a381a390a3a273a0735371a34140313270a940984097a375a38493a983a07380739143a4718471a3716371537143717031
private theorem box27686_13_gram418_checked : box27686_13_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram416_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram418_run (by decide +kernel)

def box27686_13_gram416 : Tree 12 := .split 1 0x87a3 1 7 (-101878972027680) box27686_13_gram417 box27686_13_gram418
private theorem box27686_13_gram416_checked : box27686_13_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram412_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram416_run box27686_13_gram416_left_eq box27686_13_gram416_right_eq box27686_13_gram417_checked box27686_13_gram418_checked

def box27686_13_gram412 : Tree 12 := .split 8 0x98a3a341a94084a787a387a1a471a051 3 7 (2716152159483) box27686_13_gram413 box27686_13_gram416
private theorem box27686_13_gram412_checked : box27686_13_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram411_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram412_run box27686_13_gram412_left_eq box27686_13_gram412_right_eq box27686_13_gram413_checked box27686_13_gram416_checked

private def box27686_13_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram411_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_13_gram419_run0 : Option (Grid 12) := box27686_13_gram419_run0Rows.map Grid.ofRows
private theorem box27686_13_gram419_run0_eq : (box27686_13_gram411_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_13_gram419_run0 := by decide +kernel

private theorem box27686_13_gram419_run : box27686_13_gram411_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_13_gram419_run0 :=
  box27686_13_gram419_run0_eq

def box27686_13_gram419 : Tree 12 := .close 1 0xa031
private theorem box27686_13_gram419_checked : box27686_13_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram411_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram419_run (by decide +kernel)

def box27686_13_gram411 : Tree 12 := .split 2 0x50415471 1 10 (177341945049397) box27686_13_gram412 box27686_13_gram419
private theorem box27686_13_gram411_checked : box27686_13_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram410_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram411_run box27686_13_gram411_left_eq box27686_13_gram411_right_eq box27686_13_gram412_checked box27686_13_gram419_checked

private def box27686_13_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram410_right.bind (run row27686Orientation.signs 32 0xa27332a0a94098406320605287a175a381a380a350a3a27352738471a341a03132a0a273a173a073807332a084a787a375a3a27387a1a471a341a031503140313270a173a073a471a371537143717031))).map Grid.toRows)
private def box27686_13_gram420_run0 : Option (Grid 12) := box27686_13_gram420_run0Rows.map Grid.ofRows
private theorem box27686_13_gram420_run0_eq : (box27686_13_gram410_right.bind (run row27686Orientation.signs 32 0xa27332a0a94098406320605287a175a381a380a350a3a27352738471a341a03132a0a273a173a073807332a084a787a375a3a27387a1a471a341a031503140313270a173a073a471a371537143717031)) = box27686_13_gram420_run0 := by decide +kernel

private def box27686_13_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram420_run0.bind (run row27686Orientation.signs 8 0xa27332a0a94098406320605287a175a3))).map Grid.toRows)
private def box27686_13_gram420_run32 : Option (Grid 12) := box27686_13_gram420_run32Rows.map Grid.ofRows
private theorem box27686_13_gram420_run32_eq : (box27686_13_gram420_run0.bind (run row27686Orientation.signs 8 0xa27332a0a94098406320605287a175a3)) = box27686_13_gram420_run32 := by decide +kernel

private theorem box27686_13_gram420_run : box27686_13_gram410_right.bind (run row27686Orientation.signs 40 0xa27332a0a94098406320605287a175a381a380a350a3a27352738471a341a03132a0a273a173a073807332a084a787a375a3a27387a1a471a341a031503140313270a173a073a471a371537143717031) = box27686_13_gram420_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa27332a0a94098406320605287a175a381a380a350a3a27352738471a341a03132a0a273a173a073807332a084a787a375a3a27387a1a471a341a031503140313270a173a073a471a371537143717031 box27686_13_gram420_run0_eq (box27686_13_gram420_run32_eq)

private def box27686_13_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram420_run32 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram420_left : Option (Grid 12) := box27686_13_gram420_leftRows.map Grid.ofRows
private theorem box27686_13_gram420_left_eq : splitChild? row27686Orientation.signs box27686_13_gram420_run32 0 0 3 7 (2716152159483) false = box27686_13_gram420_left := by decide +kernel

private def box27686_13_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram420_run32 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram420_right : Option (Grid 12) := box27686_13_gram420_rightRows.map Grid.ofRows
private theorem box27686_13_gram420_right_eq : splitChild? row27686Orientation.signs box27686_13_gram420_run32 0 0 3 7 (2716152159483) true = box27686_13_gram420_right := by decide +kernel

private def box27686_13_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram420_left.bind (run row27686Orientation.signs 32 0x975454939753956296525471537196a092a0a940954096b875a392a390a350a3a27352739562a47154715371a341a03150314031862192a032a0a940984081a761a5a67587a375a392a371a321a390a380a38493a27382735273a1732173a0738073a6536352605287a1a4718471a37153714371a03170315031403132a0a940984081a787a375a371a390a38493a2735273a173a0738073a37153714371703132a0))).map Grid.toRows)
private def box27686_13_gram421_run0 : Option (Grid 12) := box27686_13_gram421_run0Rows.map Grid.ofRows
private theorem box27686_13_gram421_run0_eq : (box27686_13_gram420_left.bind (run row27686Orientation.signs 32 0x975454939753956296525471537196a092a0a940954096b875a392a390a350a3a27352739562a47154715371a341a03150314031862192a032a0a940984081a761a5a67587a375a392a371a321a390a380a38493a27382735273a1732173a0738073a6536352605287a1a4718471a37153714371a03170315031403132a0a940984081a787a375a371a390a38493a2735273a173a0738073a37153714371703132a0)) = box27686_13_gram421_run0 := by decide +kernel

private def box27686_13_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram421_run0.bind (run row27686Orientation.signs 32 0x975454939753956296525471537196a092a0a940954096b875a392a390a350a3a27352739562a47154715371a341a03150314031862192a032a0a940984081a761a5a67587a375a392a371a321a390a380a38493a27382735273a1732173a0738073))).map Grid.toRows)
private def box27686_13_gram421_run32 : Option (Grid 12) := box27686_13_gram421_run32Rows.map Grid.ofRows
private theorem box27686_13_gram421_run32_eq : (box27686_13_gram421_run0.bind (run row27686Orientation.signs 32 0x975454939753956296525471537196a092a0a940954096b875a392a390a350a3a27352739562a47154715371a341a03150314031862192a032a0a940984081a761a5a67587a375a392a371a321a390a380a38493a27382735273a1732173a0738073)) = box27686_13_gram421_run32 := by decide +kernel

private def box27686_13_gram421_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram421_run32.bind (run row27686Orientation.signs 17 0x975454939753956296525471537196a092a0a940954096b875a392a390a350a3a273))).map Grid.toRows)
private def box27686_13_gram421_run64 : Option (Grid 12) := box27686_13_gram421_run64Rows.map Grid.ofRows
private theorem box27686_13_gram421_run64_eq : (box27686_13_gram421_run32.bind (run row27686Orientation.signs 17 0x975454939753956296525471537196a092a0a940954096b875a392a390a350a3a273)) = box27686_13_gram421_run64 := by decide +kernel

private theorem box27686_13_gram421_run : box27686_13_gram420_left.bind (run row27686Orientation.signs 81 0x975454939753956296525471537196a092a0a940954096b875a392a390a350a3a27352739562a47154715371a341a03150314031862192a032a0a940984081a761a5a67587a375a392a371a321a390a380a38493a27382735273a1732173a0738073a6536352605287a1a4718471a37153714371a03170315031403132a0a940984081a787a375a371a390a38493a2735273a173a0738073a37153714371703132a0) = box27686_13_gram421_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x975454939753956296525471537196a092a0a940954096b875a392a390a350a3a27352739562a47154715371a341a03150314031862192a032a0a940984081a761a5a67587a375a392a371a321a390a380a38493a27382735273a1732173a0738073a6536352605287a1a4718471a37153714371a03170315031403132a0a940984081a787a375a371a390a38493a2735273a173a0738073a37153714371703132a0 box27686_13_gram421_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x975454939753956296525471537196a092a0a940954096b875a392a390a350a3a27352739562a47154715371a341a03150314031862192a032a0a940984081a761a5a67587a375a392a371a321a390a380a38493a27382735273a1732173a0738073 box27686_13_gram421_run32_eq (box27686_13_gram421_run64_eq))

def box27686_13_gram421 : Tree 12 := .close 81 0x975454939753956296525471537196a092a0a940954096b875a392a390a350a3a27352739562a47154715371a341a03150314031862192a032a0a940984081a761a5a67587a375a392a371a321a390a380a38493a27382735273a1732173a0738073a6536352605287a1a4718471a37153714371a03170315031403132a0a940984081a787a375a371a390a38493a2735273a173a0738073a37153714371703132a0
private theorem box27686_13_gram421_checked : box27686_13_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram420_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram421_run (by decide +kernel)

private def box27686_13_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram420_right.bind (run row27686Orientation.signs 32 0xa0314031862132a0a940984043a761a581a321a390a3a27382735273a6536352605282a132a0a940a67587a375a3a27352732173a341a031403132a043a775a38493a273a471a34132a0a273a173a0737031))).map Grid.toRows)
private def box27686_13_gram422_run0 : Option (Grid 12) := box27686_13_gram422_run0Rows.map Grid.ofRows
private theorem box27686_13_gram422_run0_eq : (box27686_13_gram420_right.bind (run row27686Orientation.signs 32 0xa0314031862132a0a940984043a761a581a321a390a3a27382735273a6536352605282a132a0a940a67587a375a3a27352732173a341a031403132a043a775a38493a273a471a34132a0a273a173a0737031)) = box27686_13_gram422_run0 := by decide +kernel

private def box27686_13_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram422_run0.bind (run row27686Orientation.signs 9 0xa0314031862132a0a940984043a761a581a3))).map Grid.toRows)
private def box27686_13_gram422_run32 : Option (Grid 12) := box27686_13_gram422_run32Rows.map Grid.ofRows
private theorem box27686_13_gram422_run32_eq : (box27686_13_gram422_run0.bind (run row27686Orientation.signs 9 0xa0314031862132a0a940984043a761a581a3)) = box27686_13_gram422_run32 := by decide +kernel

private theorem box27686_13_gram422_run : box27686_13_gram420_right.bind (run row27686Orientation.signs 41 0xa0314031862132a0a940984043a761a581a321a390a3a27382735273a6536352605282a132a0a940a67587a375a3a27352732173a341a031403132a043a775a38493a273a471a34132a0a273a173a0737031) = box27686_13_gram422_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa0314031862132a0a940984043a761a581a321a390a3a27382735273a6536352605282a132a0a940a67587a375a3a27352732173a341a031403132a043a775a38493a273a471a34132a0a273a173a0737031 box27686_13_gram422_run0_eq (box27686_13_gram422_run32_eq)

private def box27686_13_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram422_run32 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram422_left : Option (Grid 12) := box27686_13_gram422_leftRows.map Grid.ofRows
private theorem box27686_13_gram422_left_eq : splitChild? row27686Orientation.signs box27686_13_gram422_run32 0 0 1 7 (-78657869258932) false = box27686_13_gram422_left := by decide +kernel

private def box27686_13_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram422_run32 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram422_right : Option (Grid 12) := box27686_13_gram422_rightRows.map Grid.ofRows
private theorem box27686_13_gram422_right_eq : splitChild? row27686Orientation.signs box27686_13_gram422_run32 0 0 1 7 (-78657869258932) true = box27686_13_gram422_right := by decide +kernel

private def box27686_13_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram422_left.bind (run row27686Orientation.signs 32 0x9265957452739753956296525471537196a092a032a0a940954096b8a67575a392a390a3a273527395626052a47154715371a34150314031862192a032a0a940984043a761a5a67575a392a390a380a38493a2735273a17381732173a0738073a6536352a4718471a371537143717031))).map Grid.toRows)
private def box27686_13_gram423_run0 : Option (Grid 12) := box27686_13_gram423_run0Rows.map Grid.ofRows
private theorem box27686_13_gram423_run0_eq : (box27686_13_gram422_left.bind (run row27686Orientation.signs 32 0x9265957452739753956296525471537196a092a032a0a940954096b8a67575a392a390a3a273527395626052a47154715371a34150314031862192a032a0a940984043a761a5a67575a392a390a380a38493a2735273a17381732173a0738073a6536352a4718471a371537143717031)) = box27686_13_gram423_run0 := by decide +kernel

private def box27686_13_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram423_run0.bind (run row27686Orientation.signs 24 0x9265957452739753956296525471537196a092a032a0a940954096b8a67575a392a390a3a273527395626052a4715471))).map Grid.toRows)
private def box27686_13_gram423_run32 : Option (Grid 12) := box27686_13_gram423_run32Rows.map Grid.ofRows
private theorem box27686_13_gram423_run32_eq : (box27686_13_gram423_run0.bind (run row27686Orientation.signs 24 0x9265957452739753956296525471537196a092a032a0a940954096b8a67575a392a390a3a273527395626052a4715471)) = box27686_13_gram423_run32 := by decide +kernel

private theorem box27686_13_gram423_run : box27686_13_gram422_left.bind (run row27686Orientation.signs 56 0x9265957452739753956296525471537196a092a032a0a940954096b8a67575a392a390a3a273527395626052a47154715371a34150314031862192a032a0a940984043a761a5a67575a392a390a380a38493a2735273a17381732173a0738073a6536352a4718471a371537143717031) = box27686_13_gram423_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x9265957452739753956296525471537196a092a032a0a940954096b8a67575a392a390a3a273527395626052a47154715371a34150314031862192a032a0a940984043a761a5a67575a392a390a380a38493a2735273a17381732173a0738073a6536352a4718471a371537143717031 box27686_13_gram423_run0_eq (box27686_13_gram423_run32_eq)

def box27686_13_gram423 : Tree 12 := .close 56 0x9265957452739753956296525471537196a092a032a0a940954096b8a67575a392a390a3a273527395626052a47154715371a34150314031862192a032a0a940984043a761a5a67575a392a390a380a38493a2735273a17381732173a0738073a6536352a4718471a371537143717031
private theorem box27686_13_gram423_checked : box27686_13_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram422_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram423_run (by decide +kernel)

private def box27686_13_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram422_right.bind (run row27686Orientation.signs 32 0x6190914060a996b898b696a561a5a67575a390a3a69395439143956263526052763254715371a03150314031862196a092a032a0a940984063b843a781a761a5a675b375b79497a387a375a352a321a390a380a38493b783a2735273a1732173a0738073a653635287a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_13_gram424_run0 : Option (Grid 12) := box27686_13_gram424_run0Rows.map Grid.ofRows
private theorem box27686_13_gram424_run0_eq : (box27686_13_gram422_right.bind (run row27686Orientation.signs 32 0x6190914060a996b898b696a561a5a67575a390a3a69395439143956263526052763254715371a03150314031862196a092a032a0a940984063b843a781a761a5a675b375b79497a387a375a352a321a390a380a38493b783a2735273a1732173a0738073a653635287a1a4718471a371537143717031)) = box27686_13_gram424_run0 := by decide +kernel

private def box27686_13_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram424_run0.bind (run row27686Orientation.signs 27 0x6190914060a996b898b696a561a5a67575a390a3a69395439143956263526052763254715371a03150314031862196a092a032a0a940))).map Grid.toRows)
private def box27686_13_gram424_run32 : Option (Grid 12) := box27686_13_gram424_run32Rows.map Grid.ofRows
private theorem box27686_13_gram424_run32_eq : (box27686_13_gram424_run0.bind (run row27686Orientation.signs 27 0x6190914060a996b898b696a561a5a67575a390a3a69395439143956263526052763254715371a03150314031862196a092a032a0a940)) = box27686_13_gram424_run32 := by decide +kernel

private theorem box27686_13_gram424_run : box27686_13_gram422_right.bind (run row27686Orientation.signs 59 0x6190914060a996b898b696a561a5a67575a390a3a69395439143956263526052763254715371a03150314031862196a092a032a0a940984063b843a781a761a5a675b375b79497a387a375a352a321a390a380a38493b783a2735273a1732173a0738073a653635287a1a4718471a371537143717031) = box27686_13_gram424_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x6190914060a996b898b696a561a5a67575a390a3a69395439143956263526052763254715371a03150314031862196a092a032a0a940984063b843a781a761a5a675b375b79497a387a375a352a321a390a380a38493b783a2735273a1732173a0738073a653635287a1a4718471a371537143717031 box27686_13_gram424_run0_eq (box27686_13_gram424_run32_eq)

def box27686_13_gram424 : Tree 12 := .close 59 0x6190914060a996b898b696a561a5a67575a390a3a69395439143956263526052763254715371a03150314031862196a092a032a0a940984063b843a781a761a5a675b375b79497a387a375a352a321a390a380a38493b783a2735273a1732173a0738073a653635287a1a4718471a371537143717031
private theorem box27686_13_gram424_checked : box27686_13_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram422_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram424_run (by decide +kernel)

def box27686_13_gram422 : Tree 12 := .split 41 0xa0314031862132a0a940984043a761a581a321a390a3a27382735273a6536352605282a132a0a940a67587a375a3a27352732173a341a031403132a043a775a38493a273a471a34132a0a273a173a0737031 1 7 (-78657869258932) box27686_13_gram423 box27686_13_gram424
private theorem box27686_13_gram422_checked : box27686_13_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram420_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram422_run box27686_13_gram422_left_eq box27686_13_gram422_right_eq box27686_13_gram423_checked box27686_13_gram424_checked

def box27686_13_gram420 : Tree 12 := .split 40 0xa27332a0a94098406320605287a175a381a380a350a3a27352738471a341a03132a0a273a173a073807332a084a787a375a3a27387a1a471a341a031503140313270a173a073a471a371537143717031 3 7 (2716152159483) box27686_13_gram421 box27686_13_gram422
private theorem box27686_13_gram420_checked : box27686_13_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram420_run box27686_13_gram420_left_eq box27686_13_gram420_right_eq box27686_13_gram421_checked box27686_13_gram422_checked

def box27686_13_gram410 : Tree 12 := .split 5 0x9541a931923043a775a3 1 7 (-90268420643306) box27686_13_gram411 box27686_13_gram420
theorem box27686_13_gram410_checked : box27686_13_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram400_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram410_run box27686_13_gram410_left_eq box27686_13_gram410_right_eq box27686_13_gram411_checked box27686_13_gram420_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
