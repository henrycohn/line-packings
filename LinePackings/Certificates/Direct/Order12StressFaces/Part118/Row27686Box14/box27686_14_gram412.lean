module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram298_right.bind (run row27686Orientation.signs 4 0x954154a1a471a351))).map Grid.toRows)
private def box27686_14_gram412_run0 : Option (Grid 12) := box27686_14_gram412_run0Rows.map Grid.ofRows
private theorem box27686_14_gram412_run0_eq : (box27686_14_gram298_right.bind (run row27686Orientation.signs 4 0x954154a1a471a351)) = box27686_14_gram412_run0 := by decide +kernel

private theorem box27686_14_gram412_run : box27686_14_gram298_right.bind (run row27686Orientation.signs 4 0x954154a1a471a351) = box27686_14_gram412_run0 :=
  box27686_14_gram412_run0_eq

private def box27686_14_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram412_run0 0 0 3 7 (-8825760515265) false).map Grid.toRows)
private def box27686_14_gram412_left : Option (Grid 12) := box27686_14_gram412_leftRows.map Grid.ofRows
private theorem box27686_14_gram412_left_eq : splitChild? row27686Orientation.signs box27686_14_gram412_run0 0 0 3 7 (-8825760515265) false = box27686_14_gram412_left := by decide +kernel

private def box27686_14_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram412_run0 0 0 3 7 (-8825760515265) true).map Grid.toRows)
private def box27686_14_gram412_right : Option (Grid 12) := box27686_14_gram412_rightRows.map Grid.ofRows
private theorem box27686_14_gram412_right_eq : splitChild? row27686Orientation.signs box27686_14_gram412_run0 0 0 3 7 (-8825760515265) true = box27686_14_gram412_right := by decide +kernel

private def box27686_14_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram412_left.bind (run row27686Orientation.signs 11 0x3270981080a391434371a03170319230437575a371a3))).map Grid.toRows)
private def box27686_14_gram413_run0 : Option (Grid 12) := box27686_14_gram413_run0Rows.map Grid.ofRows
private theorem box27686_14_gram413_run0_eq : (box27686_14_gram412_left.bind (run row27686Orientation.signs 11 0x3270981080a391434371a03170319230437575a371a3)) = box27686_14_gram413_run0 := by decide +kernel

private theorem box27686_14_gram413_run : box27686_14_gram412_left.bind (run row27686Orientation.signs 11 0x3270981080a391434371a03170319230437575a371a3) = box27686_14_gram413_run0 :=
  box27686_14_gram413_run0_eq

private def box27686_14_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram413_run0 0 0 1 10 (175317382503712) false).map Grid.toRows)
private def box27686_14_gram413_left : Option (Grid 12) := box27686_14_gram413_leftRows.map Grid.ofRows
private theorem box27686_14_gram413_left_eq : splitChild? row27686Orientation.signs box27686_14_gram413_run0 0 0 1 10 (175317382503712) false = box27686_14_gram413_left := by decide +kernel

private def box27686_14_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram413_run0 0 0 1 10 (175317382503712) true).map Grid.toRows)
private def box27686_14_gram413_right : Option (Grid 12) := box27686_14_gram413_rightRows.map Grid.ofRows
private theorem box27686_14_gram413_right_eq : splitChild? row27686Orientation.signs box27686_14_gram413_run0 0 0 1 10 (175317382503712) true = box27686_14_gram413_right := by decide +kernel

private def box27686_14_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram413_left.bind (run row27686Orientation.signs 15 0x984080a384938471a031984087a384938471a34184a787a3807387a1a471))).map Grid.toRows)
private def box27686_14_gram414_run0 : Option (Grid 12) := box27686_14_gram414_run0Rows.map Grid.ofRows
private theorem box27686_14_gram414_run0_eq : (box27686_14_gram413_left.bind (run row27686Orientation.signs 15 0x984080a384938471a031984087a384938471a34184a787a3807387a1a471)) = box27686_14_gram414_run0 := by decide +kernel

private theorem box27686_14_gram414_run : box27686_14_gram413_left.bind (run row27686Orientation.signs 15 0x984080a384938471a031984087a384938471a34184a787a3807387a1a471) = box27686_14_gram414_run0 :=
  box27686_14_gram414_run0_eq

private def box27686_14_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram414_run0 0 0 1 7 (-99938559272326) false).map Grid.toRows)
private def box27686_14_gram414_left : Option (Grid 12) := box27686_14_gram414_leftRows.map Grid.ofRows
private theorem box27686_14_gram414_left_eq : splitChild? row27686Orientation.signs box27686_14_gram414_run0 0 0 1 7 (-99938559272326) false = box27686_14_gram414_left := by decide +kernel

private def box27686_14_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram414_run0 0 0 1 7 (-99938559272326) true).map Grid.toRows)
private def box27686_14_gram414_right : Option (Grid 12) := box27686_14_gram414_rightRows.map Grid.ofRows
private theorem box27686_14_gram414_right_eq : splitChild? row27686Orientation.signs box27686_14_gram414_run0 0 0 1 7 (-99938559272326) true = box27686_14_gram414_right := by decide +kernel

private def box27686_14_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram414_left.bind (run row27686Orientation.signs 9 0x974087a3a3414031a4714371974173417031))).map Grid.toRows)
private def box27686_14_gram415_run0 : Option (Grid 12) := box27686_14_gram415_run0Rows.map Grid.ofRows
private theorem box27686_14_gram415_run0_eq : (box27686_14_gram414_left.bind (run row27686Orientation.signs 9 0x974087a3a3414031a4714371974173417031)) = box27686_14_gram415_run0 := by decide +kernel

private theorem box27686_14_gram415_run : box27686_14_gram414_left.bind (run row27686Orientation.signs 9 0x974087a3a3414031a4714371974173417031) = box27686_14_gram415_run0 :=
  box27686_14_gram415_run0_eq

private def box27686_14_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram415_run0 0 0 3 7 (-20652702680047) false).map Grid.toRows)
private def box27686_14_gram415_left : Option (Grid 12) := box27686_14_gram415_leftRows.map Grid.ofRows
private theorem box27686_14_gram415_left_eq : splitChild? row27686Orientation.signs box27686_14_gram415_run0 0 0 3 7 (-20652702680047) false = box27686_14_gram415_left := by decide +kernel

private def box27686_14_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram415_run0 0 0 3 7 (-20652702680047) true).map Grid.toRows)
private def box27686_14_gram415_right : Option (Grid 12) := box27686_14_gram415_rightRows.map Grid.ofRows
private theorem box27686_14_gram415_right_eq : splitChild? row27686Orientation.signs box27686_14_gram415_run0 0 0 3 7 (-20652702680047) true = box27686_14_gram415_right := by decide +kernel

private def box27686_14_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram415_left.bind (run row27686Orientation.signs 26 0x52b6b2a3b573a2735273b78132a0b39881a7b7948793b19397839873a273327097409140b3a887a375a3a0739143a37153717031))).map Grid.toRows)
private def box27686_14_gram416_run0 : Option (Grid 12) := box27686_14_gram416_run0Rows.map Grid.ofRows
private theorem box27686_14_gram416_run0_eq : (box27686_14_gram415_left.bind (run row27686Orientation.signs 26 0x52b6b2a3b573a2735273b78132a0b39881a7b7948793b19397839873a273327097409140b3a887a375a3a0739143a37153717031)) = box27686_14_gram416_run0 := by decide +kernel

private theorem box27686_14_gram416_run : box27686_14_gram415_left.bind (run row27686Orientation.signs 26 0x52b6b2a3b573a2735273b78132a0b39881a7b7948793b19397839873a273327097409140b3a887a375a3a0739143a37153717031) = box27686_14_gram416_run0 :=
  box27686_14_gram416_run0_eq

def box27686_14_gram416 : Tree 12 := .close 26 0x52b6b2a3b573a2735273b78132a0b39881a7b7948793b19397839873a273327097409140b3a887a375a3a0739143a37153717031
private theorem box27686_14_gram416_checked : box27686_14_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram415_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram416_run (by decide +kernel)

private def box27686_14_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram415_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173327097409140b39887a375a387939873a37153717031))).map Grid.toRows)
private def box27686_14_gram417_run0 : Option (Grid 12) := box27686_14_gram417_run0Rows.map Grid.ofRows
private theorem box27686_14_gram417_run0_eq : (box27686_14_gram415_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173327097409140b39887a375a387939873a37153717031)) = box27686_14_gram417_run0 := by decide +kernel

private def box27686_14_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram417_run0.bind (run row27686Orientation.signs 2 0xb753b562))).map Grid.toRows)
private def box27686_14_gram417_run32 : Option (Grid 12) := box27686_14_gram417_run32Rows.map Grid.ofRows
private theorem box27686_14_gram417_run32_eq : (box27686_14_gram417_run0.bind (run row27686Orientation.signs 2 0xb753b562)) = box27686_14_gram417_run32 := by decide +kernel

private theorem box27686_14_gram417_run : box27686_14_gram415_right.bind (run row27686Orientation.signs 34 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173327097409140b39887a375a387939873a37153717031) = box27686_14_gram417_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173327097409140b39887a375a387939873a37153717031 box27686_14_gram417_run0_eq (box27686_14_gram417_run32_eq)

def box27686_14_gram417 : Tree 12 := .close 34 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173327097409140b39887a375a387939873a37153717031
private theorem box27686_14_gram417_checked : box27686_14_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram415_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram417_run (by decide +kernel)

def box27686_14_gram415 : Tree 12 := .split 9 0x974087a3a3414031a4714371974173417031 3 7 (-20652702680047) box27686_14_gram416 box27686_14_gram417
private theorem box27686_14_gram415_checked : box27686_14_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram414_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram415_run box27686_14_gram415_left_eq box27686_14_gram415_right_eq box27686_14_gram416_checked box27686_14_gram417_checked

private def box27686_14_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram414_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b696a561a59562a69086b996b8862196a086b996b861a5a675a653635260527632862196a092a032a0a940914086b961a5a67592a321a3a273827352732173a65363526052763296a032a0a67590a3a2735273a65363526052763232a0a94090a3a2735273635232a0a9409840632090a380a350a39573a27352738073605287a18471a03132a0a940974097a387a381a390a3a2735273a073a371a03170315031403132a0a9408493a983a273a073914375a173a1a471a371537143717031))).map Grid.toRows)
private def box27686_14_gram418_run0 : Option (Grid 12) := box27686_14_gram418_run0Rows.map Grid.ofRows
private theorem box27686_14_gram418_run0_eq : (box27686_14_gram414_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b696a561a59562a69086b996b8862196a086b996b861a5a675a653635260527632862196a092a032a0a940914086b961a5a67592a321a3a273827352732173a65363526052763296a032a0a67590a3a2735273a65363526052763232a0a94090a3a2735273635232a0a9409840632090a380a350a39573a27352738073605287a18471a03132a0a940974097a387a381a390a3a2735273a073a371a03170315031403132a0a9408493a983a273a073914375a173a1a471a371537143717031)) = box27686_14_gram418_run0 := by decide +kernel

private def box27686_14_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram418_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b696a561a59562a69086b996b8862196a086b996b861a5a675a653635260527632862196a092a032a0a940914086b961a5a67592a321a3a273827352732173a65363526052763296a032a0a67590a3a2735273a65363526052763232a0a94090a3a2735273635232a0a9409840632090a380a350a39573a273527380736052))).map Grid.toRows)
private def box27686_14_gram418_run32 : Option (Grid 12) := box27686_14_gram418_run32Rows.map Grid.ofRows
private theorem box27686_14_gram418_run32_eq : (box27686_14_gram418_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b696a561a59562a69086b996b8862196a086b996b861a5a675a653635260527632862196a092a032a0a940914086b961a5a67592a321a3a273827352732173a65363526052763296a032a0a67590a3a2735273a65363526052763232a0a94090a3a2735273635232a0a9409840632090a380a350a39573a273527380736052)) = box27686_14_gram418_run32 := by decide +kernel

private def box27686_14_gram418_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram418_run32.bind (run row27686Orientation.signs 32 0x8691862186b996b898b696a561a59562a69086b996b8862196a086b996b861a5a675a653635260527632862196a092a032a0a940914086b961a5a67592a321a3a273827352732173))).map Grid.toRows)
private def box27686_14_gram418_run64 : Option (Grid 12) := box27686_14_gram418_run64Rows.map Grid.ofRows
private theorem box27686_14_gram418_run64_eq : (box27686_14_gram418_run32.bind (run row27686Orientation.signs 32 0x8691862186b996b898b696a561a59562a69086b996b8862196a086b996b861a5a675a653635260527632862196a092a032a0a940914086b961a5a67592a321a3a273827352732173)) = box27686_14_gram418_run64 := by decide +kernel

private def box27686_14_gram418_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram418_run64.bind (run row27686Orientation.signs 4 0x8691862186b996b8))).map Grid.toRows)
private def box27686_14_gram418_run96 : Option (Grid 12) := box27686_14_gram418_run96Rows.map Grid.ofRows
private theorem box27686_14_gram418_run96_eq : (box27686_14_gram418_run64.bind (run row27686Orientation.signs 4 0x8691862186b996b8)) = box27686_14_gram418_run96 := by decide +kernel

private theorem box27686_14_gram418_run : box27686_14_gram414_right.bind (run row27686Orientation.signs 100 0x8691862186b996b898b696a561a59562a69086b996b8862196a086b996b861a5a675a653635260527632862196a092a032a0a940914086b961a5a67592a321a3a273827352732173a65363526052763296a032a0a67590a3a2735273a65363526052763232a0a94090a3a2735273635232a0a9409840632090a380a350a39573a27352738073605287a18471a03132a0a940974097a387a381a390a3a2735273a073a371a03170315031403132a0a9408493a983a273a073914375a173a1a471a371537143717031) = box27686_14_gram418_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x8691862186b996b898b696a561a59562a69086b996b8862196a086b996b861a5a675a653635260527632862196a092a032a0a940914086b961a5a67592a321a3a273827352732173a65363526052763296a032a0a67590a3a2735273a65363526052763232a0a94090a3a2735273635232a0a9409840632090a380a350a39573a27352738073605287a18471a03132a0a940974097a387a381a390a3a2735273a073a371a03170315031403132a0a9408493a983a273a073914375a173a1a471a371537143717031 box27686_14_gram418_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x8691862186b996b898b696a561a59562a69086b996b8862196a086b996b861a5a675a653635260527632862196a092a032a0a940914086b961a5a67592a321a3a273827352732173a65363526052763296a032a0a67590a3a2735273a65363526052763232a0a94090a3a2735273635232a0a9409840632090a380a350a39573a273527380736052 box27686_14_gram418_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x8691862186b996b898b696a561a59562a69086b996b8862196a086b996b861a5a675a653635260527632862196a092a032a0a940914086b961a5a67592a321a3a273827352732173 box27686_14_gram418_run64_eq (box27686_14_gram418_run96_eq)))

def box27686_14_gram418 : Tree 12 := .close 100 0x8691862186b996b898b696a561a59562a69086b996b8862196a086b996b861a5a675a653635260527632862196a092a032a0a940914086b961a5a67592a321a3a273827352732173a65363526052763296a032a0a67590a3a2735273a65363526052763232a0a94090a3a2735273635232a0a9409840632090a380a350a39573a27352738073605287a18471a03132a0a940974097a387a381a390a3a2735273a073a371a03170315031403132a0a9408493a983a273a073914375a173a1a471a371537143717031
private theorem box27686_14_gram418_checked : box27686_14_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram414_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram418_run (by decide +kernel)

def box27686_14_gram414 : Tree 12 := .split 15 0x984080a384938471a031984087a384938471a34184a787a3807387a1a471 1 7 (-99938559272326) box27686_14_gram415 box27686_14_gram418
private theorem box27686_14_gram414_checked : box27686_14_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram413_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram414_run box27686_14_gram414_left_eq box27686_14_gram414_right_eq box27686_14_gram415_checked box27686_14_gram418_checked

private def box27686_14_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram413_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_14_gram419_run0 : Option (Grid 12) := box27686_14_gram419_run0Rows.map Grid.ofRows
private theorem box27686_14_gram419_run0_eq : (box27686_14_gram413_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_14_gram419_run0 := by decide +kernel

private theorem box27686_14_gram419_run : box27686_14_gram413_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_14_gram419_run0 :=
  box27686_14_gram419_run0_eq

def box27686_14_gram419 : Tree 12 := .close 1 0xa531
private theorem box27686_14_gram419_checked : box27686_14_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram413_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram419_run (by decide +kernel)

def box27686_14_gram413 : Tree 12 := .split 11 0x3270981080a391434371a03170319230437575a371a3 1 10 (175317382503712) box27686_14_gram414 box27686_14_gram419
private theorem box27686_14_gram413_checked : box27686_14_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram412_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram413_run box27686_14_gram413_left_eq box27686_14_gram413_right_eq box27686_14_gram414_checked box27686_14_gram419_checked

private def box27686_14_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram412_right.bind (run row27686Orientation.signs 3 0xa931437575a3))).map Grid.toRows)
private def box27686_14_gram420_run0 : Option (Grid 12) := box27686_14_gram420_run0Rows.map Grid.ofRows
private theorem box27686_14_gram420_run0_eq : (box27686_14_gram412_right.bind (run row27686Orientation.signs 3 0xa931437575a3)) = box27686_14_gram420_run0 := by decide +kernel

private theorem box27686_14_gram420_run : box27686_14_gram412_right.bind (run row27686Orientation.signs 3 0xa931437575a3) = box27686_14_gram420_run0 :=
  box27686_14_gram420_run0_eq

private def box27686_14_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram420_run0 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram420_left : Option (Grid 12) := box27686_14_gram420_leftRows.map Grid.ofRows
private theorem box27686_14_gram420_left_eq : splitChild? row27686Orientation.signs box27686_14_gram420_run0 0 0 1 7 (-90676120585679) false = box27686_14_gram420_left := by decide +kernel

private def box27686_14_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram420_run0 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram420_right : Option (Grid 12) := box27686_14_gram420_rightRows.map Grid.ofRows
private theorem box27686_14_gram420_right_eq : splitChild? row27686Orientation.signs box27686_14_gram420_run0 0 0 1 7 (-90676120585679) true = box27686_14_gram420_right := by decide +kernel

private def box27686_14_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram420_left.bind (run row27686Orientation.signs 2 0x50419230))).map Grid.toRows)
private def box27686_14_gram421_run0 : Option (Grid 12) := box27686_14_gram421_run0Rows.map Grid.ofRows
private theorem box27686_14_gram421_run0_eq : (box27686_14_gram420_left.bind (run row27686Orientation.signs 2 0x50419230)) = box27686_14_gram421_run0 := by decide +kernel

private theorem box27686_14_gram421_run : box27686_14_gram420_left.bind (run row27686Orientation.signs 2 0x50419230) = box27686_14_gram421_run0 :=
  box27686_14_gram421_run0_eq

private def box27686_14_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram421_run0 0 0 1 10 (177293255276576) false).map Grid.toRows)
private def box27686_14_gram421_left : Option (Grid 12) := box27686_14_gram421_leftRows.map Grid.ofRows
private theorem box27686_14_gram421_left_eq : splitChild? row27686Orientation.signs box27686_14_gram421_run0 0 0 1 10 (177293255276576) false = box27686_14_gram421_left := by decide +kernel

private def box27686_14_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram421_run0 0 0 1 10 (177293255276576) true).map Grid.toRows)
private def box27686_14_gram421_right : Option (Grid 12) := box27686_14_gram421_rightRows.map Grid.ofRows
private theorem box27686_14_gram421_right_eq : splitChild? row27686Orientation.signs box27686_14_gram421_run0 0 0 1 10 (177293255276576) true = box27686_14_gram421_right := by decide +kernel

private def box27686_14_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram421_left.bind (run row27686Orientation.signs 9 0x98a3a341a94084a787a387a1a471a051a031))).map Grid.toRows)
private def box27686_14_gram422_run0 : Option (Grid 12) := box27686_14_gram422_run0Rows.map Grid.ofRows
private theorem box27686_14_gram422_run0_eq : (box27686_14_gram421_left.bind (run row27686Orientation.signs 9 0x98a3a341a94084a787a387a1a471a051a031)) = box27686_14_gram422_run0 := by decide +kernel

private theorem box27686_14_gram422_run : box27686_14_gram421_left.bind (run row27686Orientation.signs 9 0x98a3a341a94084a787a387a1a471a051a031) = box27686_14_gram422_run0 :=
  box27686_14_gram422_run0_eq

private def box27686_14_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram422_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram422_left : Option (Grid 12) := box27686_14_gram422_leftRows.map Grid.ofRows
private theorem box27686_14_gram422_left_eq : splitChild? row27686Orientation.signs box27686_14_gram422_run0 0 0 3 7 (3140040204500) false = box27686_14_gram422_left := by decide +kernel

private def box27686_14_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram422_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram422_right : Option (Grid 12) := box27686_14_gram422_rightRows.map Grid.ofRows
private theorem box27686_14_gram422_right_eq : splitChild? row27686Orientation.signs box27686_14_gram422_run0 0 0 3 7 (3140040204500) true = box27686_14_gram422_right := by decide +kernel

private def box27686_14_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram422_left.bind (run row27686Orientation.signs 5 0x403187a375a391434371))).map Grid.toRows)
private def box27686_14_gram423_run0 : Option (Grid 12) := box27686_14_gram423_run0Rows.map Grid.ofRows
private theorem box27686_14_gram423_run0_eq : (box27686_14_gram422_left.bind (run row27686Orientation.signs 5 0x403187a375a391434371)) = box27686_14_gram423_run0 := by decide +kernel

private theorem box27686_14_gram423_run : box27686_14_gram422_left.bind (run row27686Orientation.signs 5 0x403187a375a391434371) = box27686_14_gram423_run0 :=
  box27686_14_gram423_run0_eq

private def box27686_14_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram423_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram423_left : Option (Grid 12) := box27686_14_gram423_leftRows.map Grid.ofRows
private theorem box27686_14_gram423_left_eq : splitChild? row27686Orientation.signs box27686_14_gram423_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram423_left := by decide +kernel

private def box27686_14_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram423_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram423_right : Option (Grid 12) := box27686_14_gram423_rightRows.map Grid.ofRows
private theorem box27686_14_gram423_right_eq : splitChild? row27686Orientation.signs box27686_14_gram423_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram423_right := by decide +kernel

private def box27686_14_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram423_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b7a8b2a8ba32b265b783b5738273b7a8b3988793ba83b783987352739740b39875a390a387939873a273537140313270a9409840974087a3a983a073807375a1a4718471a371437197417031))).map Grid.toRows)
private def box27686_14_gram424_run0 : Option (Grid 12) := box27686_14_gram424_run0Rows.map Grid.ofRows
private theorem box27686_14_gram424_run0_eq : (box27686_14_gram423_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b7a8b2a8ba32b265b783b5738273b7a8b3988793ba83b783987352739740b39875a390a387939873a273537140313270a9409840974087a3a983a073807375a1a4718471a371437197417031)) = box27686_14_gram424_run0 := by decide +kernel

private def box27686_14_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram424_run0.bind (run row27686Orientation.signs 9 0x52b6b573b562b7a8b2a8ba32b265b783b573))).map Grid.toRows)
private def box27686_14_gram424_run32 : Option (Grid 12) := box27686_14_gram424_run32Rows.map Grid.ofRows
private theorem box27686_14_gram424_run32_eq : (box27686_14_gram424_run0.bind (run row27686Orientation.signs 9 0x52b6b573b562b7a8b2a8ba32b265b783b573)) = box27686_14_gram424_run32 := by decide +kernel

private theorem box27686_14_gram424_run : box27686_14_gram423_left.bind (run row27686Orientation.signs 41 0x52b6b573b562b7a8b2a8ba32b265b783b5738273b7a8b3988793ba83b783987352739740b39875a390a387939873a273537140313270a9409840974087a3a983a073807375a1a4718471a371437197417031) = box27686_14_gram424_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b573b562b7a8b2a8ba32b265b783b5738273b7a8b3988793ba83b783987352739740b39875a390a387939873a273537140313270a9409840974087a3a983a073807375a1a4718471a371437197417031 box27686_14_gram424_run0_eq (box27686_14_gram424_run32_eq)

def box27686_14_gram424 : Tree 12 := .close 41 0x52b6b573b562b7a8b2a8ba32b265b783b5738273b7a8b3988793ba83b783987352739740b39875a390a387939873a273537140313270a9409840974087a3a983a073807375a1a4718471a371437197417031
private theorem box27686_14_gram424_checked : box27686_14_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram423_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram424_run (by decide +kernel)

private def box27686_14_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram423_right.bind (run row27686Orientation.signs 32 0x9265957475a39673975376929562635276329671547132a096b861a592a3a621862186b961a5a273827352732173a65376926352537196a092a032a0a94097409140a67575a392a390a39873a27352736372605282a15371503132a0a940974075a3a27352735371a03140313270984087a375a381a390a380a38493a983a073a4718471a37163715371437197417031))).map Grid.toRows)
private def box27686_14_gram425_run0 : Option (Grid 12) := box27686_14_gram425_run0Rows.map Grid.ofRows
private theorem box27686_14_gram425_run0_eq : (box27686_14_gram423_right.bind (run row27686Orientation.signs 32 0x9265957475a39673975376929562635276329671547132a096b861a592a3a621862186b961a5a273827352732173a65376926352537196a092a032a0a94097409140a67575a392a390a39873a27352736372605282a15371503132a0a940974075a3a27352735371a03140313270984087a375a381a390a380a38493a983a073a4718471a37163715371437197417031)) = box27686_14_gram425_run0 := by decide +kernel

private def box27686_14_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram425_run0.bind (run row27686Orientation.signs 32 0x9265957475a39673975376929562635276329671547132a096b861a592a3a621862186b961a5a273827352732173a65376926352537196a092a032a0a94097409140a67575a392a390a39873a2735273))).map Grid.toRows)
private def box27686_14_gram425_run32 : Option (Grid 12) := box27686_14_gram425_run32Rows.map Grid.ofRows
private theorem box27686_14_gram425_run32_eq : (box27686_14_gram425_run0.bind (run row27686Orientation.signs 32 0x9265957475a39673975376929562635276329671547132a096b861a592a3a621862186b961a5a273827352732173a65376926352537196a092a032a0a94097409140a67575a392a390a39873a2735273)) = box27686_14_gram425_run32 := by decide +kernel

private def box27686_14_gram425_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram425_run32.bind (run row27686Orientation.signs 8 0x9265957475a396739753769295626352))).map Grid.toRows)
private def box27686_14_gram425_run64 : Option (Grid 12) := box27686_14_gram425_run64Rows.map Grid.ofRows
private theorem box27686_14_gram425_run64_eq : (box27686_14_gram425_run32.bind (run row27686Orientation.signs 8 0x9265957475a396739753769295626352)) = box27686_14_gram425_run64 := by decide +kernel

private theorem box27686_14_gram425_run : box27686_14_gram423_right.bind (run row27686Orientation.signs 72 0x9265957475a39673975376929562635276329671547132a096b861a592a3a621862186b961a5a273827352732173a65376926352537196a092a032a0a94097409140a67575a392a390a39873a27352736372605282a15371503132a0a940974075a3a27352735371a03140313270984087a375a381a390a380a38493a983a073a4718471a37163715371437197417031) = box27686_14_gram425_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x9265957475a39673975376929562635276329671547132a096b861a592a3a621862186b961a5a273827352732173a65376926352537196a092a032a0a94097409140a67575a392a390a39873a27352736372605282a15371503132a0a940974075a3a27352735371a03140313270984087a375a381a390a380a38493a983a073a4718471a37163715371437197417031 box27686_14_gram425_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x9265957475a39673975376929562635276329671547132a096b861a592a3a621862186b961a5a273827352732173a65376926352537196a092a032a0a94097409140a67575a392a390a39873a2735273 box27686_14_gram425_run32_eq (box27686_14_gram425_run64_eq))

def box27686_14_gram425 : Tree 12 := .close 72 0x9265957475a39673975376929562635276329671547132a096b861a592a3a621862186b961a5a273827352732173a65376926352537196a092a032a0a94097409140a67575a392a390a39873a27352736372605282a15371503132a0a940974075a3a27352735371a03140313270984087a375a381a390a380a38493a983a073a4718471a37163715371437197417031
private theorem box27686_14_gram425_checked : box27686_14_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram423_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram425_run (by decide +kernel)

def box27686_14_gram423 : Tree 12 := .split 5 0x403187a375a391434371 1 7 (-102264373771162) box27686_14_gram424 box27686_14_gram425
private theorem box27686_14_gram423_checked : box27686_14_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram422_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram423_run box27686_14_gram423_left_eq box27686_14_gram423_right_eq box27686_14_gram424_checked box27686_14_gram425_checked

private def box27686_14_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram422_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_14_gram426_run0 : Option (Grid 12) := box27686_14_gram426_run0Rows.map Grid.ofRows
private theorem box27686_14_gram426_run0_eq : (box27686_14_gram422_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_14_gram426_run0 := by decide +kernel

private theorem box27686_14_gram426_run : box27686_14_gram422_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_14_gram426_run0 :=
  box27686_14_gram426_run0_eq

private def box27686_14_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram426_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram426_left : Option (Grid 12) := box27686_14_gram426_leftRows.map Grid.ofRows
private theorem box27686_14_gram426_left_eq : splitChild? row27686Orientation.signs box27686_14_gram426_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram426_left := by decide +kernel

private def box27686_14_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram426_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram426_right : Option (Grid 12) := box27686_14_gram426_rightRows.map Grid.ofRows
private theorem box27686_14_gram426_right_eq : splitChild? row27686Orientation.signs box27686_14_gram426_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram426_right := by decide +kernel

private def box27686_14_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram426_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b7a8b2a8ba32b398b2659873b5738273527353719740b7a8ba83b783b39875a3879398739073974087a3a273a34140313270984084938073a4718471437197417031))).map Grid.toRows)
private def box27686_14_gram427_run0 : Option (Grid 12) := box27686_14_gram427_run0Rows.map Grid.ofRows
private theorem box27686_14_gram427_run0_eq : (box27686_14_gram426_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b7a8b2a8ba32b398b2659873b5738273527353719740b7a8ba83b783b39875a3879398739073974087a3a273a34140313270984084938073a4718471437197417031)) = box27686_14_gram427_run0 := by decide +kernel

private def box27686_14_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram427_run0.bind (run row27686Orientation.signs 4 0x52b6b573b562b7a8))).map Grid.toRows)
private def box27686_14_gram427_run32 : Option (Grid 12) := box27686_14_gram427_run32Rows.map Grid.ofRows
private theorem box27686_14_gram427_run32_eq : (box27686_14_gram427_run0.bind (run row27686Orientation.signs 4 0x52b6b573b562b7a8)) = box27686_14_gram427_run32 := by decide +kernel

private theorem box27686_14_gram427_run : box27686_14_gram426_left.bind (run row27686Orientation.signs 36 0x52b6b573b562b7a8b2a8ba32b398b2659873b5738273527353719740b7a8ba83b783b39875a3879398739073974087a3a273a34140313270984084938073a4718471437197417031) = box27686_14_gram427_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b573b562b7a8b2a8ba32b398b2659873b5738273527353719740b7a8ba83b783b39875a3879398739073974087a3a273a34140313270984084938073a4718471437197417031 box27686_14_gram427_run0_eq (box27686_14_gram427_run32_eq)

def box27686_14_gram427 : Tree 12 := .close 36 0x52b6b573b562b7a8b2a8ba32b398b2659873b5738273527353719740b7a8ba83b783b39875a3879398739073974087a3a273a34140313270984084938073a4718471437197417031
private theorem box27686_14_gram427_checked : box27686_14_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram426_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram427_run (by decide +kernel)

private def box27686_14_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram426_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696737692769196718621632192a086b996b861a592a376929671a651a0515031a621862186b996b861a52173769296715371a651a621862132a0974061a592a390a3a27382732173769282a19671a62192a032a0a9409740914061a5a67575a392a390a3a273217376a25371a62132a0a94061a5a67575a390a39873a2732173a6536352a9409740632052736052a051503132a0a2735273537132a087a375a381a390a3a983a273a0735371a34140313270a940984097a38493a07380735073914375a1a4718471a371637143717031))).map Grid.toRows)
private def box27686_14_gram428_run0 : Option (Grid 12) := box27686_14_gram428_run0Rows.map Grid.ofRows
private theorem box27686_14_gram428_run0_eq : (box27686_14_gram426_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696737692769196718621632192a086b996b861a592a376929671a651a0515031a621862186b996b861a52173769296715371a651a621862132a0974061a592a390a3a27382732173769282a19671a62192a032a0a9409740914061a5a67575a392a390a3a273217376a25371a62132a0a94061a5a67575a390a39873a2732173a6536352a9409740632052736052a051503132a0a2735273537132a087a375a381a390a3a983a273a0735371a34140313270a940984097a38493a07380735073914375a1a4718471a371637143717031)) = box27686_14_gram428_run0 := by decide +kernel

private def box27686_14_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram428_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696737692769196718621632192a086b996b861a592a376929671a651a0515031a621862186b996b861a52173769296715371a651a621862132a0974061a592a390a3a27382732173769282a19671a62192a032a0a9409740914061a5a67575a392a390a3a273217376a25371a62132a0a94061a5a67575a390a39873a2732173a6536352a9409740632052736052a051))).map Grid.toRows)
private def box27686_14_gram428_run32 : Option (Grid 12) := box27686_14_gram428_run32Rows.map Grid.ofRows
private theorem box27686_14_gram428_run32_eq : (box27686_14_gram428_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696737692769196718621632192a086b996b861a592a376929671a651a0515031a621862186b996b861a52173769296715371a651a621862132a0974061a592a390a3a27382732173769282a19671a62192a032a0a9409740914061a5a67575a392a390a3a273217376a25371a62132a0a94061a5a67575a390a39873a2732173a6536352a9409740632052736052a051)) = box27686_14_gram428_run32 := by decide +kernel

private def box27686_14_gram428_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram428_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696737692769196718621632192a086b996b861a592a376929671a651a0515031a621862186b996b861a52173769296715371a651a621862132a0974061a592a390a3a27382732173769282a19671a621))).map Grid.toRows)
private def box27686_14_gram428_run64 : Option (Grid 12) := box27686_14_gram428_run64Rows.map Grid.ofRows
private theorem box27686_14_gram428_run64_eq : (box27686_14_gram428_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696737692769196718621632192a086b996b861a592a376929671a651a0515031a621862186b996b861a52173769296715371a651a621862132a0974061a592a390a3a27382732173769282a19671a621)) = box27686_14_gram428_run64 := by decide +kernel

private def box27686_14_gram428_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram428_run64.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696737692769196718621632192a086b9))).map Grid.toRows)
private def box27686_14_gram428_run96 : Option (Grid 12) := box27686_14_gram428_run96Rows.map Grid.ofRows
private theorem box27686_14_gram428_run96_eq : (box27686_14_gram428_run64.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696737692769196718621632192a086b9)) = box27686_14_gram428_run96 := by decide +kernel

private theorem box27686_14_gram428_run : box27686_14_gram426_right.bind (run row27686Orientation.signs 108 0x63b996b8b39898b696737692769196718621632192a086b996b861a592a376929671a651a0515031a621862186b996b861a52173769296715371a651a621862132a0974061a592a390a3a27382732173769282a19671a62192a032a0a9409740914061a5a67575a392a390a3a273217376a25371a62132a0a94061a5a67575a390a39873a2732173a6536352a9409740632052736052a051503132a0a2735273537132a087a375a381a390a3a983a273a0735371a34140313270a940984097a38493a07380735073914375a1a4718471a371637143717031) = box27686_14_gram428_run96 :=
  run_from_eq row27686Orientation.signs 32 76 0x63b996b8b39898b696737692769196718621632192a086b996b861a592a376929671a651a0515031a621862186b996b861a52173769296715371a651a621862132a0974061a592a390a3a27382732173769282a19671a62192a032a0a9409740914061a5a67575a392a390a3a273217376a25371a62132a0a94061a5a67575a390a39873a2732173a6536352a9409740632052736052a051503132a0a2735273537132a087a375a381a390a3a983a273a0735371a34140313270a940984097a38493a07380735073914375a1a4718471a371637143717031 box27686_14_gram428_run0_eq (run_from_eq row27686Orientation.signs 32 44 0x63b996b8b39898b696737692769196718621632192a086b996b861a592a376929671a651a0515031a621862186b996b861a52173769296715371a651a621862132a0974061a592a390a3a27382732173769282a19671a62192a032a0a9409740914061a5a67575a392a390a3a273217376a25371a62132a0a94061a5a67575a390a39873a2732173a6536352a9409740632052736052a051 box27686_14_gram428_run32_eq (run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b696737692769196718621632192a086b996b861a592a376929671a651a0515031a621862186b996b861a52173769296715371a651a621862132a0974061a592a390a3a27382732173769282a19671a621 box27686_14_gram428_run64_eq (box27686_14_gram428_run96_eq)))

def box27686_14_gram428 : Tree 12 := .close 108 0x63b996b8b39898b696737692769196718621632192a086b996b861a592a376929671a651a0515031a621862186b996b861a52173769296715371a651a621862132a0974061a592a390a3a27382732173769282a19671a62192a032a0a9409740914061a5a67575a392a390a3a273217376a25371a62132a0a94061a5a67575a390a39873a2732173a6536352a9409740632052736052a051503132a0a2735273537132a087a375a381a390a3a983a273a0735371a34140313270a940984097a38493a07380735073914375a1a4718471a371637143717031
private theorem box27686_14_gram428_checked : box27686_14_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram426_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram428_run (by decide +kernel)

def box27686_14_gram426 : Tree 12 := .split 1 0x87a3 1 7 (-102264373771162) box27686_14_gram427 box27686_14_gram428
private theorem box27686_14_gram426_checked : box27686_14_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram422_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram426_run box27686_14_gram426_left_eq box27686_14_gram426_right_eq box27686_14_gram427_checked box27686_14_gram428_checked

def box27686_14_gram422 : Tree 12 := .split 9 0x98a3a341a94084a787a387a1a471a051a031 3 7 (3140040204500) box27686_14_gram423 box27686_14_gram426
private theorem box27686_14_gram422_checked : box27686_14_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram421_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram422_run box27686_14_gram422_left_eq box27686_14_gram422_right_eq box27686_14_gram423_checked box27686_14_gram426_checked

private def box27686_14_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram421_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_14_gram429_run0 : Option (Grid 12) := box27686_14_gram429_run0Rows.map Grid.ofRows
private theorem box27686_14_gram429_run0_eq : (box27686_14_gram421_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_14_gram429_run0 := by decide +kernel

private theorem box27686_14_gram429_run : box27686_14_gram421_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_14_gram429_run0 :=
  box27686_14_gram429_run0_eq

def box27686_14_gram429 : Tree 12 := .close 1 0xa031
private theorem box27686_14_gram429_checked : box27686_14_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram421_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram429_run (by decide +kernel)

def box27686_14_gram421 : Tree 12 := .split 2 0x50419230 1 10 (177293255276576) box27686_14_gram422 box27686_14_gram429
private theorem box27686_14_gram421_checked : box27686_14_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram420_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram421_run box27686_14_gram421_left_eq box27686_14_gram421_right_eq box27686_14_gram422_checked box27686_14_gram429_checked

private def box27686_14_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram420_right.bind (run row27686Orientation.signs 22 0xa273527332a084a775a350a39283a273827387a1a471a341a0315031327087a3a173a073a471537143717031))).map Grid.toRows)
private def box27686_14_gram430_run0 : Option (Grid 12) := box27686_14_gram430_run0Rows.map Grid.ofRows
private theorem box27686_14_gram430_run0_eq : (box27686_14_gram420_right.bind (run row27686Orientation.signs 22 0xa273527332a084a775a350a39283a273827387a1a471a341a0315031327087a3a173a073a471537143717031)) = box27686_14_gram430_run0 := by decide +kernel

private theorem box27686_14_gram430_run : box27686_14_gram420_right.bind (run row27686Orientation.signs 22 0xa273527332a084a775a350a39283a273827387a1a471a341a0315031327087a3a173a073a471537143717031) = box27686_14_gram430_run0 :=
  box27686_14_gram430_run0_eq

private def box27686_14_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram430_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram430_left : Option (Grid 12) := box27686_14_gram430_leftRows.map Grid.ofRows
private theorem box27686_14_gram430_left_eq : splitChild? row27686Orientation.signs box27686_14_gram430_run0 0 0 3 7 (3140040204500) false = box27686_14_gram430_left := by decide +kernel

private def box27686_14_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram430_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram430_right : Option (Grid 12) := box27686_14_gram430_rightRows.map Grid.ofRows
private theorem box27686_14_gram430_right_eq : splitChild? row27686Orientation.signs box27686_14_gram430_run0 0 0 3 7 (3140040204500) true = box27686_14_gram430_right := by decide +kernel

private def box27686_14_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram430_left.bind (run row27686Orientation.signs 32 0x97545493975395629652547196a092a0a9409540a67575a392a390a350a3a273527395626052a47154715371a341a0315031403192a032a0a94075a392a390a3a2735273a173a073a471a37153714371a0317031403132a0a94075a371a3a173a073a371537143717031))).map Grid.toRows)
private def box27686_14_gram431_run0 : Option (Grid 12) := box27686_14_gram431_run0Rows.map Grid.ofRows
private theorem box27686_14_gram431_run0_eq : (box27686_14_gram430_left.bind (run row27686Orientation.signs 32 0x97545493975395629652547196a092a0a9409540a67575a392a390a350a3a273527395626052a47154715371a341a0315031403192a032a0a94075a392a390a3a2735273a173a073a471a37153714371a0317031403132a0a94075a371a3a173a073a371537143717031)) = box27686_14_gram431_run0 := by decide +kernel

private def box27686_14_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram431_run0.bind (run row27686Orientation.signs 21 0x97545493975395629652547196a092a0a9409540a67575a392a390a350a3a273527395626052a4715471))).map Grid.toRows)
private def box27686_14_gram431_run32 : Option (Grid 12) := box27686_14_gram431_run32Rows.map Grid.ofRows
private theorem box27686_14_gram431_run32_eq : (box27686_14_gram431_run0.bind (run row27686Orientation.signs 21 0x97545493975395629652547196a092a0a9409540a67575a392a390a350a3a273527395626052a4715471)) = box27686_14_gram431_run32 := by decide +kernel

private theorem box27686_14_gram431_run : box27686_14_gram430_left.bind (run row27686Orientation.signs 53 0x97545493975395629652547196a092a0a9409540a67575a392a390a350a3a273527395626052a47154715371a341a0315031403192a032a0a94075a392a390a3a2735273a173a073a471a37153714371a0317031403132a0a94075a371a3a173a073a371537143717031) = box27686_14_gram431_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x97545493975395629652547196a092a0a9409540a67575a392a390a350a3a273527395626052a47154715371a341a0315031403192a032a0a94075a392a390a3a2735273a173a073a471a37153714371a0317031403132a0a94075a371a3a173a073a371537143717031 box27686_14_gram431_run0_eq (box27686_14_gram431_run32_eq)

def box27686_14_gram431 : Tree 12 := .close 53 0x97545493975395629652547196a092a0a9409540a67575a392a390a350a3a273527395626052a47154715371a341a0315031403192a032a0a94075a392a390a3a2735273a173a073a471a37153714371a0317031403132a0a94075a371a3a173a073a371537143717031
private theorem box27686_14_gram431_checked : box27686_14_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram430_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram431_run (by decide +kernel)

private def box27686_14_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram430_right.bind (run row27686Orientation.signs 32 0xa0314031862132a0a940984043a761a5a67587a375a381a390a380a3a273827352732173a6536352605287a1847132a0a940a2735273a073a341a031403132a043a787a375a381a3a273a471a341a03132a0632043a7a173a07380736052703132a0))).map Grid.toRows)
private def box27686_14_gram432_run0 : Option (Grid 12) := box27686_14_gram432_run0Rows.map Grid.ofRows
private theorem box27686_14_gram432_run0_eq : (box27686_14_gram430_right.bind (run row27686Orientation.signs 32 0xa0314031862132a0a940984043a761a5a67587a375a381a390a380a3a273827352732173a6536352605287a1847132a0a940a2735273a073a341a031403132a043a787a375a381a3a273a471a341a03132a0632043a7a173a07380736052703132a0)) = box27686_14_gram432_run0 := by decide +kernel

private def box27686_14_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram432_run0.bind (run row27686Orientation.signs 17 0xa0314031862132a0a940984043a761a5a67587a375a381a390a380a3a27382735273))).map Grid.toRows)
private def box27686_14_gram432_run32 : Option (Grid 12) := box27686_14_gram432_run32Rows.map Grid.ofRows
private theorem box27686_14_gram432_run32_eq : (box27686_14_gram432_run0.bind (run row27686Orientation.signs 17 0xa0314031862132a0a940984043a761a5a67587a375a381a390a380a3a27382735273)) = box27686_14_gram432_run32 := by decide +kernel

private theorem box27686_14_gram432_run : box27686_14_gram430_right.bind (run row27686Orientation.signs 49 0xa0314031862132a0a940984043a761a5a67587a375a381a390a380a3a273827352732173a6536352605287a1847132a0a940a2735273a073a341a031403132a043a787a375a381a3a273a471a341a03132a0632043a7a173a07380736052703132a0) = box27686_14_gram432_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa0314031862132a0a940984043a761a5a67587a375a381a390a380a3a273827352732173a6536352605287a1847132a0a940a2735273a073a341a031403132a043a787a375a381a3a273a471a341a03132a0632043a7a173a07380736052703132a0 box27686_14_gram432_run0_eq (box27686_14_gram432_run32_eq)

private def box27686_14_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram432_run32 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram432_left : Option (Grid 12) := box27686_14_gram432_leftRows.map Grid.ofRows
private theorem box27686_14_gram432_left_eq : splitChild? row27686Orientation.signs box27686_14_gram432_run32 0 0 1 7 (-79087867400196) false = box27686_14_gram432_left := by decide +kernel

private def box27686_14_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram432_run32 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram432_right : Option (Grid 12) := box27686_14_gram432_rightRows.map Grid.ofRows
private theorem box27686_14_gram432_right_eq : splitChild? row27686Orientation.signs box27686_14_gram432_run32 0 0 1 7 (-79087867400196) true = box27686_14_gram432_right := by decide +kernel

private def box27686_14_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram432_left.bind (run row27686Orientation.signs 32 0x9265957475a35273975395629652967154715371a34192a032a0a9409740954096b861a575a392a390a3a2735273a07376929562a47154715371a3419731a03150314031a621862196a092a032a0a940984043a761a5a67597a375a392a381a390a380a38493a2735273a1732173a0738073a65391436352a4718471a371537143717031))).map Grid.toRows)
private def box27686_14_gram433_run0 : Option (Grid 12) := box27686_14_gram433_run0Rows.map Grid.ofRows
private theorem box27686_14_gram433_run0_eq : (box27686_14_gram432_left.bind (run row27686Orientation.signs 32 0x9265957475a35273975395629652967154715371a34192a032a0a9409740954096b861a575a392a390a3a2735273a07376929562a47154715371a3419731a03150314031a621862196a092a032a0a940984043a761a5a67597a375a392a381a390a380a38493a2735273a1732173a0738073a65391436352a4718471a371537143717031)) = box27686_14_gram433_run0 := by decide +kernel

private def box27686_14_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram433_run0.bind (run row27686Orientation.signs 32 0x9265957475a35273975395629652967154715371a34192a032a0a9409740954096b861a575a392a390a3a2735273a07376929562a47154715371a3419731a03150314031))).map Grid.toRows)
private def box27686_14_gram433_run32 : Option (Grid 12) := box27686_14_gram433_run32Rows.map Grid.ofRows
private theorem box27686_14_gram433_run32_eq : (box27686_14_gram433_run0.bind (run row27686Orientation.signs 32 0x9265957475a35273975395629652967154715371a34192a032a0a9409740954096b861a575a392a390a3a2735273a07376929562a47154715371a3419731a03150314031)) = box27686_14_gram433_run32 := by decide +kernel

private def box27686_14_gram433_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram433_run32.bind (run row27686Orientation.signs 2 0x92659574))).map Grid.toRows)
private def box27686_14_gram433_run64 : Option (Grid 12) := box27686_14_gram433_run64Rows.map Grid.ofRows
private theorem box27686_14_gram433_run64_eq : (box27686_14_gram433_run32.bind (run row27686Orientation.signs 2 0x92659574)) = box27686_14_gram433_run64 := by decide +kernel

private theorem box27686_14_gram433_run : box27686_14_gram432_left.bind (run row27686Orientation.signs 66 0x9265957475a35273975395629652967154715371a34192a032a0a9409740954096b861a575a392a390a3a2735273a07376929562a47154715371a3419731a03150314031a621862196a092a032a0a940984043a761a5a67597a375a392a381a390a380a38493a2735273a1732173a0738073a65391436352a4718471a371537143717031) = box27686_14_gram433_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x9265957475a35273975395629652967154715371a34192a032a0a9409740954096b861a575a392a390a3a2735273a07376929562a47154715371a3419731a03150314031a621862196a092a032a0a940984043a761a5a67597a375a392a381a390a380a38493a2735273a1732173a0738073a65391436352a4718471a371537143717031 box27686_14_gram433_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x9265957475a35273975395629652967154715371a34192a032a0a9409740954096b861a575a392a390a3a2735273a07376929562a47154715371a3419731a03150314031 box27686_14_gram433_run32_eq (box27686_14_gram433_run64_eq))

def box27686_14_gram433 : Tree 12 := .close 66 0x9265957475a35273975395629652967154715371a34192a032a0a9409740954096b861a575a392a390a3a2735273a07376929562a47154715371a3419731a03150314031a621862196a092a032a0a940984043a761a5a67597a375a392a381a390a380a38493a2735273a1732173a0738073a65391436352a4718471a371537143717031
private theorem box27686_14_gram433_checked : box27686_14_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram432_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram433_run (by decide +kernel)

private def box27686_14_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram432_right.bind (run row27686Orientation.signs 32 0x961060a996b898b696a561a5a67590a3a69395439143956263526052763254715371a0315031862196a092a032a0a940984063b884a743a781a761a5a675b375b79497a387a375a352a321a390a3b783a27382735273a1732173a0738073a653635287a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_14_gram434_run0 : Option (Grid 12) := box27686_14_gram434_run0Rows.map Grid.ofRows
private theorem box27686_14_gram434_run0_eq : (box27686_14_gram432_right.bind (run row27686Orientation.signs 32 0x961060a996b898b696a561a5a67590a3a69395439143956263526052763254715371a0315031862196a092a032a0a940984063b884a743a781a761a5a675b375b79497a387a375a352a321a390a3b783a27382735273a1732173a0738073a653635287a1a4718471a371537143717031)) = box27686_14_gram434_run0 := by decide +kernel

private def box27686_14_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram434_run0.bind (run row27686Orientation.signs 24 0x961060a996b898b696a561a5a67590a3a69395439143956263526052763254715371a0315031862196a092a032a0a940))).map Grid.toRows)
private def box27686_14_gram434_run32 : Option (Grid 12) := box27686_14_gram434_run32Rows.map Grid.ofRows
private theorem box27686_14_gram434_run32_eq : (box27686_14_gram434_run0.bind (run row27686Orientation.signs 24 0x961060a996b898b696a561a5a67590a3a69395439143956263526052763254715371a0315031862196a092a032a0a940)) = box27686_14_gram434_run32 := by decide +kernel

private theorem box27686_14_gram434_run : box27686_14_gram432_right.bind (run row27686Orientation.signs 56 0x961060a996b898b696a561a5a67590a3a69395439143956263526052763254715371a0315031862196a092a032a0a940984063b884a743a781a761a5a675b375b79497a387a375a352a321a390a3b783a27382735273a1732173a0738073a653635287a1a4718471a371537143717031) = box27686_14_gram434_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x961060a996b898b696a561a5a67590a3a69395439143956263526052763254715371a0315031862196a092a032a0a940984063b884a743a781a761a5a675b375b79497a387a375a352a321a390a3b783a27382735273a1732173a0738073a653635287a1a4718471a371537143717031 box27686_14_gram434_run0_eq (box27686_14_gram434_run32_eq)

def box27686_14_gram434 : Tree 12 := .close 56 0x961060a996b898b696a561a5a67590a3a69395439143956263526052763254715371a0315031862196a092a032a0a940984063b884a743a781a761a5a675b375b79497a387a375a352a321a390a3b783a27382735273a1732173a0738073a653635287a1a4718471a371537143717031
private theorem box27686_14_gram434_checked : box27686_14_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram432_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram434_run (by decide +kernel)

def box27686_14_gram432 : Tree 12 := .split 49 0xa0314031862132a0a940984043a761a5a67587a375a381a390a380a3a273827352732173a6536352605287a1847132a0a940a2735273a073a341a031403132a043a787a375a381a3a273a471a341a03132a0632043a7a173a07380736052703132a0 1 7 (-79087867400196) box27686_14_gram433 box27686_14_gram434
private theorem box27686_14_gram432_checked : box27686_14_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram430_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram432_run box27686_14_gram432_left_eq box27686_14_gram432_right_eq box27686_14_gram433_checked box27686_14_gram434_checked

def box27686_14_gram430 : Tree 12 := .split 22 0xa273527332a084a775a350a39283a273827387a1a471a341a0315031327087a3a173a073a471537143717031 3 7 (3140040204500) box27686_14_gram431 box27686_14_gram432
private theorem box27686_14_gram430_checked : box27686_14_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram420_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram430_run box27686_14_gram430_left_eq box27686_14_gram430_right_eq box27686_14_gram431_checked box27686_14_gram432_checked

def box27686_14_gram420 : Tree 12 := .split 3 0xa931437575a3 1 7 (-90676120585679) box27686_14_gram421 box27686_14_gram430
private theorem box27686_14_gram420_checked : box27686_14_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram412_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram420_run box27686_14_gram420_left_eq box27686_14_gram420_right_eq box27686_14_gram421_checked box27686_14_gram430_checked

def box27686_14_gram412 : Tree 12 := .split 4 0x954154a1a471a351 3 7 (-8825760515265) box27686_14_gram413 box27686_14_gram420
theorem box27686_14_gram412_checked : box27686_14_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram298_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram412_run box27686_14_gram412_left_eq box27686_14_gram412_right_eq box27686_14_gram413_checked box27686_14_gram420_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
