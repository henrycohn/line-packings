module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram462_left.bind (run row27686Orientation.signs 14 0x84934031327084309230981080a391434371a0317031437575a371a3))).map Grid.toRows)
private def box27686_16_gram463_run0 : Option (Grid 12) := box27686_16_gram463_run0Rows.map Grid.ofRows
private theorem box27686_16_gram463_run0_eq : (box27686_16_gram462_left.bind (run row27686Orientation.signs 14 0x84934031327084309230981080a391434371a0317031437575a371a3)) = box27686_16_gram463_run0 := by decide +kernel

private theorem box27686_16_gram463_run : box27686_16_gram462_left.bind (run row27686Orientation.signs 14 0x84934031327084309230981080a391434371a0317031437575a371a3) = box27686_16_gram463_run0 :=
  box27686_16_gram463_run0_eq

private def box27686_16_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram463_run0 0 0 1 10 (174781544626727) false).map Grid.toRows)
private def box27686_16_gram463_left : Option (Grid 12) := box27686_16_gram463_leftRows.map Grid.ofRows
private theorem box27686_16_gram463_left_eq : splitChild? row27686Orientation.signs box27686_16_gram463_run0 0 0 1 10 (174781544626727) false = box27686_16_gram463_left := by decide +kernel

private def box27686_16_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram463_run0 0 0 1 10 (174781544626727) true).map Grid.toRows)
private def box27686_16_gram463_right : Option (Grid 12) := box27686_16_gram463_rightRows.map Grid.ofRows
private theorem box27686_16_gram463_right_eq : splitChild? row27686Orientation.signs box27686_16_gram463_run0 0 0 1 10 (174781544626727) true = box27686_16_gram463_right := by decide +kernel

private def box27686_16_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram463_left.bind (run row27686Orientation.signs 9 0x98408073847187a380a387a1a341a031a471))).map Grid.toRows)
private def box27686_16_gram464_run0 : Option (Grid 12) := box27686_16_gram464_run0Rows.map Grid.ofRows
private theorem box27686_16_gram464_run0_eq : (box27686_16_gram463_left.bind (run row27686Orientation.signs 9 0x98408073847187a380a387a1a341a031a471)) = box27686_16_gram464_run0 := by decide +kernel

private theorem box27686_16_gram464_run : box27686_16_gram463_left.bind (run row27686Orientation.signs 9 0x98408073847187a380a387a1a341a031a471) = box27686_16_gram464_run0 :=
  box27686_16_gram464_run0_eq

private def box27686_16_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram464_run0 0 0 1 7 (-102218280665053) false).map Grid.toRows)
private def box27686_16_gram464_left : Option (Grid 12) := box27686_16_gram464_leftRows.map Grid.ofRows
private theorem box27686_16_gram464_left_eq : splitChild? row27686Orientation.signs box27686_16_gram464_run0 0 0 1 7 (-102218280665053) false = box27686_16_gram464_left := by decide +kernel

private def box27686_16_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram464_run0 0 0 1 7 (-102218280665053) true).map Grid.toRows)
private def box27686_16_gram464_right : Option (Grid 12) := box27686_16_gram464_rightRows.map Grid.ofRows
private theorem box27686_16_gram464_right_eq : splitChild? row27686Orientation.signs box27686_16_gram464_run0 0 0 1 7 (-102218280665053) true = box27686_16_gram464_right := by decide +kernel

private def box27686_16_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram464_left.bind (run row27686Orientation.signs 13 0x974087a390a3a3414031a940a983a07375a1a471437197417031))).map Grid.toRows)
private def box27686_16_gram465_run0 : Option (Grid 12) := box27686_16_gram465_run0Rows.map Grid.ofRows
private theorem box27686_16_gram465_run0_eq : (box27686_16_gram464_left.bind (run row27686Orientation.signs 13 0x974087a390a3a3414031a940a983a07375a1a471437197417031)) = box27686_16_gram465_run0 := by decide +kernel

private theorem box27686_16_gram465_run : box27686_16_gram464_left.bind (run row27686Orientation.signs 13 0x974087a390a3a3414031a940a983a07375a1a471437197417031) = box27686_16_gram465_run0 :=
  box27686_16_gram465_run0_eq

private def box27686_16_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram465_run0 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram465_left : Option (Grid 12) := box27686_16_gram465_leftRows.map Grid.ofRows
private theorem box27686_16_gram465_left_eq : splitChild? row27686Orientation.signs box27686_16_gram465_run0 0 0 3 7 (-19883711533846) false = box27686_16_gram465_left := by decide +kernel

private def box27686_16_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram465_run0 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram465_right : Option (Grid 12) := box27686_16_gram465_rightRows.map Grid.ofRows
private theorem box27686_16_gram465_right_eq : splitChild? row27686Orientation.signs box27686_16_gram465_run0 0 0 3 7 (-19883711533846) true = box27686_16_gram465_right := by decide +kernel

private def box27686_16_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram465_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a2735273ba81b781b398b198b794b19397839873327097409140b3a887a39143a37143717031))).map Grid.toRows)
private def box27686_16_gram466_run0 : Option (Grid 12) := box27686_16_gram466_run0Rows.map Grid.ofRows
private theorem box27686_16_gram466_run0_eq : (box27686_16_gram465_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a2735273ba81b781b398b198b794b19397839873327097409140b3a887a39143a37143717031)) = box27686_16_gram466_run0 := by decide +kernel

private theorem box27686_16_gram466_run : box27686_16_gram465_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a2735273ba81b781b398b198b794b19397839873327097409140b3a887a39143a37143717031) = box27686_16_gram466_run0 :=
  box27686_16_gram466_run0_eq

def box27686_16_gram466 : Tree 12 := .close 22 0x52b6b2a3b573a2735273ba81b781b398b198b794b19397839873327097409140b3a887a39143a37143717031
private theorem box27686_16_gram466_checked : box27686_16_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram465_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram466_run (by decide +kernel)

private def box27686_16_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram465_right.bind (run row27686Orientation.signs 29 0xa15252b6b265b2a3b573ba81b781b7a8b398b1988793b193ba839873a273527391732173537132709740b39887a375a381a39873a37153717031))).map Grid.toRows)
private def box27686_16_gram467_run0 : Option (Grid 12) := box27686_16_gram467_run0Rows.map Grid.ofRows
private theorem box27686_16_gram467_run0_eq : (box27686_16_gram465_right.bind (run row27686Orientation.signs 29 0xa15252b6b265b2a3b573ba81b781b7a8b398b1988793b193ba839873a273527391732173537132709740b39887a375a381a39873a37153717031)) = box27686_16_gram467_run0 := by decide +kernel

private theorem box27686_16_gram467_run : box27686_16_gram465_right.bind (run row27686Orientation.signs 29 0xa15252b6b265b2a3b573ba81b781b7a8b398b1988793b193ba839873a273527391732173537132709740b39887a375a381a39873a37153717031) = box27686_16_gram467_run0 :=
  box27686_16_gram467_run0_eq

def box27686_16_gram467 : Tree 12 := .close 29 0xa15252b6b265b2a3b573ba81b781b7a8b398b1988793b193ba839873a273527391732173537132709740b39887a375a381a39873a37153717031
private theorem box27686_16_gram467_checked : box27686_16_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram465_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram467_run (by decide +kernel)

def box27686_16_gram465 : Tree 12 := .split 13 0x974087a390a3a3414031a940a983a07375a1a471437197417031 3 7 (-19883711533846) box27686_16_gram466 box27686_16_gram467
private theorem box27686_16_gram465_checked : box27686_16_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram464_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram465_run box27686_16_gram465_left_eq box27686_16_gram465_right_eq box27686_16_gram466_checked box27686_16_gram467_checked

private def box27686_16_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram464_right.bind (run row27686Orientation.signs 32 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a895b661a5a675b26592a321a3b573a273827352732173a653b79263527632ba8196a092a032a0b7a8b398b26597a392a390a3b193b573a2735273a65363526052ba81503132a0a94098406320b7a8b39890a380a350a3b193b783a2735273605287a1ba8184715371a03132a0a940984097409140b3a8a67597a387a375a381a390a380a3b193a2735273a073807387a184715371a341a03170315031403132a0a9409140b3a887a381a38493a273a073914375a173a1a471a371537143717031))).map Grid.toRows)
private def box27686_16_gram468_run0 : Option (Grid 12) := box27686_16_gram468_run0Rows.map Grid.ofRows
private theorem box27686_16_gram468_run0_eq : (box27686_16_gram464_right.bind (run row27686Orientation.signs 32 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a895b661a5a675b26592a321a3b573a273827352732173a653b79263527632ba8196a092a032a0b7a8b398b26597a392a390a3b193b573a2735273a65363526052ba81503132a0a94098406320b7a8b39890a380a350a3b193b783a2735273605287a1ba8184715371a03132a0a940984097409140b3a8a67597a387a375a381a390a380a3b193a2735273a073807387a184715371a341a03170315031403132a0a9409140b3a887a381a38493a273a073914375a173a1a471a371537143717031)) = box27686_16_gram468_run0 := by decide +kernel

private def box27686_16_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram468_run0.bind (run row27686Orientation.signs 32 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a895b661a5a675b26592a321a3b573a273827352732173a653b79263527632ba8196a092a032a0b7a8b398b26597a392a390a3b193b573a2735273a65363526052ba81503132a0a94098406320b7a8b39890a380a350a3b193b783a2735273605287a1ba8184715371a03132a0a940984097409140b3a8a67597a387a375a381a3))).map Grid.toRows)
private def box27686_16_gram468_run32 : Option (Grid 12) := box27686_16_gram468_run32Rows.map Grid.ofRows
private theorem box27686_16_gram468_run32_eq : (box27686_16_gram468_run0.bind (run row27686Orientation.signs 32 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a895b661a5a675b26592a321a3b573a273827352732173a653b79263527632ba8196a092a032a0b7a8b398b26597a392a390a3b193b573a2735273a65363526052ba81503132a0a94098406320b7a8b39890a380a350a3b193b783a2735273605287a1ba8184715371a03132a0a940984097409140b3a8a67597a387a375a381a3)) = box27686_16_gram468_run32 := by decide +kernel

private def box27686_16_gram468_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram468_run32.bind (run row27686Orientation.signs 32 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a895b661a5a675b26592a321a3b573a273827352732173a653b79263527632ba8196a092a032a0b7a8b398b26597a392a390a3b193b573a2735273a65363526052))).map Grid.toRows)
private def box27686_16_gram468_run64 : Option (Grid 12) := box27686_16_gram468_run64Rows.map Grid.ofRows
private theorem box27686_16_gram468_run64_eq : (box27686_16_gram468_run32.bind (run row27686Orientation.signs 32 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a895b661a5a675b26592a321a3b573a273827352732173a653b79263527632ba8196a092a032a0b7a8b398b26597a392a390a3b193b573a2735273a65363526052)) = box27686_16_gram468_run64 := by decide +kernel

private def box27686_16_gram468_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram468_run64.bind (run row27686Orientation.signs 21 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a8))).map Grid.toRows)
private def box27686_16_gram468_run96 : Option (Grid 12) := box27686_16_gram468_run96Rows.map Grid.ofRows
private theorem box27686_16_gram468_run96_eq : (box27686_16_gram468_run64.bind (run row27686Orientation.signs 21 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a8)) = box27686_16_gram468_run96 := by decide +kernel

private theorem box27686_16_gram468_run : box27686_16_gram464_right.bind (run row27686Orientation.signs 117 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a895b661a5a675b26592a321a3b573a273827352732173a653b79263527632ba8196a092a032a0b7a8b398b26597a392a390a3b193b573a2735273a65363526052ba81503132a0a94098406320b7a8b39890a380a350a3b193b783a2735273605287a1ba8184715371a03132a0a940984097409140b3a8a67597a387a375a381a390a380a3b193a2735273a073807387a184715371a341a03170315031403132a0a9409140b3a887a381a38493a273a073914375a173a1a471a371537143717031) = box27686_16_gram468_run96 :=
  run_from_eq row27686Orientation.signs 32 85 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a895b661a5a675b26592a321a3b573a273827352732173a653b79263527632ba8196a092a032a0b7a8b398b26597a392a390a3b193b573a2735273a65363526052ba81503132a0a94098406320b7a8b39890a380a350a3b193b783a2735273605287a1ba8184715371a03132a0a940984097409140b3a8a67597a387a375a381a390a380a3b193a2735273a073807387a184715371a341a03170315031403132a0a9409140b3a887a381a38493a273a073914375a173a1a471a371537143717031 box27686_16_gram468_run0_eq (run_from_eq row27686Orientation.signs 32 53 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a895b661a5a675b26592a321a3b573a273827352732173a653b79263527632ba8196a092a032a0b7a8b398b26597a392a390a3b193b573a2735273a65363526052ba81503132a0a94098406320b7a8b39890a380a350a3b193b783a2735273605287a1ba8184715371a03132a0a940984097409140b3a8a67597a387a375a381a3 box27686_16_gram468_run32_eq (run_from_eq row27686Orientation.signs 32 21 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a895b661a5a675b26592a321a3b573a273827352732173a653b79263527632ba8196a092a032a0b7a8b398b26597a392a390a3b193b573a2735273a65363526052 box27686_16_gram468_run64_eq (box27686_16_gram468_run96_eq)))

def box27686_16_gram468 : Tree 12 := .close 117 0x76939673975376539562635232a063b996b8b37596739753b792769263529621862196a086b963b9b7a895b661a5a675b26592a321a3b573a273827352732173a653b79263527632ba8196a092a032a0b7a8b398b26597a392a390a3b193b573a2735273a65363526052ba81503132a0a94098406320b7a8b39890a380a350a3b193b783a2735273605287a1ba8184715371a03132a0a940984097409140b3a8a67597a387a375a381a390a380a3b193a2735273a073807387a184715371a341a03170315031403132a0a9409140b3a887a381a38493a273a073914375a173a1a471a371537143717031
private theorem box27686_16_gram468_checked : box27686_16_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram464_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram468_run (by decide +kernel)

def box27686_16_gram464 : Tree 12 := .split 9 0x98408073847187a380a387a1a341a031a471 1 7 (-102218280665053) box27686_16_gram465 box27686_16_gram468
private theorem box27686_16_gram464_checked : box27686_16_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram463_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram464_run box27686_16_gram464_left_eq box27686_16_gram464_right_eq box27686_16_gram465_checked box27686_16_gram468_checked

private def box27686_16_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram463_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_16_gram469_run0 : Option (Grid 12) := box27686_16_gram469_run0Rows.map Grid.ofRows
private theorem box27686_16_gram469_run0_eq : (box27686_16_gram463_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_16_gram469_run0 := by decide +kernel

private theorem box27686_16_gram469_run : box27686_16_gram463_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_16_gram469_run0 :=
  box27686_16_gram469_run0_eq

def box27686_16_gram469 : Tree 12 := .close 1 0xa031
private theorem box27686_16_gram469_checked : box27686_16_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram463_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram469_run (by decide +kernel)

def box27686_16_gram463 : Tree 12 := .split 14 0x84934031327084309230981080a391434371a0317031437575a371a3 1 10 (174781544626727) box27686_16_gram464 box27686_16_gram469
theorem box27686_16_gram463_checked : box27686_16_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram462_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram463_run box27686_16_gram463_left_eq box27686_16_gram463_right_eq box27686_16_gram464_checked box27686_16_gram469_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
