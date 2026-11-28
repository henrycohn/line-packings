module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram181_left.bind (run row27686Orientation.signs 2 0x32704375))).map Grid.toRows)
private def box27686_0_gram182_run0 : Option (Grid 12) := box27686_0_gram182_run0Rows.map Grid.ofRows
private theorem box27686_0_gram182_run0_eq : (box27686_0_gram181_left.bind (run row27686Orientation.signs 2 0x32704375)) = box27686_0_gram182_run0 := by decide +kernel

private theorem box27686_0_gram182_run : box27686_0_gram181_left.bind (run row27686Orientation.signs 2 0x32704375) = box27686_0_gram182_run0 :=
  box27686_0_gram182_run0_eq

private def box27686_0_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram182_run0 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram182_left : Option (Grid 12) := box27686_0_gram182_leftRows.map Grid.ofRows
private theorem box27686_0_gram182_left_eq : splitChild? row27686Orientation.signs box27686_0_gram182_run0 0 0 1 7 (-84995899205687) false = box27686_0_gram182_left := by decide +kernel

private def box27686_0_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram182_run0 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram182_right : Option (Grid 12) := box27686_0_gram182_rightRows.map Grid.ofRows
private theorem box27686_0_gram182_right_eq : splitChild? row27686Orientation.signs box27686_0_gram182_run0 0 0 1 7 (-84995899205687) true = box27686_0_gram182_right := by decide +kernel

private def box27686_0_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram182_left.bind (run row27686Orientation.signs 13 0x8793974091409741983170314031327091434371734197317031))).map Grid.toRows)
private def box27686_0_gram183_run0 : Option (Grid 12) := box27686_0_gram183_run0Rows.map Grid.ofRows
private theorem box27686_0_gram183_run0_eq : (box27686_0_gram182_left.bind (run row27686Orientation.signs 13 0x8793974091409741983170314031327091434371734197317031)) = box27686_0_gram183_run0 := by decide +kernel

private theorem box27686_0_gram183_run : box27686_0_gram182_left.bind (run row27686Orientation.signs 13 0x8793974091409741983170314031327091434371734197317031) = box27686_0_gram183_run0 :=
  box27686_0_gram183_run0_eq

private def box27686_0_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram183_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram183_left : Option (Grid 12) := box27686_0_gram183_leftRows.map Grid.ofRows
private theorem box27686_0_gram183_left_eq : splitChild? row27686Orientation.signs box27686_0_gram183_run0 0 0 1 10 (132586579960203) false = box27686_0_gram183_left := by decide +kernel

private def box27686_0_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram183_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram183_right : Option (Grid 12) := box27686_0_gram183_rightRows.map Grid.ofRows
private theorem box27686_0_gram183_right_eq : splitChild? row27686Orientation.signs box27686_0_gram183_run0 0 0 1 10 (132586579960203) true = box27686_0_gram183_right := by decide +kernel

private def box27686_0_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram183_left.bind (run row27686Orientation.signs 17 0x31a7a387718487a387938493a37173a8a3878793987387a19871a34187a3a471a371))).map Grid.toRows)
private def box27686_0_gram184_run0 : Option (Grid 12) := box27686_0_gram184_run0Rows.map Grid.ofRows
private theorem box27686_0_gram184_run0_eq : (box27686_0_gram183_left.bind (run row27686Orientation.signs 17 0x31a7a387718487a387938493a37173a8a3878793987387a19871a34187a3a471a371)) = box27686_0_gram184_run0 := by decide +kernel

private theorem box27686_0_gram184_run : box27686_0_gram183_left.bind (run row27686Orientation.signs 17 0x31a7a387718487a387938493a37173a8a3878793987387a19871a34187a3a471a371) = box27686_0_gram184_run0 :=
  box27686_0_gram184_run0_eq

def box27686_0_gram184 : Tree 12 := .close 17 0x31a7a387718487a387938493a37173a8a3878793987387a19871a34187a3a471a371
private theorem box27686_0_gram184_checked : box27686_0_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram183_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram184_run (by decide +kernel)

private def box27686_0_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram183_right.bind (run row27686Orientation.signs 11 0x87938493984080a384938471a04184a787a3a471a371))).map Grid.toRows)
private def box27686_0_gram185_run0 : Option (Grid 12) := box27686_0_gram185_run0Rows.map Grid.ofRows
private theorem box27686_0_gram185_run0_eq : (box27686_0_gram183_right.bind (run row27686Orientation.signs 11 0x87938493984080a384938471a04184a787a3a471a371)) = box27686_0_gram185_run0 := by decide +kernel

private theorem box27686_0_gram185_run : box27686_0_gram183_right.bind (run row27686Orientation.signs 11 0x87938493984080a384938471a04184a787a3a471a371) = box27686_0_gram185_run0 :=
  box27686_0_gram185_run0_eq

private def box27686_0_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram185_run0 0 0 1 10 (144484250148832) false).map Grid.toRows)
private def box27686_0_gram185_left : Option (Grid 12) := box27686_0_gram185_leftRows.map Grid.ofRows
private theorem box27686_0_gram185_left_eq : splitChild? row27686Orientation.signs box27686_0_gram185_run0 0 0 1 10 (144484250148832) false = box27686_0_gram185_left := by decide +kernel

private def box27686_0_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram185_run0 0 0 1 10 (144484250148832) true).map Grid.toRows)
private def box27686_0_gram185_right : Option (Grid 12) := box27686_0_gram185_rightRows.map Grid.ofRows
private theorem box27686_0_gram185_right_eq : splitChild? row27686Orientation.signs box27686_0_gram185_run0 0 0 1 10 (144484250148832) true = box27686_0_gram185_right := by decide +kernel

private def box27686_0_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram185_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273a341a4903270b3a9b398b794709497a390a3a983b78398735371a341a041a490a940b39887a375a3a9839873a341a041984084a787a380a375a1a471a051a341))).map Grid.toRows)
private def box27686_0_gram186_run0 : Option (Grid 12) := box27686_0_gram186_run0Rows.map Grid.ofRows
private theorem box27686_0_gram186_run0_eq : (box27686_0_gram185_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273a341a4903270b3a9b398b794709497a390a3a983b78398735371a341a041a490a940b39887a375a3a9839873a341a041984084a787a380a375a1a471a051a341)) = box27686_0_gram186_run0 := by decide +kernel

private def box27686_0_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram186_run0.bind (run row27686Orientation.signs 5 0x52b6b2a3b573a2735273))).map Grid.toRows)
private def box27686_0_gram186_run32 : Option (Grid 12) := box27686_0_gram186_run32Rows.map Grid.ofRows
private theorem box27686_0_gram186_run32_eq : (box27686_0_gram186_run0.bind (run row27686Orientation.signs 5 0x52b6b2a3b573a2735273)) = box27686_0_gram186_run32 := by decide +kernel

private theorem box27686_0_gram186_run : box27686_0_gram185_left.bind (run row27686Orientation.signs 37 0x52b6b2a3b573a2735273a341a4903270b3a9b398b794709497a390a3a983b78398735371a341a041a490a940b39887a375a3a9839873a341a041984084a787a380a375a1a471a051a341) = box27686_0_gram186_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b2a3b573a2735273a341a4903270b3a9b398b794709497a390a3a983b78398735371a341a041a490a940b39887a375a3a9839873a341a041984084a787a380a375a1a471a051a341 box27686_0_gram186_run0_eq (box27686_0_gram186_run32_eq)

def box27686_0_gram186 : Tree 12 := .close 37 0x52b6b2a3b573a2735273a341a4903270b3a9b398b794709497a390a3a983b78398735371a341a041a490a940b39887a375a3a9839873a341a041984084a787a380a375a1a471a051a341
private theorem box27686_0_gram186_checked : box27686_0_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram185_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram186_run (by decide +kernel)

private def box27686_0_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram185_right.bind (run row27686Orientation.signs 32 0xb794b783a0519731503142a0a94091403210b398908398732173809153719731321087a375a380a3a983a2732173a341a041504198402130321084a787a3217375a154a1a471a371a0512130))).map Grid.toRows)
private def box27686_0_gram187_run0 : Option (Grid 12) := box27686_0_gram187_run0Rows.map Grid.ofRows
private theorem box27686_0_gram187_run0_eq : (box27686_0_gram185_right.bind (run row27686Orientation.signs 32 0xb794b783a0519731503142a0a94091403210b398908398732173809153719731321087a375a380a3a983a2732173a341a041504198402130321084a787a3217375a154a1a471a371a0512130)) = box27686_0_gram187_run0 := by decide +kernel

private def box27686_0_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram187_run0.bind (run row27686Orientation.signs 6 0xb794b783a0519731503142a0))).map Grid.toRows)
private def box27686_0_gram187_run32 : Option (Grid 12) := box27686_0_gram187_run32Rows.map Grid.ofRows
private theorem box27686_0_gram187_run32_eq : (box27686_0_gram187_run0.bind (run row27686Orientation.signs 6 0xb794b783a0519731503142a0)) = box27686_0_gram187_run32 := by decide +kernel

private theorem box27686_0_gram187_run : box27686_0_gram185_right.bind (run row27686Orientation.signs 38 0xb794b783a0519731503142a0a94091403210b398908398732173809153719731321087a375a380a3a983a2732173a341a041504198402130321084a787a3217375a154a1a471a371a0512130) = box27686_0_gram187_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb794b783a0519731503142a0a94091403210b398908398732173809153719731321087a375a380a3a983a2732173a341a041504198402130321084a787a3217375a154a1a471a371a0512130 box27686_0_gram187_run0_eq (box27686_0_gram187_run32_eq)

private def box27686_0_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram187_run32 0 0 1 7 (-96893569394316) false).map Grid.toRows)
private def box27686_0_gram187_left : Option (Grid 12) := box27686_0_gram187_leftRows.map Grid.ofRows
private theorem box27686_0_gram187_left_eq : splitChild? row27686Orientation.signs box27686_0_gram187_run32 0 0 1 7 (-96893569394316) false = box27686_0_gram187_left := by decide +kernel

private def box27686_0_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram187_run32 0 0 1 7 (-96893569394316) true).map Grid.toRows)
private def box27686_0_gram187_right : Option (Grid 12) := box27686_0_gram187_rightRows.map Grid.ofRows
private theorem box27686_0_gram187_right_eq : splitChild? row27686Orientation.signs box27686_0_gram187_run32 0 0 1 7 (-96893569394316) true = box27686_0_gram187_right := by decide +kernel

private def box27686_0_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram187_left.bind (run row27686Orientation.signs 32 0x52b6b29492a3a983b573a27392735273b7925371a34192a0a49042703270a9409740b39842a7b485b26585a4b79497a375a392a390a38493a9839873b5738573a2739273527375a154a18571a471a371537143718741734197317031))).map Grid.toRows)
private def box27686_0_gram188_run0 : Option (Grid 12) := box27686_0_gram188_run0Rows.map Grid.ofRows
private theorem box27686_0_gram188_run0_eq : (box27686_0_gram187_left.bind (run row27686Orientation.signs 32 0x52b6b29492a3a983b573a27392735273b7925371a34192a0a49042703270a9409740b39842a7b485b26585a4b79497a375a392a390a38493a9839873b5738573a2739273527375a154a18571a471a371537143718741734197317031)) = box27686_0_gram188_run0 := by decide +kernel

private def box27686_0_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram188_run0.bind (run row27686Orientation.signs 14 0x52b6b29492a3a983b573a27392735273b7925371a34192a0a4904270))).map Grid.toRows)
private def box27686_0_gram188_run32 : Option (Grid 12) := box27686_0_gram188_run32Rows.map Grid.ofRows
private theorem box27686_0_gram188_run32_eq : (box27686_0_gram188_run0.bind (run row27686Orientation.signs 14 0x52b6b29492a3a983b573a27392735273b7925371a34192a0a4904270)) = box27686_0_gram188_run32 := by decide +kernel

private theorem box27686_0_gram188_run : box27686_0_gram187_left.bind (run row27686Orientation.signs 46 0x52b6b29492a3a983b573a27392735273b7925371a34192a0a49042703270a9409740b39842a7b485b26585a4b79497a375a392a390a38493a9839873b5738573a2739273527375a154a18571a471a371537143718741734197317031) = box27686_0_gram188_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b29492a3a983b573a27392735273b7925371a34192a0a49042703270a9409740b39842a7b485b26585a4b79497a375a392a390a38493a9839873b5738573a2739273527375a154a18571a471a371537143718741734197317031 box27686_0_gram188_run0_eq (box27686_0_gram188_run32_eq)

def box27686_0_gram188 : Tree 12 := .close 46 0x52b6b29492a3a983b573a27392735273b7925371a34192a0a49042703270a9409740b39842a7b485b26585a4b79497a375a392a390a38493a9839873b5738573a2739273527375a154a18571a471a371537143718741734197317031
private theorem box27686_0_gram188_checked : box27686_0_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram188_run (by decide +kernel)

private def box27686_0_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram187_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a2735273ba323210b398b2659873b5735273217375a1a37153717341))).map Grid.toRows)
private def box27686_0_gram189_run0 : Option (Grid 12) := box27686_0_gram189_run0Rows.map Grid.ofRows
private theorem box27686_0_gram189_run0_eq : (box27686_0_gram187_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a2735273ba323210b398b2659873b5735273217375a1a37153717341)) = box27686_0_gram189_run0 := by decide +kernel

private theorem box27686_0_gram189_run : box27686_0_gram187_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a2735273ba323210b398b2659873b5735273217375a1a37153717341) = box27686_0_gram189_run0 :=
  box27686_0_gram189_run0_eq

def box27686_0_gram189 : Tree 12 := .close 17 0x52b6b2a3b573a2735273ba323210b398b2659873b5735273217375a1a37153717341
private theorem box27686_0_gram189_checked : box27686_0_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram189_run (by decide +kernel)

def box27686_0_gram187 : Tree 12 := .split 38 0xb794b783a0519731503142a0a94091403210b398908398732173809153719731321087a375a380a3a983a2732173a341a041504198402130321084a787a3217375a154a1a471a371a0512130 1 7 (-96893569394316) box27686_0_gram188 box27686_0_gram189
private theorem box27686_0_gram187_checked : box27686_0_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram185_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram187_run box27686_0_gram187_left_eq box27686_0_gram187_right_eq box27686_0_gram188_checked box27686_0_gram189_checked

def box27686_0_gram185 : Tree 12 := .split 11 0x87938493984080a384938471a04184a787a3a471a371 1 10 (144484250148832) box27686_0_gram186 box27686_0_gram187
private theorem box27686_0_gram185_checked : box27686_0_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram183_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram185_run box27686_0_gram185_left_eq box27686_0_gram185_right_eq box27686_0_gram186_checked box27686_0_gram187_checked

def box27686_0_gram183 : Tree 12 := .split 13 0x8793974091409741983170314031327091434371734197317031 1 10 (132586579960203) box27686_0_gram184 box27686_0_gram185
private theorem box27686_0_gram183_checked : box27686_0_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram182_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram183_run box27686_0_gram183_left_eq box27686_0_gram183_right_eq box27686_0_gram184_checked box27686_0_gram185_checked

private def box27686_0_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram182_right.bind (run row27686Orientation.signs 32 0x8793a2732173615270329031213032105273917321739740213032102173703298715371503197402130321075a32173703253712130321075a321732130321021735371974191402130321075a321737031403192302130321087a32173914375a1a37143717341))).map Grid.toRows)
private def box27686_0_gram190_run0 : Option (Grid 12) := box27686_0_gram190_run0Rows.map Grid.ofRows
private theorem box27686_0_gram190_run0_eq : (box27686_0_gram182_right.bind (run row27686Orientation.signs 32 0x8793a2732173615270329031213032105273917321739740213032102173703298715371503197402130321075a32173703253712130321075a321732130321021735371974191402130321075a321737031403192302130321087a32173914375a1a37143717341)) = box27686_0_gram190_run0 := by decide +kernel

private def box27686_0_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram190_run0.bind (run row27686Orientation.signs 20 0x8793a273217361527032903121303210527391732173974021303210217370329871537150319740))).map Grid.toRows)
private def box27686_0_gram190_run32 : Option (Grid 12) := box27686_0_gram190_run32Rows.map Grid.ofRows
private theorem box27686_0_gram190_run32_eq : (box27686_0_gram190_run0.bind (run row27686Orientation.signs 20 0x8793a273217361527032903121303210527391732173974021303210217370329871537150319740)) = box27686_0_gram190_run32 := by decide +kernel

private theorem box27686_0_gram190_run : box27686_0_gram182_right.bind (run row27686Orientation.signs 52 0x8793a2732173615270329031213032105273917321739740213032102173703298715371503197402130321075a32173703253712130321075a321732130321021735371974191402130321075a321737031403192302130321087a32173914375a1a37143717341) = box27686_0_gram190_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x8793a2732173615270329031213032105273917321739740213032102173703298715371503197402130321075a32173703253712130321075a321732130321021735371974191402130321075a321737031403192302130321087a32173914375a1a37143717341 box27686_0_gram190_run0_eq (box27686_0_gram190_run32_eq)

private def box27686_0_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram190_run32 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram190_left : Option (Grid 12) := box27686_0_gram190_leftRows.map Grid.ofRows
private theorem box27686_0_gram190_left_eq : splitChild? row27686Orientation.signs box27686_0_gram190_run32 0 0 1 10 (132586579960203) false = box27686_0_gram190_left := by decide +kernel

private def box27686_0_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram190_run32 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram190_right : Option (Grid 12) := box27686_0_gram190_rightRows.map Grid.ofRows
private theorem box27686_0_gram190_right_eq : splitChild? row27686Orientation.signs box27686_0_gram190_run32 0 0 1 10 (132586579960203) true = box27686_0_gram190_right := by decide +kernel

private def box27686_0_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram190_left.bind (run row27686Orientation.signs 32 0x76919671976176219740914021309610321096b861a591732173769260527032a62186212130321086b961a59873a2738273527321735073967287a175a197319031a62197409140213092103210))).map Grid.toRows)
private def box27686_0_gram191_run0 : Option (Grid 12) := box27686_0_gram191_run0Rows.map Grid.ofRows
private theorem box27686_0_gram191_run0_eq : (box27686_0_gram190_left.bind (run row27686Orientation.signs 32 0x76919671976176219740914021309610321096b861a591732173769260527032a62186212130321086b961a59873a2738273527321735073967287a175a197319031a62197409140213092103210)) = box27686_0_gram191_run0 := by decide +kernel

private def box27686_0_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram191_run0.bind (run row27686Orientation.signs 7 0x7691967197617621974091402130))).map Grid.toRows)
private def box27686_0_gram191_run32 : Option (Grid 12) := box27686_0_gram191_run32Rows.map Grid.ofRows
private theorem box27686_0_gram191_run32_eq : (box27686_0_gram191_run0.bind (run row27686Orientation.signs 7 0x7691967197617621974091402130)) = box27686_0_gram191_run32 := by decide +kernel

private theorem box27686_0_gram191_run : box27686_0_gram190_left.bind (run row27686Orientation.signs 39 0x76919671976176219740914021309610321096b861a591732173769260527032a62186212130321086b961a59873a2738273527321735073967287a175a197319031a62197409140213092103210) = box27686_0_gram191_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x76919671976176219740914021309610321096b861a591732173769260527032a62186212130321086b961a59873a2738273527321735073967287a175a197319031a62197409140213092103210 box27686_0_gram191_run0_eq (box27686_0_gram191_run32_eq)

def box27686_0_gram191 : Tree 12 := .close 39 0x76919671976176219740914021309610321096b861a591732173769260527032a62186212130321086b961a59873a2738273527321735073967287a175a197319031a62197409140213092103210
private theorem box27686_0_gram191_checked : box27686_0_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram190_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram191_run (by decide +kernel)

private def box27686_0_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram190_right.bind (run row27686Orientation.signs 17 0x649396736472637276919671762161a57692967297314231a621921061a5a273a371))).map Grid.toRows)
private def box27686_0_gram192_run0 : Option (Grid 12) := box27686_0_gram192_run0Rows.map Grid.ofRows
private theorem box27686_0_gram192_run0_eq : (box27686_0_gram190_right.bind (run row27686Orientation.signs 17 0x649396736472637276919671762161a57692967297314231a621921061a5a273a371)) = box27686_0_gram192_run0 := by decide +kernel

private theorem box27686_0_gram192_run : box27686_0_gram190_right.bind (run row27686Orientation.signs 17 0x649396736472637276919671762161a57692967297314231a621921061a5a273a371) = box27686_0_gram192_run0 :=
  box27686_0_gram192_run0_eq

def box27686_0_gram192 : Tree 12 := .close 17 0x649396736472637276919671762161a57692967297314231a621921061a5a273a371
private theorem box27686_0_gram192_checked : box27686_0_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram190_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram192_run (by decide +kernel)

def box27686_0_gram190 : Tree 12 := .split 52 0x8793a2732173615270329031213032105273917321739740213032102173703298715371503197402130321075a32173703253712130321075a321732130321021735371974191402130321075a321737031403192302130321087a32173914375a1a37143717341 1 10 (132586579960203) box27686_0_gram191 box27686_0_gram192
private theorem box27686_0_gram190_checked : box27686_0_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram182_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram190_run box27686_0_gram190_left_eq box27686_0_gram190_right_eq box27686_0_gram191_checked box27686_0_gram192_checked

def box27686_0_gram182 : Tree 12 := .split 2 0x32704375 1 7 (-84995899205687) box27686_0_gram183 box27686_0_gram190
theorem box27686_0_gram182_checked : box27686_0_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram181_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram182_run box27686_0_gram182_left_eq box27686_0_gram182_right_eq box27686_0_gram183_checked box27686_0_gram190_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
