module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram401_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_20_gram409_run0 : Option (Grid 12) := box27686_20_gram409_run0Rows.map Grid.ofRows
private theorem box27686_20_gram409_run0_eq : (box27686_20_gram401_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_20_gram409_run0 := by decide +kernel

private theorem box27686_20_gram409_run : box27686_20_gram401_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_20_gram409_run0 :=
  box27686_20_gram409_run0_eq

private def box27686_20_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram409_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram409_left : Option (Grid 12) := box27686_20_gram409_leftRows.map Grid.ofRows
private theorem box27686_20_gram409_left_eq : splitChild? row27686Orientation.signs box27686_20_gram409_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram409_left := by decide +kernel

private def box27686_20_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram409_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram409_right : Option (Grid 12) := box27686_20_gram409_rightRows.map Grid.ofRows
private theorem box27686_20_gram409_right_eq : splitChild? row27686Orientation.signs box27686_20_gram409_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram409_right := by decide +kernel

private def box27686_20_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram409_left.bind (run row27686Orientation.signs 17 0xa940984097408493987184714031974087a38473a0738073a471a371437197417031))).map Grid.toRows)
private def box27686_20_gram410_run0 : Option (Grid 12) := box27686_20_gram410_run0Rows.map Grid.ofRows
private theorem box27686_20_gram410_run0_eq : (box27686_20_gram409_left.bind (run row27686Orientation.signs 17 0xa940984097408493987184714031974087a38473a0738073a471a371437197417031)) = box27686_20_gram410_run0 := by decide +kernel

private theorem box27686_20_gram410_run : box27686_20_gram409_left.bind (run row27686Orientation.signs 17 0xa940984097408493987184714031974087a38473a0738073a471a371437197417031) = box27686_20_gram410_run0 :=
  box27686_20_gram410_run0_eq

private def box27686_20_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram410_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram410_left : Option (Grid 12) := box27686_20_gram410_leftRows.map Grid.ofRows
private theorem box27686_20_gram410_left_eq : splitChild? row27686Orientation.signs box27686_20_gram410_run0 0 0 1 10 (150397822255976) false = box27686_20_gram410_left := by decide +kernel

private def box27686_20_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram410_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram410_right : Option (Grid 12) := box27686_20_gram410_rightRows.map Grid.ofRows
private theorem box27686_20_gram410_right_eq : splitChild? row27686Orientation.signs box27686_20_gram410_run0 0 0 1 10 (150397822255976) true = box27686_20_gram410_right := by decide +kernel

private def box27686_20_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram410_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_20_gram411_run0 : Option (Grid 12) := box27686_20_gram411_run0Rows.map Grid.ofRows
private theorem box27686_20_gram411_run0_eq : (box27686_20_gram410_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_20_gram411_run0 := by decide +kernel

private theorem box27686_20_gram411_run : box27686_20_gram410_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_20_gram411_run0 :=
  box27686_20_gram411_run0_eq

private def box27686_20_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram411_run0 0 0 3 7 (-12112793863356) false).map Grid.toRows)
private def box27686_20_gram411_left : Option (Grid 12) := box27686_20_gram411_leftRows.map Grid.ofRows
private theorem box27686_20_gram411_left_eq : splitChild? row27686Orientation.signs box27686_20_gram411_run0 0 0 3 7 (-12112793863356) false = box27686_20_gram411_left := by decide +kernel

private def box27686_20_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram411_run0 0 0 3 7 (-12112793863356) true).map Grid.toRows)
private def box27686_20_gram411_right : Option (Grid 12) := box27686_20_gram411_rightRows.map Grid.ofRows
private theorem box27686_20_gram411_right_eq : splitChild? row27686Orientation.signs box27686_20_gram411_run0 0 0 3 7 (-12112793863356) true = box27686_20_gram411_right := by decide +kernel

private def box27686_20_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram411_left.bind (run row27686Orientation.signs 32 0xb273b753b562b732b3a9a9b8b7a8b2a8b375b265b5738273ba81b781a940b398b198b7948793b193978390839873a2735273917381738073a041403132709740b39887a387939873a0739073a371537143717031))).map Grid.toRows)
private def box27686_20_gram412_run0 : Option (Grid 12) := box27686_20_gram412_run0Rows.map Grid.ofRows
private theorem box27686_20_gram412_run0_eq : (box27686_20_gram411_left.bind (run row27686Orientation.signs 32 0xb273b753b562b732b3a9a9b8b7a8b2a8b375b265b5738273ba81b781a940b398b198b7948793b193978390839873a2735273917381738073a041403132709740b39887a387939873a0739073a371537143717031)) = box27686_20_gram412_run0 := by decide +kernel

private def box27686_20_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram412_run0.bind (run row27686Orientation.signs 10 0xb273b753b562b732b3a9a9b8b7a8b2a8b375b265))).map Grid.toRows)
private def box27686_20_gram412_run32 : Option (Grid 12) := box27686_20_gram412_run32Rows.map Grid.ofRows
private theorem box27686_20_gram412_run32_eq : (box27686_20_gram412_run0.bind (run row27686Orientation.signs 10 0xb273b753b562b732b3a9a9b8b7a8b2a8b375b265)) = box27686_20_gram412_run32 := by decide +kernel

private theorem box27686_20_gram412_run : box27686_20_gram411_left.bind (run row27686Orientation.signs 42 0xb273b753b562b732b3a9a9b8b7a8b2a8b375b265b5738273ba81b781a940b398b198b7948793b193978390839873a2735273917381738073a041403132709740b39887a387939873a0739073a371537143717031) = box27686_20_gram412_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb273b753b562b732b3a9a9b8b7a8b2a8b375b265b5738273ba81b781a940b398b198b7948793b193978390839873a2735273917381738073a041403132709740b39887a387939873a0739073a371537143717031 box27686_20_gram412_run0_eq (box27686_20_gram412_run32_eq)

def box27686_20_gram412 : Tree 12 := .close 42 0xb273b753b562b732b3a9a9b8b7a8b2a8b375b265b5738273ba81b781a940b398b198b7948793b193978390839873a2735273917381738073a041403132709740b39887a387939873a0739073a371537143717031
private theorem box27686_20_gram412_checked : box27686_20_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram411_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram412_run (by decide +kernel)

private def box27686_20_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram411_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b2a8b265b5738273ba81b398b198b7948793b193b78397839873a2735273917381739740b39887a387939873a371537170313270))).map Grid.toRows)
private def box27686_20_gram413_run0 : Option (Grid 12) := box27686_20_gram413_run0Rows.map Grid.ofRows
private theorem box27686_20_gram413_run0_eq : (box27686_20_gram411_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b2a8b265b5738273ba81b398b198b7948793b193b78397839873a2735273917381739740b39887a387939873a371537170313270)) = box27686_20_gram413_run0 := by decide +kernel

private theorem box27686_20_gram413_run : box27686_20_gram411_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b2a8b265b5738273ba81b398b198b7948793b193b78397839873a2735273917381739740b39887a387939873a371537170313270) = box27686_20_gram413_run0 :=
  box27686_20_gram413_run0_eq

def box27686_20_gram413 : Tree 12 := .close 32 0x52b6b573b273b732b781b7a8b2a8b265b5738273ba81b398b198b7948793b193b78397839873a2735273917381739740b39887a387939873a371537170313270
private theorem box27686_20_gram413_checked : box27686_20_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram411_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram413_run (by decide +kernel)

def box27686_20_gram411 : Tree 12 := .split 2 0x75a1a471 3 7 (-12112793863356) box27686_20_gram412 box27686_20_gram413
private theorem box27686_20_gram411_checked : box27686_20_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram410_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram411_run box27686_20_gram411_left_eq box27686_20_gram411_right_eq box27686_20_gram412_checked box27686_20_gram413_checked

private def box27686_20_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram410_right.bind (run row27686Orientation.signs 21 0xb7a8ba81b193b783b3989873817387a375a3879391735371a3419740914090a3a98375a1a471a371a041))).map Grid.toRows)
private def box27686_20_gram414_run0 : Option (Grid 12) := box27686_20_gram414_run0Rows.map Grid.ofRows
private theorem box27686_20_gram414_run0_eq : (box27686_20_gram410_right.bind (run row27686Orientation.signs 21 0xb7a8ba81b193b783b3989873817387a375a3879391735371a3419740914090a3a98375a1a471a371a041)) = box27686_20_gram414_run0 := by decide +kernel

private theorem box27686_20_gram414_run : box27686_20_gram410_right.bind (run row27686Orientation.signs 21 0xb7a8ba81b193b783b3989873817387a375a3879391735371a3419740914090a3a98375a1a471a371a041) = box27686_20_gram414_run0 :=
  box27686_20_gram414_run0_eq

private def box27686_20_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram414_run0 0 0 3 7 (-12112793863356) false).map Grid.toRows)
private def box27686_20_gram414_left : Option (Grid 12) := box27686_20_gram414_leftRows.map Grid.ofRows
private theorem box27686_20_gram414_left_eq : splitChild? row27686Orientation.signs box27686_20_gram414_run0 0 0 3 7 (-12112793863356) false = box27686_20_gram414_left := by decide +kernel

private def box27686_20_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram414_run0 0 0 3 7 (-12112793863356) true).map Grid.toRows)
private def box27686_20_gram414_right : Option (Grid 12) := box27686_20_gram414_rightRows.map Grid.ofRows
private theorem box27686_20_gram414_right_eq : splitChild? row27686Orientation.signs box27686_20_gram414_run0 0 0 3 7 (-12112793863356) true = box27686_20_gram414_right := by decide +kernel

private def box27686_20_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram414_left.bind (run row27686Orientation.signs 30 0xb753b562b732b3a9a9b8b7a8b2a8b398b2659873b573a27382735273ba81b78153713270a940b7a8b398b19887a375a38793b193987391738173a371))).map Grid.toRows)
private def box27686_20_gram415_run0 : Option (Grid 12) := box27686_20_gram415_run0Rows.map Grid.ofRows
private theorem box27686_20_gram415_run0_eq : (box27686_20_gram414_left.bind (run row27686Orientation.signs 30 0xb753b562b732b3a9a9b8b7a8b2a8b398b2659873b573a27382735273ba81b78153713270a940b7a8b398b19887a375a38793b193987391738173a371)) = box27686_20_gram415_run0 := by decide +kernel

private theorem box27686_20_gram415_run : box27686_20_gram414_left.bind (run row27686Orientation.signs 30 0xb753b562b732b3a9a9b8b7a8b2a8b398b2659873b573a27382735273ba81b78153713270a940b7a8b398b19887a375a38793b193987391738173a371) = box27686_20_gram415_run0 :=
  box27686_20_gram415_run0_eq

def box27686_20_gram415 : Tree 12 := .close 30 0xb753b562b732b3a9a9b8b7a8b2a8b398b2659873b573a27382735273ba81b78153713270a940b7a8b398b19887a375a38793b193987391738173a371
private theorem box27686_20_gram415_checked : box27686_20_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram414_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram415_run (by decide +kernel)

private def box27686_20_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram414_right.bind (run row27686Orientation.signs 32 0x73b5b795b573b562b73295b8b7a8b2a8b398b26587939873b57395738573a27382735273ba32857132709740b7a8b398b26587a375a387939873b573a2735273a371537170313270))).map Grid.toRows)
private def box27686_20_gram416_run0 : Option (Grid 12) := box27686_20_gram416_run0Rows.map Grid.ofRows
private theorem box27686_20_gram416_run0_eq : (box27686_20_gram414_right.bind (run row27686Orientation.signs 32 0x73b5b795b573b562b73295b8b7a8b2a8b398b26587939873b57395738573a27382735273ba32857132709740b7a8b398b26587a375a387939873b573a2735273a371537170313270)) = box27686_20_gram416_run0 := by decide +kernel

private def box27686_20_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram416_run0.bind (run row27686Orientation.signs 4 0x73b5b795b573b562))).map Grid.toRows)
private def box27686_20_gram416_run32 : Option (Grid 12) := box27686_20_gram416_run32Rows.map Grid.ofRows
private theorem box27686_20_gram416_run32_eq : (box27686_20_gram416_run0.bind (run row27686Orientation.signs 4 0x73b5b795b573b562)) = box27686_20_gram416_run32 := by decide +kernel

private theorem box27686_20_gram416_run : box27686_20_gram414_right.bind (run row27686Orientation.signs 36 0x73b5b795b573b562b73295b8b7a8b2a8b398b26587939873b57395738573a27382735273ba32857132709740b7a8b398b26587a375a387939873b573a2735273a371537170313270) = box27686_20_gram416_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x73b5b795b573b562b73295b8b7a8b2a8b398b26587939873b57395738573a27382735273ba32857132709740b7a8b398b26587a375a387939873b573a2735273a371537170313270 box27686_20_gram416_run0_eq (box27686_20_gram416_run32_eq)

def box27686_20_gram416 : Tree 12 := .close 36 0x73b5b795b573b562b73295b8b7a8b2a8b398b26587939873b57395738573a27382735273ba32857132709740b7a8b398b26587a375a387939873b573a2735273a371537170313270
private theorem box27686_20_gram416_checked : box27686_20_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram414_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram416_run (by decide +kernel)

def box27686_20_gram414 : Tree 12 := .split 21 0xb7a8ba81b193b783b3989873817387a375a3879391735371a3419740914090a3a98375a1a471a371a041 3 7 (-12112793863356) box27686_20_gram415 box27686_20_gram416
private theorem box27686_20_gram414_checked : box27686_20_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram414_run box27686_20_gram414_left_eq box27686_20_gram414_right_eq box27686_20_gram415_checked box27686_20_gram416_checked

def box27686_20_gram410 : Tree 12 := .split 17 0xa940984097408493987184714031974087a38473a0738073a471a371437197417031 1 10 (150397822255976) box27686_20_gram411 box27686_20_gram414
private theorem box27686_20_gram410_checked : box27686_20_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram409_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram410_run box27686_20_gram410_left_eq box27686_20_gram410_right_eq box27686_20_gram411_checked box27686_20_gram414_checked

private def box27686_20_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram409_right.bind (run row27686Orientation.signs 18 0x984084939273847198314031327087a38473a0738073914387a1a3715371437197417031))).map Grid.toRows)
private def box27686_20_gram417_run0 : Option (Grid 12) := box27686_20_gram417_run0Rows.map Grid.ofRows
private theorem box27686_20_gram417_run0_eq : (box27686_20_gram409_right.bind (run row27686Orientation.signs 18 0x984084939273847198314031327087a38473a0738073914387a1a3715371437197417031)) = box27686_20_gram417_run0 := by decide +kernel

private theorem box27686_20_gram417_run : box27686_20_gram409_right.bind (run row27686Orientation.signs 18 0x984084939273847198314031327087a38473a0738073914387a1a3715371437197417031) = box27686_20_gram417_run0 :=
  box27686_20_gram417_run0_eq

private def box27686_20_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram417_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram417_left : Option (Grid 12) := box27686_20_gram417_leftRows.map Grid.ofRows
private theorem box27686_20_gram417_left_eq : splitChild? row27686Orientation.signs box27686_20_gram417_run0 0 0 1 10 (150397822255976) false = box27686_20_gram417_left := by decide +kernel

private def box27686_20_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram417_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram417_right : Option (Grid 12) := box27686_20_gram417_rightRows.map Grid.ofRows
private theorem box27686_20_gram417_right_eq : splitChild? row27686Orientation.signs box27686_20_gram417_run0 0 0 1 10 (150397822255976) true = box27686_20_gram417_right := by decide +kernel

private def box27686_20_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram417_left.bind (run row27686Orientation.signs 10 0x87939740632075a3605253715273507375a1a471))).map Grid.toRows)
private def box27686_20_gram418_run0 : Option (Grid 12) := box27686_20_gram418_run0Rows.map Grid.ofRows
private theorem box27686_20_gram418_run0_eq : (box27686_20_gram417_left.bind (run row27686Orientation.signs 10 0x87939740632075a3605253715273507375a1a471)) = box27686_20_gram418_run0 := by decide +kernel

private theorem box27686_20_gram418_run : box27686_20_gram417_left.bind (run row27686Orientation.signs 10 0x87939740632075a3605253715273507375a1a471) = box27686_20_gram418_run0 :=
  box27686_20_gram418_run0_eq

private def box27686_20_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram418_run0 0 0 3 7 (-12112793863356) false).map Grid.toRows)
private def box27686_20_gram418_left : Option (Grid 12) := box27686_20_gram418_leftRows.map Grid.ofRows
private theorem box27686_20_gram418_left_eq : splitChild? row27686Orientation.signs box27686_20_gram418_run0 0 0 3 7 (-12112793863356) false = box27686_20_gram418_left := by decide +kernel

private def box27686_20_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram418_run0 0 0 3 7 (-12112793863356) true).map Grid.toRows)
private def box27686_20_gram418_right : Option (Grid 12) := box27686_20_gram418_rightRows.map Grid.ofRows
private theorem box27686_20_gram418_right_eq : splitChild? row27686Orientation.signs box27686_20_gram418_run0 0 0 3 7 (-12112793863356) true = box27686_20_gram418_right := by decide +kernel

private def box27686_20_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram418_left.bind (run row27686Orientation.signs 32 0x7693967397537632769163b996b895b696a5b375b573b792a621862192a0a9409740961086b9a9b896b8b7a895b661a5b2659283b5738273ba32a62186219610b39861a5b2658793b78390839873b5739173817363526052a05180415031a6219740b39861a5b79487938493b783978398739573a27382735273217380735073a6536352537140313270974087a375a387935273a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram419_run0 : Option (Grid 12) := box27686_20_gram419_run0Rows.map Grid.ofRows
private theorem box27686_20_gram419_run0_eq : (box27686_20_gram418_left.bind (run row27686Orientation.signs 32 0x7693967397537632769163b996b895b696a5b375b573b792a621862192a0a9409740961086b9a9b896b8b7a895b661a5b2659283b5738273ba32a62186219610b39861a5b2658793b78390839873b5739173817363526052a05180415031a6219740b39861a5b79487938493b783978398739573a27382735273217380735073a6536352537140313270974087a375a387935273a3715371437170313270)) = box27686_20_gram419_run0 := by decide +kernel

private def box27686_20_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram419_run0.bind (run row27686Orientation.signs 32 0x7693967397537632769163b996b895b696a5b375b573b792a621862192a0a9409740961086b9a9b896b8b7a895b661a5b2659283b5738273ba32a62186219610b39861a5b2658793b78390839873b5739173817363526052a05180415031))).map Grid.toRows)
private def box27686_20_gram419_run32 : Option (Grid 12) := box27686_20_gram419_run32Rows.map Grid.ofRows
private theorem box27686_20_gram419_run32_eq : (box27686_20_gram419_run0.bind (run row27686Orientation.signs 32 0x7693967397537632769163b996b895b696a5b375b573b792a621862192a0a9409740961086b9a9b896b8b7a895b661a5b2659283b5738273ba32a62186219610b39861a5b2658793b78390839873b5739173817363526052a05180415031)) = box27686_20_gram419_run32 := by decide +kernel

private def box27686_20_gram419_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram419_run32.bind (run row27686Orientation.signs 15 0x7693967397537632769163b996b895b696a5b375b573b792a621862192a0))).map Grid.toRows)
private def box27686_20_gram419_run64 : Option (Grid 12) := box27686_20_gram419_run64Rows.map Grid.ofRows
private theorem box27686_20_gram419_run64_eq : (box27686_20_gram419_run32.bind (run row27686Orientation.signs 15 0x7693967397537632769163b996b895b696a5b375b573b792a621862192a0)) = box27686_20_gram419_run64 := by decide +kernel

private theorem box27686_20_gram419_run : box27686_20_gram418_left.bind (run row27686Orientation.signs 79 0x7693967397537632769163b996b895b696a5b375b573b792a621862192a0a9409740961086b9a9b896b8b7a895b661a5b2659283b5738273ba32a62186219610b39861a5b2658793b78390839873b5739173817363526052a05180415031a6219740b39861a5b79487938493b783978398739573a27382735273217380735073a6536352537140313270974087a375a387935273a3715371437170313270) = box27686_20_gram419_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x7693967397537632769163b996b895b696a5b375b573b792a621862192a0a9409740961086b9a9b896b8b7a895b661a5b2659283b5738273ba32a62186219610b39861a5b2658793b78390839873b5739173817363526052a05180415031a6219740b39861a5b79487938493b783978398739573a27382735273217380735073a6536352537140313270974087a375a387935273a3715371437170313270 box27686_20_gram419_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x7693967397537632769163b996b895b696a5b375b573b792a621862192a0a9409740961086b9a9b896b8b7a895b661a5b2659283b5738273ba32a62186219610b39861a5b2658793b78390839873b5739173817363526052a05180415031 box27686_20_gram419_run32_eq (box27686_20_gram419_run64_eq))

def box27686_20_gram419 : Tree 12 := .close 79 0x7693967397537632769163b996b895b696a5b375b573b792a621862192a0a9409740961086b9a9b896b8b7a895b661a5b2659283b5738273ba32a62186219610b39861a5b2658793b78390839873b5739173817363526052a05180415031a6219740b39861a5b79487938493b783978398739573a27382735273217380735073a6536352537140313270974087a375a387935273a3715371437170313270
private theorem box27686_20_gram419_checked : box27686_20_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram418_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram419_run (by decide +kernel)

private def box27686_20_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram418_right.bind (run row27686Orientation.signs 32 0x9562965296819261961086b960a996b898b695b661a5a6759283b5736072b76276919681a621862186b996b861a59671a621862186b996b861a5b78376a29671a621862192a0a94097409140b39861a5908398739573827391738173807376536352a0515031a621974061a5879390839873a2735273217380735073a653635253713270974087a375a3879398735273a3716371537170313270))).map Grid.toRows)
private def box27686_20_gram420_run0 : Option (Grid 12) := box27686_20_gram420_run0Rows.map Grid.ofRows
private theorem box27686_20_gram420_run0_eq : (box27686_20_gram418_right.bind (run row27686Orientation.signs 32 0x9562965296819261961086b960a996b898b695b661a5a6759283b5736072b76276919681a621862186b996b861a59671a621862186b996b861a5b78376a29671a621862192a0a94097409140b39861a5908398739573827391738173807376536352a0515031a621974061a5879390839873a2735273217380735073a653635253713270974087a375a3879398735273a3716371537170313270)) = box27686_20_gram420_run0 := by decide +kernel

private def box27686_20_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram420_run0.bind (run row27686Orientation.signs 32 0x9562965296819261961086b960a996b898b695b661a5a6759283b5736072b76276919681a621862186b996b861a59671a621862186b996b861a5b78376a29671a621862192a0a94097409140b39861a590839873957382739173))).map Grid.toRows)
private def box27686_20_gram420_run32 : Option (Grid 12) := box27686_20_gram420_run32Rows.map Grid.ofRows
private theorem box27686_20_gram420_run32_eq : (box27686_20_gram420_run0.bind (run row27686Orientation.signs 32 0x9562965296819261961086b960a996b898b695b661a5a6759283b5736072b76276919681a621862186b996b861a59671a621862186b996b861a5b78376a29671a621862192a0a94097409140b39861a590839873957382739173)) = box27686_20_gram420_run32 := by decide +kernel

private def box27686_20_gram420_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram420_run32.bind (run row27686Orientation.signs 13 0x9562965296819261961086b960a996b898b695b661a5a6759283))).map Grid.toRows)
private def box27686_20_gram420_run64 : Option (Grid 12) := box27686_20_gram420_run64Rows.map Grid.ofRows
private theorem box27686_20_gram420_run64_eq : (box27686_20_gram420_run32.bind (run row27686Orientation.signs 13 0x9562965296819261961086b960a996b898b695b661a5a6759283)) = box27686_20_gram420_run64 := by decide +kernel

private theorem box27686_20_gram420_run : box27686_20_gram418_right.bind (run row27686Orientation.signs 77 0x9562965296819261961086b960a996b898b695b661a5a6759283b5736072b76276919681a621862186b996b861a59671a621862186b996b861a5b78376a29671a621862192a0a94097409140b39861a5908398739573827391738173807376536352a0515031a621974061a5879390839873a2735273217380735073a653635253713270974087a375a3879398735273a3716371537170313270) = box27686_20_gram420_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x9562965296819261961086b960a996b898b695b661a5a6759283b5736072b76276919681a621862186b996b861a59671a621862186b996b861a5b78376a29671a621862192a0a94097409140b39861a5908398739573827391738173807376536352a0515031a621974061a5879390839873a2735273217380735073a653635253713270974087a375a3879398735273a3716371537170313270 box27686_20_gram420_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x9562965296819261961086b960a996b898b695b661a5a6759283b5736072b76276919681a621862186b996b861a59671a621862186b996b861a5b78376a29671a621862192a0a94097409140b39861a590839873957382739173 box27686_20_gram420_run32_eq (box27686_20_gram420_run64_eq))

def box27686_20_gram420 : Tree 12 := .close 77 0x9562965296819261961086b960a996b898b695b661a5a6759283b5736072b76276919681a621862186b996b861a59671a621862186b996b861a5b78376a29671a621862192a0a94097409140b39861a5908398739573827391738173807376536352a0515031a621974061a5879390839873a2735273217380735073a653635253713270974087a375a3879398735273a3716371537170313270
private theorem box27686_20_gram420_checked : box27686_20_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram418_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram420_run (by decide +kernel)

def box27686_20_gram418 : Tree 12 := .split 10 0x87939740632075a3605253715273507375a1a471 3 7 (-12112793863356) box27686_20_gram419 box27686_20_gram420
private theorem box27686_20_gram418_checked : box27686_20_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram417_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram418_run box27686_20_gram418_left_eq box27686_20_gram418_right_eq box27686_20_gram419_checked box27686_20_gram420_checked

private def box27686_20_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram417_right.bind (run row27686Orientation.signs 20 0xa94097406052503190a352735371a940632087a375a360525371a341a0415273507387a175a1a471))).map Grid.toRows)
private def box27686_20_gram421_run0 : Option (Grid 12) := box27686_20_gram421_run0Rows.map Grid.ofRows
private theorem box27686_20_gram421_run0_eq : (box27686_20_gram417_right.bind (run row27686Orientation.signs 20 0xa94097406052503190a352735371a940632087a375a360525371a341a0415273507387a175a1a471)) = box27686_20_gram421_run0 := by decide +kernel

private theorem box27686_20_gram421_run : box27686_20_gram417_right.bind (run row27686Orientation.signs 20 0xa94097406052503190a352735371a940632087a375a360525371a341a0415273507387a175a1a471) = box27686_20_gram421_run0 :=
  box27686_20_gram421_run0_eq

private def box27686_20_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram421_run0 0 0 3 7 (-12112793863356) false).map Grid.toRows)
private def box27686_20_gram421_left : Option (Grid 12) := box27686_20_gram421_leftRows.map Grid.ofRows
private theorem box27686_20_gram421_left_eq : splitChild? row27686Orientation.signs box27686_20_gram421_run0 0 0 3 7 (-12112793863356) false = box27686_20_gram421_left := by decide +kernel

private def box27686_20_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram421_run0 0 0 3 7 (-12112793863356) true).map Grid.toRows)
private def box27686_20_gram421_right : Option (Grid 12) := box27686_20_gram421_rightRows.map Grid.ofRows
private theorem box27686_20_gram421_right_eq : splitChild? row27686Orientation.signs box27686_20_gram421_run0 0 0 3 7 (-12112793863356) true = box27686_20_gram421_right := by decide +kernel

private def box27686_20_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram421_left.bind (run row27686Orientation.signs 32 0x85b9b59898b695b685b69673b5739573b792769263527632857163719621862192a032a097409140961086b9b39861a5b265b79492a3879397839873b573a27382735273917381732173a6536352605276325371403132a0a94097409610b39861a5a675b79487a375a390a38793b7839873a27352739173a073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram422_run0 : Option (Grid 12) := box27686_20_gram422_run0Rows.map Grid.ofRows
private theorem box27686_20_gram422_run0_eq : (box27686_20_gram421_left.bind (run row27686Orientation.signs 32 0x85b9b59898b695b685b69673b5739573b792769263527632857163719621862192a032a097409140961086b9b39861a5b265b79492a3879397839873b573a27382735273917381732173a6536352605276325371403132a0a94097409610b39861a5a675b79487a375a390a38793b7839873a27352739173a073a6536352a3715371437170313270)) = box27686_20_gram422_run0 := by decide +kernel

private def box27686_20_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram422_run0.bind (run row27686Orientation.signs 32 0x85b9b59898b695b685b69673b5739573b792769263527632857163719621862192a032a097409140961086b9b39861a5b265b79492a3879397839873b573a2738273527391738173))).map Grid.toRows)
private def box27686_20_gram422_run32 : Option (Grid 12) := box27686_20_gram422_run32Rows.map Grid.ofRows
private theorem box27686_20_gram422_run32_eq : (box27686_20_gram422_run0.bind (run row27686Orientation.signs 32 0x85b9b59898b695b685b69673b5739573b792769263527632857163719621862192a032a097409140961086b9b39861a5b265b79492a3879397839873b573a2738273527391738173)) = box27686_20_gram422_run32 := by decide +kernel

private def box27686_20_gram422_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram422_run32.bind (run row27686Orientation.signs 4 0x85b9b59898b695b6))).map Grid.toRows)
private def box27686_20_gram422_run64 : Option (Grid 12) := box27686_20_gram422_run64Rows.map Grid.ofRows
private theorem box27686_20_gram422_run64_eq : (box27686_20_gram422_run32.bind (run row27686Orientation.signs 4 0x85b9b59898b695b6)) = box27686_20_gram422_run64 := by decide +kernel

private theorem box27686_20_gram422_run : box27686_20_gram421_left.bind (run row27686Orientation.signs 68 0x85b9b59898b695b685b69673b5739573b792769263527632857163719621862192a032a097409140961086b9b39861a5b265b79492a3879397839873b573a27382735273917381732173a6536352605276325371403132a0a94097409610b39861a5a675b79487a375a390a38793b7839873a27352739173a073a6536352a3715371437170313270) = box27686_20_gram422_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x85b9b59898b695b685b69673b5739573b792769263527632857163719621862192a032a097409140961086b9b39861a5b265b79492a3879397839873b573a27382735273917381732173a6536352605276325371403132a0a94097409610b39861a5a675b79487a375a390a38793b7839873a27352739173a073a6536352a3715371437170313270 box27686_20_gram422_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x85b9b59898b695b685b69673b5739573b792769263527632857163719621862192a032a097409140961086b9b39861a5b265b79492a3879397839873b573a2738273527391738173 box27686_20_gram422_run32_eq (box27686_20_gram422_run64_eq))

def box27686_20_gram422 : Tree 12 := .close 68 0x85b9b59898b695b685b69673b5739573b792769263527632857163719621862192a032a097409140961086b9b39861a5b265b79492a3879397839873b573a27382735273917381732173a6536352605276325371403132a0a94097409610b39861a5a675b79487a375a390a38793b7839873a27352739173a073a6536352a3715371437170313270
private theorem box27686_20_gram422_checked : box27686_20_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram421_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram422_run (by decide +kernel)

private def box27686_20_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram421_right.bind (run row27686Orientation.signs 32 0x92659673956276327691962192a0a9409140961063b996b861a5b375b792769263526052a051a621862192a09610b39861a5a675b265b79492a397839873b5739573a273827352739173817321735073a653635253713270a9409740b398b79487a375a390a38793b78397839873a37153717031))).map Grid.toRows)
private def box27686_20_gram423_run0 : Option (Grid 12) := box27686_20_gram423_run0Rows.map Grid.ofRows
private theorem box27686_20_gram423_run0_eq : (box27686_20_gram421_right.bind (run row27686Orientation.signs 32 0x92659673956276327691962192a0a9409140961063b996b861a5b375b792769263526052a051a621862192a09610b39861a5a675b265b79492a397839873b5739573a273827352739173817321735073a653635253713270a9409740b398b79487a375a390a38793b78397839873a37153717031)) = box27686_20_gram423_run0 := by decide +kernel

private def box27686_20_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram423_run0.bind (run row27686Orientation.signs 26 0x92659673956276327691962192a0a9409140961063b996b861a5b375b792769263526052a051a621862192a09610b39861a5a675))).map Grid.toRows)
private def box27686_20_gram423_run32 : Option (Grid 12) := box27686_20_gram423_run32Rows.map Grid.ofRows
private theorem box27686_20_gram423_run32_eq : (box27686_20_gram423_run0.bind (run row27686Orientation.signs 26 0x92659673956276327691962192a0a9409140961063b996b861a5b375b792769263526052a051a621862192a09610b39861a5a675)) = box27686_20_gram423_run32 := by decide +kernel

private theorem box27686_20_gram423_run : box27686_20_gram421_right.bind (run row27686Orientation.signs 58 0x92659673956276327691962192a0a9409140961063b996b861a5b375b792769263526052a051a621862192a09610b39861a5a675b265b79492a397839873b5739573a273827352739173817321735073a653635253713270a9409740b398b79487a375a390a38793b78397839873a37153717031) = box27686_20_gram423_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x92659673956276327691962192a0a9409140961063b996b861a5b375b792769263526052a051a621862192a09610b39861a5a675b265b79492a397839873b5739573a273827352739173817321735073a653635253713270a9409740b398b79487a375a390a38793b78397839873a37153717031 box27686_20_gram423_run0_eq (box27686_20_gram423_run32_eq)

def box27686_20_gram423 : Tree 12 := .close 58 0x92659673956276327691962192a0a9409140961063b996b861a5b375b792769263526052a051a621862192a09610b39861a5a675b265b79492a397839873b5739573a273827352739173817321735073a653635253713270a9409740b398b79487a375a390a38793b78397839873a37153717031
private theorem box27686_20_gram423_checked : box27686_20_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram421_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram423_run (by decide +kernel)

def box27686_20_gram421 : Tree 12 := .split 20 0xa94097406052503190a352735371a940632087a375a360525371a341a0415273507387a175a1a471 3 7 (-12112793863356) box27686_20_gram422 box27686_20_gram423
private theorem box27686_20_gram421_checked : box27686_20_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram417_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram421_run box27686_20_gram421_left_eq box27686_20_gram421_right_eq box27686_20_gram422_checked box27686_20_gram423_checked

def box27686_20_gram417 : Tree 12 := .split 18 0x984084939273847198314031327087a38473a0738073914387a1a3715371437197417031 1 10 (150397822255976) box27686_20_gram418 box27686_20_gram421
private theorem box27686_20_gram417_checked : box27686_20_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram409_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram417_run box27686_20_gram417_left_eq box27686_20_gram417_right_eq box27686_20_gram418_checked box27686_20_gram421_checked

def box27686_20_gram409 : Tree 12 := .split 1 0x87a3 1 7 (-104582511931713) box27686_20_gram410 box27686_20_gram417
theorem box27686_20_gram409_checked : box27686_20_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram401_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram409_run box27686_20_gram409_left_eq box27686_20_gram409_right_eq box27686_20_gram410_checked box27686_20_gram417_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
