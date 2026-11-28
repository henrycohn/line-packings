module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram479_left.bind (run row27686Orientation.signs 11 0x8493983184314031327075a3a0739143a37143717031))).map Grid.toRows)
private def box27686_22_gram480_run0 : Option (Grid 12) := box27686_22_gram480_run0Rows.map Grid.ofRows
private theorem box27686_22_gram480_run0_eq : (box27686_22_gram479_left.bind (run row27686Orientation.signs 11 0x8493983184314031327075a3a0739143a37143717031)) = box27686_22_gram480_run0 := by decide +kernel

private theorem box27686_22_gram480_run : box27686_22_gram479_left.bind (run row27686Orientation.signs 11 0x8493983184314031327075a3a0739143a37143717031) = box27686_22_gram480_run0 :=
  box27686_22_gram480_run0_eq

private def box27686_22_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram480_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram480_left : Option (Grid 12) := box27686_22_gram480_leftRows.map Grid.ofRows
private theorem box27686_22_gram480_left_eq : splitChild? row27686Orientation.signs box27686_22_gram480_run0 0 0 1 10 (150992513048507) false = box27686_22_gram480_left := by decide +kernel

private def box27686_22_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram480_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram480_right : Option (Grid 12) := box27686_22_gram480_rightRows.map Grid.ofRows
private theorem box27686_22_gram480_right_eq : splitChild? row27686Orientation.signs box27686_22_gram480_run0 0 0 1 10 (150992513048507) true = box27686_22_gram480_right := by decide +kernel

private def box27686_22_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram480_left.bind (run row27686Orientation.signs 4 0xa04187a387a1a471))).map Grid.toRows)
private def box27686_22_gram481_run0 : Option (Grid 12) := box27686_22_gram481_run0Rows.map Grid.ofRows
private theorem box27686_22_gram481_run0_eq : (box27686_22_gram480_left.bind (run row27686Orientation.signs 4 0xa04187a387a1a471)) = box27686_22_gram481_run0 := by decide +kernel

private theorem box27686_22_gram481_run : box27686_22_gram480_left.bind (run row27686Orientation.signs 4 0xa04187a387a1a471) = box27686_22_gram481_run0 :=
  box27686_22_gram481_run0_eq

private def box27686_22_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram481_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram481_left : Option (Grid 12) := box27686_22_gram481_leftRows.map Grid.ofRows
private theorem box27686_22_gram481_left_eq : splitChild? row27686Orientation.signs box27686_22_gram481_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram481_left := by decide +kernel

private def box27686_22_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram481_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram481_right : Option (Grid 12) := box27686_22_gram481_rightRows.map Grid.ofRows
private theorem box27686_22_gram481_right_eq : splitChild? row27686Orientation.signs box27686_22_gram481_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram481_right := by decide +kernel

private def box27686_22_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram481_left.bind (run row27686Orientation.signs 32 0x52b6b265b574b7a375a3b2a3ba93b493ba83a983a273a3b9b375b793b573b732a940b375b26590a3b573b79292a0a940a9b8b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b19892738173ba81b398b1988793b1939873917381739740b39887939873a273527390435371a051a0415031403132709840974087a380a384938073507375a154a1a4718471a3715371437197317031))).map Grid.toRows)
private def box27686_22_gram482_run0 : Option (Grid 12) := box27686_22_gram482_run0Rows.map Grid.ofRows
private theorem box27686_22_gram482_run0_eq : (box27686_22_gram481_left.bind (run row27686Orientation.signs 32 0x52b6b265b574b7a375a3b2a3ba93b493ba83a983a273a3b9b375b793b573b732a940b375b26590a3b573b79292a0a940a9b8b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b19892738173ba81b398b1988793b1939873917381739740b39887939873a273527390435371a051a0415031403132709840974087a380a384938073507375a154a1a4718471a3715371437197317031)) = box27686_22_gram482_run0 := by decide +kernel

private def box27686_22_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram482_run0.bind (run row27686Orientation.signs 32 0x52b6b265b574b7a375a3b2a3ba93b493ba83a983a273a3b9b375b793b573b732a940b375b26590a3b573b79292a0a940a9b8b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b19892738173ba81b398b1988793b193))).map Grid.toRows)
private def box27686_22_gram482_run32 : Option (Grid 12) := box27686_22_gram482_run32Rows.map Grid.ofRows
private theorem box27686_22_gram482_run32_eq : (box27686_22_gram482_run0.bind (run row27686Orientation.signs 32 0x52b6b265b574b7a375a3b2a3ba93b493ba83a983a273a3b9b375b793b573b732a940b375b26590a3b573b79292a0a940a9b8b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b19892738173ba81b398b1988793b193)) = box27686_22_gram482_run32 := by decide +kernel

private def box27686_22_gram482_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram482_run32.bind (run row27686Orientation.signs 12 0x52b6b265b574b7a375a3b2a3ba93b493ba83a983a273a3b9))).map Grid.toRows)
private def box27686_22_gram482_run64 : Option (Grid 12) := box27686_22_gram482_run64Rows.map Grid.ofRows
private theorem box27686_22_gram482_run64_eq : (box27686_22_gram482_run32.bind (run row27686Orientation.signs 12 0x52b6b265b574b7a375a3b2a3ba93b493ba83a983a273a3b9)) = box27686_22_gram482_run64 := by decide +kernel

private theorem box27686_22_gram482_run : box27686_22_gram481_left.bind (run row27686Orientation.signs 76 0x52b6b265b574b7a375a3b2a3ba93b493ba83a983a273a3b9b375b793b573b732a940b375b26590a3b573b79292a0a940a9b8b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b19892738173ba81b398b1988793b1939873917381739740b39887939873a273527390435371a051a0415031403132709840974087a380a384938073507375a154a1a4718471a3715371437197317031) = box27686_22_gram482_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x52b6b265b574b7a375a3b2a3ba93b493ba83a983a273a3b9b375b793b573b732a940b375b26590a3b573b79292a0a940a9b8b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b19892738173ba81b398b1988793b1939873917381739740b39887939873a273527390435371a051a0415031403132709840974087a380a384938073507375a154a1a4718471a3715371437197317031 box27686_22_gram482_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x52b6b265b574b7a375a3b2a3ba93b493ba83a983a273a3b9b375b793b573b732a940b375b26590a3b573b79292a0a940a9b8b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b19892738173ba81b398b1988793b193 box27686_22_gram482_run32_eq (box27686_22_gram482_run64_eq))

def box27686_22_gram482 : Tree 12 := .close 76 0x52b6b265b574b7a375a3b2a3ba93b493ba83a983a273a3b9b375b793b573b732a940b375b26590a3b573b79292a0a940a9b8b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b19892738173ba81b398b1988793b1939873917381739740b39887939873a273527390435371a051a0415031403132709840974087a380a384938073507375a154a1a4718471a3715371437197317031
private theorem box27686_22_gram482_checked : box27686_22_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram481_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram482_run (by decide +kernel)

private def box27686_22_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram481_right.bind (run row27686Orientation.signs 26 0xb7949731914063208793605297405273a0419731503140313270984087a380a384938073914375a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_22_gram483_run0 : Option (Grid 12) := box27686_22_gram483_run0Rows.map Grid.ofRows
private theorem box27686_22_gram483_run0_eq : (box27686_22_gram481_right.bind (run row27686Orientation.signs 26 0xb7949731914063208793605297405273a0419731503140313270984087a380a384938073914375a1a4718471a371537143717031)) = box27686_22_gram483_run0 := by decide +kernel

private theorem box27686_22_gram483_run : box27686_22_gram481_right.bind (run row27686Orientation.signs 26 0xb7949731914063208793605297405273a0419731503140313270984087a380a384938073914375a1a4718471a371537143717031) = box27686_22_gram483_run0 :=
  box27686_22_gram483_run0_eq

private def box27686_22_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram483_run0 0 0 3 7 (-23055117899487) false).map Grid.toRows)
private def box27686_22_gram483_left : Option (Grid 12) := box27686_22_gram483_leftRows.map Grid.ofRows
private theorem box27686_22_gram483_left_eq : splitChild? row27686Orientation.signs box27686_22_gram483_run0 0 0 3 7 (-23055117899487) false = box27686_22_gram483_left := by decide +kernel

private def box27686_22_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram483_run0 0 0 3 7 (-23055117899487) true).map Grid.toRows)
private def box27686_22_gram483_right : Option (Grid 12) := box27686_22_gram483_rightRows.map Grid.ofRows
private theorem box27686_22_gram483_right_eq : splitChild? row27686Orientation.signs box27686_22_gram483_run0 0 0 3 7 (-23055117899487) true = box27686_22_gram483_right := by decide +kernel

private def box27686_22_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram483_left.bind (run row27686Orientation.signs 32 0x85b995b69673b5739573857196219740961063b9b39861a58793b78398738573927391732173a6537653904363526052637153715031403192a03270a9409740b79487a375a38793a983a27392735273a37153714371973170313270))).map Grid.toRows)
private def box27686_22_gram484_run0 : Option (Grid 12) := box27686_22_gram484_run0Rows.map Grid.ofRows
private theorem box27686_22_gram484_run0_eq : (box27686_22_gram483_left.bind (run row27686Orientation.signs 32 0x85b995b69673b5739573857196219740961063b9b39861a58793b78398738573927391732173a6537653904363526052637153715031403192a03270a9409740b79487a375a38793a983a27392735273a37153714371973170313270)) = box27686_22_gram484_run0 := by decide +kernel

private def box27686_22_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram484_run0.bind (run row27686Orientation.signs 14 0x85b995b69673b5739573857196219740961063b9b39861a58793b783))).map Grid.toRows)
private def box27686_22_gram484_run32 : Option (Grid 12) := box27686_22_gram484_run32Rows.map Grid.ofRows
private theorem box27686_22_gram484_run32_eq : (box27686_22_gram484_run0.bind (run row27686Orientation.signs 14 0x85b995b69673b5739573857196219740961063b9b39861a58793b783)) = box27686_22_gram484_run32 := by decide +kernel

private theorem box27686_22_gram484_run : box27686_22_gram483_left.bind (run row27686Orientation.signs 46 0x85b995b69673b5739573857196219740961063b9b39861a58793b78398738573927391732173a6537653904363526052637153715031403192a03270a9409740b79487a375a38793a983a27392735273a37153714371973170313270) = box27686_22_gram484_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x85b995b69673b5739573857196219740961063b9b39861a58793b78398738573927391732173a6537653904363526052637153715031403192a03270a9409740b79487a375a38793a983a27392735273a37153714371973170313270 box27686_22_gram484_run0_eq (box27686_22_gram484_run32_eq)

def box27686_22_gram484 : Tree 12 := .close 46 0x85b995b69673b5739573857196219740961063b9b39861a58793b78398738573927391732173a6537653904363526052637153715031403192a03270a9409740b79487a375a38793a983a27392735273a37153714371973170313270
private theorem box27686_22_gram484_checked : box27686_22_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram483_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram484_run (by decide +kernel)

private def box27686_22_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram483_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265b5738273b792ba8192a0a940b398b198b265b7948793b19392839873b573a273827352739173817353719731327097409140b39887a375a38793b78390839873a0738073a37153717031))).map Grid.toRows)
private def box27686_22_gram485_run0 : Option (Grid 12) := box27686_22_gram485_run0Rows.map Grid.ofRows
private theorem box27686_22_gram485_run0_eq : (box27686_22_gram483_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265b5738273b792ba8192a0a940b398b198b265b7948793b19392839873b573a273827352739173817353719731327097409140b39887a375a38793b78390839873a0738073a37153717031)) = box27686_22_gram485_run0 := by decide +kernel

private def box27686_22_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram485_run0.bind (run row27686Orientation.signs 11 0x52b6b573b732b7a8b2a8b265b5738273b792ba8192a0))).map Grid.toRows)
private def box27686_22_gram485_run32 : Option (Grid 12) := box27686_22_gram485_run32Rows.map Grid.ofRows
private theorem box27686_22_gram485_run32_eq : (box27686_22_gram485_run0.bind (run row27686Orientation.signs 11 0x52b6b573b732b7a8b2a8b265b5738273b792ba8192a0)) = box27686_22_gram485_run32 := by decide +kernel

private theorem box27686_22_gram485_run : box27686_22_gram483_right.bind (run row27686Orientation.signs 43 0x52b6b573b732b7a8b2a8b265b5738273b792ba8192a0a940b398b198b265b7948793b19392839873b573a273827352739173817353719731327097409140b39887a375a38793b78390839873a0738073a37153717031) = box27686_22_gram485_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b573b732b7a8b2a8b265b5738273b792ba8192a0a940b398b198b265b7948793b19392839873b573a273827352739173817353719731327097409140b39887a375a38793b78390839873a0738073a37153717031 box27686_22_gram485_run0_eq (box27686_22_gram485_run32_eq)

def box27686_22_gram485 : Tree 12 := .close 43 0x52b6b573b732b7a8b2a8b265b5738273b792ba8192a0a940b398b198b265b7948793b19392839873b573a273827352739173817353719731327097409140b39887a375a38793b78390839873a0738073a37153717031
private theorem box27686_22_gram485_checked : box27686_22_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram483_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram485_run (by decide +kernel)

def box27686_22_gram483 : Tree 12 := .split 26 0xb7949731914063208793605297405273a0419731503140313270984087a380a384938073914375a1a4718471a371537143717031 3 7 (-23055117899487) box27686_22_gram484 box27686_22_gram485
private theorem box27686_22_gram483_checked : box27686_22_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram481_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram483_run box27686_22_gram483_left_eq box27686_22_gram483_right_eq box27686_22_gram484_checked box27686_22_gram485_checked

def box27686_22_gram481 : Tree 12 := .split 4 0xa04187a387a1a471 1 7 (-105357406632723) box27686_22_gram482 box27686_22_gram483
private theorem box27686_22_gram481_checked : box27686_22_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram480_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram481_run box27686_22_gram481_left_eq box27686_22_gram481_right_eq box27686_22_gram482_checked box27686_22_gram483_checked

private def box27686_22_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram480_right.bind (run row27686Orientation.signs 15 0xa940984080a3a98384719731a031984084a787a380a387a1a471a371a031))).map Grid.toRows)
private def box27686_22_gram486_run0 : Option (Grid 12) := box27686_22_gram486_run0Rows.map Grid.ofRows
private theorem box27686_22_gram486_run0_eq : (box27686_22_gram480_right.bind (run row27686Orientation.signs 15 0xa940984080a3a98384719731a031984084a787a380a387a1a471a371a031)) = box27686_22_gram486_run0 := by decide +kernel

private theorem box27686_22_gram486_run : box27686_22_gram480_right.bind (run row27686Orientation.signs 15 0xa940984080a3a98384719731a031984084a787a380a387a1a471a371a031) = box27686_22_gram486_run0 :=
  box27686_22_gram486_run0_eq

private def box27686_22_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram486_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram486_left : Option (Grid 12) := box27686_22_gram486_leftRows.map Grid.ofRows
private theorem box27686_22_gram486_left_eq : splitChild? row27686Orientation.signs box27686_22_gram486_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram486_left := by decide +kernel

private def box27686_22_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram486_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram486_right : Option (Grid 12) := box27686_22_gram486_rightRows.map Grid.ofRows
private theorem box27686_22_gram486_right_eq : splitChild? row27686Orientation.signs box27686_22_gram486_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram486_right := by decide +kernel

private def box27686_22_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram486_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b19390839873527391738173537180419740b398879384939873a04140313270974087a390a3a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_22_gram487_run0 : Option (Grid 12) := box27686_22_gram487_run0Rows.map Grid.ofRows
private theorem box27686_22_gram487_run0_eq : (box27686_22_gram486_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b19390839873527391738173537180419740b398879384939873a04140313270974087a390a3a07375a1a471a37143717031)) = box27686_22_gram487_run0 := by decide +kernel

private def box27686_22_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram487_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b273b781b3a9))).map Grid.toRows)
private def box27686_22_gram487_run32 : Option (Grid 12) := box27686_22_gram487_run32Rows.map Grid.ofRows
private theorem box27686_22_gram487_run32_eq : (box27686_22_gram487_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b273b781b3a9)) = box27686_22_gram487_run32 := by decide +kernel

private theorem box27686_22_gram487_run : box27686_22_gram486_left.bind (run row27686Orientation.signs 38 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b19390839873527391738173537180419740b398879384939873a04140313270974087a390a3a07375a1a471a37143717031) = box27686_22_gram487_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b19390839873527391738173537180419740b398879384939873a04140313270974087a390a3a07375a1a471a37143717031 box27686_22_gram487_run0_eq (box27686_22_gram487_run32_eq)

def box27686_22_gram487 : Tree 12 := .close 38 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b19390839873527391738173537180419740b398879384939873a04140313270974087a390a3a07375a1a471a37143717031
private theorem box27686_22_gram487_checked : box27686_22_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram486_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram487_run (by decide +kernel)

private def box27686_22_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram486_right.bind (run row27686Orientation.signs 32 0x529696a392a3a2735273a653635292a032a0a94063b9a9b895b6b375b792ba81973191409610b7a8b398b19861a5b26592a390a3b193ba839873b5739573a27352739173a653635260525371504192a032a0a94097406320b398a675b7949873a2735273605287a19731a031503140319270327097409140b3a887a381a390a3a983b7835273a07387a175a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_22_gram488_run0 : Option (Grid 12) := box27686_22_gram488_run0Rows.map Grid.ofRows
private theorem box27686_22_gram488_run0_eq : (box27686_22_gram486_right.bind (run row27686Orientation.signs 32 0x529696a392a3a2735273a653635292a032a0a94063b9a9b895b6b375b792ba81973191409610b7a8b398b19861a5b26592a390a3b193ba839873b5739573a27352739173a653635260525371504192a032a0a94097406320b398a675b7949873a2735273605287a19731a031503140319270327097409140b3a887a381a390a3a983b7835273a07387a175a1a471a3715371437197317031)) = box27686_22_gram488_run0 := by decide +kernel

private def box27686_22_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram488_run0.bind (run row27686Orientation.signs 32 0x529696a392a3a2735273a653635292a032a0a94063b9a9b895b6b375b792ba81973191409610b7a8b398b19861a5b26592a390a3b193ba839873b5739573a27352739173a653635260525371504192a032a0a94097406320))).map Grid.toRows)
private def box27686_22_gram488_run32 : Option (Grid 12) := box27686_22_gram488_run32Rows.map Grid.ofRows
private theorem box27686_22_gram488_run32_eq : (box27686_22_gram488_run0.bind (run row27686Orientation.signs 32 0x529696a392a3a2735273a653635292a032a0a94063b9a9b895b6b375b792ba81973191409610b7a8b398b19861a5b26592a390a3b193ba839873b5739573a27352739173a653635260525371504192a032a0a94097406320)) = box27686_22_gram488_run32 := by decide +kernel

private def box27686_22_gram488_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram488_run32.bind (run row27686Orientation.signs 12 0x529696a392a3a2735273a653635292a032a0a94063b9a9b8))).map Grid.toRows)
private def box27686_22_gram488_run64 : Option (Grid 12) := box27686_22_gram488_run64Rows.map Grid.ofRows
private theorem box27686_22_gram488_run64_eq : (box27686_22_gram488_run32.bind (run row27686Orientation.signs 12 0x529696a392a3a2735273a653635292a032a0a94063b9a9b8)) = box27686_22_gram488_run64 := by decide +kernel

private theorem box27686_22_gram488_run : box27686_22_gram486_right.bind (run row27686Orientation.signs 76 0x529696a392a3a2735273a653635292a032a0a94063b9a9b895b6b375b792ba81973191409610b7a8b398b19861a5b26592a390a3b193ba839873b5739573a27352739173a653635260525371504192a032a0a94097406320b398a675b7949873a2735273605287a19731a031503140319270327097409140b3a887a381a390a3a983b7835273a07387a175a1a471a3715371437197317031) = box27686_22_gram488_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x529696a392a3a2735273a653635292a032a0a94063b9a9b895b6b375b792ba81973191409610b7a8b398b19861a5b26592a390a3b193ba839873b5739573a27352739173a653635260525371504192a032a0a94097406320b398a675b7949873a2735273605287a19731a031503140319270327097409140b3a887a381a390a3a983b7835273a07387a175a1a471a3715371437197317031 box27686_22_gram488_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x529696a392a3a2735273a653635292a032a0a94063b9a9b895b6b375b792ba81973191409610b7a8b398b19861a5b26592a390a3b193ba839873b5739573a27352739173a653635260525371504192a032a0a94097406320 box27686_22_gram488_run32_eq (box27686_22_gram488_run64_eq))

def box27686_22_gram488 : Tree 12 := .close 76 0x529696a392a3a2735273a653635292a032a0a94063b9a9b895b6b375b792ba81973191409610b7a8b398b19861a5b26592a390a3b193ba839873b5739573a27352739173a653635260525371504192a032a0a94097406320b398a675b7949873a2735273605287a19731a031503140319270327097409140b3a887a381a390a3a983b7835273a07387a175a1a471a3715371437197317031
private theorem box27686_22_gram488_checked : box27686_22_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram486_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram488_run (by decide +kernel)

def box27686_22_gram486 : Tree 12 := .split 15 0xa940984080a3a98384719731a031984084a787a380a387a1a471a371a031 1 7 (-105357406632723) box27686_22_gram487 box27686_22_gram488
private theorem box27686_22_gram486_checked : box27686_22_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram480_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram486_run box27686_22_gram486_left_eq box27686_22_gram486_right_eq box27686_22_gram487_checked box27686_22_gram488_checked

def box27686_22_gram480 : Tree 12 := .split 11 0x8493983184314031327075a3a0739143a37143717031 1 10 (150992513048507) box27686_22_gram481 box27686_22_gram486
theorem box27686_22_gram480_checked : box27686_22_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram479_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram480_run box27686_22_gram480_left_eq box27686_22_gram480_right_eq box27686_22_gram481_checked box27686_22_gram486_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
