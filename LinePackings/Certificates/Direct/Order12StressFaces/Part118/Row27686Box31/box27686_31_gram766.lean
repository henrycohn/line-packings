module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram765_left.bind (run row27686Orientation.signs 3 0x75a3a3715371))).map Grid.toRows)
private def box27686_31_gram766_run0 : Option (Grid 12) := box27686_31_gram766_run0Rows.map Grid.ofRows
private theorem box27686_31_gram766_run0_eq : (box27686_31_gram765_left.bind (run row27686Orientation.signs 3 0x75a3a3715371)) = box27686_31_gram766_run0 := by decide +kernel

private theorem box27686_31_gram766_run : box27686_31_gram765_left.bind (run row27686Orientation.signs 3 0x75a3a3715371) = box27686_31_gram766_run0 :=
  box27686_31_gram766_run0_eq

private def box27686_31_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram766_run0 0 0 1 7 (-108857933793625) false).map Grid.toRows)
private def box27686_31_gram766_left : Option (Grid 12) := box27686_31_gram766_leftRows.map Grid.ofRows
private theorem box27686_31_gram766_left_eq : splitChild? row27686Orientation.signs box27686_31_gram766_run0 0 0 1 7 (-108857933793625) false = box27686_31_gram766_left := by decide +kernel

private def box27686_31_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram766_run0 0 0 1 7 (-108857933793625) true).map Grid.toRows)
private def box27686_31_gram766_right : Option (Grid 12) := box27686_31_gram766_rightRows.map Grid.ofRows
private theorem box27686_31_gram766_right_eq : splitChild? row27686Orientation.signs box27686_31_gram766_run0 0 0 1 7 (-108857933793625) true = box27686_31_gram766_right := by decide +kernel

private def box27686_31_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram766_left.bind (run row27686Orientation.signs 21 0x90739840974080a380918471a041403187a38493a073985395439143a4715471a3715371437197417031))).map Grid.toRows)
private def box27686_31_gram767_run0 : Option (Grid 12) := box27686_31_gram767_run0Rows.map Grid.ofRows
private theorem box27686_31_gram767_run0_eq : (box27686_31_gram766_left.bind (run row27686Orientation.signs 21 0x90739840974080a380918471a041403187a38493a073985395439143a4715471a3715371437197417031)) = box27686_31_gram767_run0 := by decide +kernel

private theorem box27686_31_gram767_run : box27686_31_gram766_left.bind (run row27686Orientation.signs 21 0x90739840974080a380918471a041403187a38493a073985395439143a4715471a3715371437197417031) = box27686_31_gram767_run0 :=
  box27686_31_gram767_run0_eq

private def box27686_31_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram767_run0 0 0 1 10 (152168384766561) false).map Grid.toRows)
private def box27686_31_gram767_left : Option (Grid 12) := box27686_31_gram767_leftRows.map Grid.ofRows
private theorem box27686_31_gram767_left_eq : splitChild? row27686Orientation.signs box27686_31_gram767_run0 0 0 1 10 (152168384766561) false = box27686_31_gram767_left := by decide +kernel

private def box27686_31_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram767_run0 0 0 1 10 (152168384766561) true).map Grid.toRows)
private def box27686_31_gram767_right : Option (Grid 12) := box27686_31_gram767_rightRows.map Grid.ofRows
private theorem box27686_31_gram767_right_eq : splitChild? row27686Orientation.signs box27686_31_gram767_run0 0 0 1 10 (152168384766561) true = box27686_31_gram767_right := by decide +kernel

private def box27686_31_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram767_left.bind (run row27686Orientation.signs 3 0xa04175a1a471))).map Grid.toRows)
private def box27686_31_gram768_run0 : Option (Grid 12) := box27686_31_gram768_run0Rows.map Grid.ofRows
private theorem box27686_31_gram768_run0_eq : (box27686_31_gram767_left.bind (run row27686Orientation.signs 3 0xa04175a1a471)) = box27686_31_gram768_run0 := by decide +kernel

private theorem box27686_31_gram768_run : box27686_31_gram767_left.bind (run row27686Orientation.signs 3 0xa04175a1a471) = box27686_31_gram768_run0 :=
  box27686_31_gram768_run0_eq

private def box27686_31_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram768_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram768_left : Option (Grid 12) := box27686_31_gram768_leftRows.map Grid.ofRows
private theorem box27686_31_gram768_left_eq : splitChild? row27686Orientation.signs box27686_31_gram768_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram768_left := by decide +kernel

private def box27686_31_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram768_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram768_right : Option (Grid 12) := box27686_31_gram768_rightRows.map Grid.ofRows
private theorem box27686_31_gram768_right_eq : splitChild? row27686Orientation.signs box27686_31_gram768_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram768_right := by decide +kernel

private def box27686_31_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram768_left.bind (run row27686Orientation.signs 32 0xa3b9a3b8b387b375ba93b793b783b573a9b8b7a8b375ba93b793b375b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b19381739740b39887939873a273527391735371a04140313270a940974087a375a3a0739073a371537143717031))).map Grid.toRows)
private def box27686_31_gram769_run0 : Option (Grid 12) := box27686_31_gram769_run0Rows.map Grid.ofRows
private theorem box27686_31_gram769_run0_eq : (box27686_31_gram768_left.bind (run row27686Orientation.signs 32 0xa3b9a3b8b387b375ba93b793b783b573a9b8b7a8b375ba93b793b375b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b19381739740b39887939873a273527391735371a04140313270a940974087a375a3a0739073a371537143717031)) = box27686_31_gram769_run0 := by decide +kernel

private def box27686_31_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram769_run0.bind (run row27686Orientation.signs 19 0xa3b9a3b8b387b375ba93b793b783b573a9b8b7a8b375ba93b793b375b573b79292a0a940b265))).map Grid.toRows)
private def box27686_31_gram769_run32 : Option (Grid 12) := box27686_31_gram769_run32Rows.map Grid.ofRows
private theorem box27686_31_gram769_run32_eq : (box27686_31_gram769_run0.bind (run row27686Orientation.signs 19 0xa3b9a3b8b387b375ba93b793b783b573a9b8b7a8b375ba93b793b375b573b79292a0a940b265)) = box27686_31_gram769_run32 := by decide +kernel

private theorem box27686_31_gram769_run : box27686_31_gram768_left.bind (run row27686Orientation.signs 51 0xa3b9a3b8b387b375ba93b793b783b573a9b8b7a8b375ba93b793b375b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b19381739740b39887939873a273527391735371a04140313270a940974087a375a3a0739073a371537143717031) = box27686_31_gram769_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa3b9a3b8b387b375ba93b793b783b573a9b8b7a8b375ba93b793b375b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b19381739740b39887939873a273527391735371a04140313270a940974087a375a3a0739073a371537143717031 box27686_31_gram769_run0_eq (box27686_31_gram769_run32_eq)

def box27686_31_gram769 : Tree 12 := .close 51 0xa3b9a3b8b387b375ba93b793b783b573a9b8b7a8b375ba93b793b375b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b19381739740b39887939873a273527391735371a04140313270a940974087a375a3a0739073a371537143717031
private theorem box27686_31_gram769_checked : box27686_31_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram768_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram769_run (by decide +kernel)

private def box27686_31_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram768_right.bind (run row27686Orientation.signs 32 0xb1a5b574b174ba93b493b78343b9b387b375b793b573b7a8b375ba93b793b375b793b375b792b265b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b1938173b39887939873a27352739173547153713270a940974087a375a3a0739073a37153717031))).map Grid.toRows)
private def box27686_31_gram770_run0 : Option (Grid 12) := box27686_31_gram770_run0Rows.map Grid.ofRows
private theorem box27686_31_gram770_run0_eq : (box27686_31_gram768_right.bind (run row27686Orientation.signs 32 0xb1a5b574b174ba93b493b78343b9b387b375b793b573b7a8b375ba93b793b375b793b375b792b265b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b1938173b39887939873a27352739173547153713270a940974087a375a3a0739073a37153717031)) = box27686_31_gram770_run0 := by decide +kernel

private def box27686_31_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram770_run0.bind (run row27686Orientation.signs 22 0xb1a5b574b174ba93b493b78343b9b387b375b793b573b7a8b375ba93b793b375b793b375b792b265b573b792))).map Grid.toRows)
private def box27686_31_gram770_run32 : Option (Grid 12) := box27686_31_gram770_run32Rows.map Grid.ofRows
private theorem box27686_31_gram770_run32_eq : (box27686_31_gram770_run0.bind (run row27686Orientation.signs 22 0xb1a5b574b174ba93b493b78343b9b387b375b793b573b7a8b375ba93b793b375b793b375b792b265b573b792)) = box27686_31_gram770_run32 := by decide +kernel

private theorem box27686_31_gram770_run : box27686_31_gram768_right.bind (run row27686Orientation.signs 54 0xb1a5b574b174ba93b493b78343b9b387b375b793b573b7a8b375ba93b793b375b793b375b792b265b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b1938173b39887939873a27352739173547153713270a940974087a375a3a0739073a37153717031) = box27686_31_gram770_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb1a5b574b174ba93b493b78343b9b387b375b793b573b7a8b375ba93b793b375b793b375b792b265b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b1938173b39887939873a27352739173547153713270a940974087a375a3a0739073a37153717031 box27686_31_gram770_run0_eq (box27686_31_gram770_run32_eq)

def box27686_31_gram770 : Tree 12 := .close 54 0xb1a5b574b174ba93b493b78343b9b387b375b793b573b7a8b375ba93b793b375b793b375b792b265b573b79292a0a940b26597a392a390a3b573a9b8b7a8ba81b781b198b1938173b39887939873a27352739173547153713270a940974087a375a3a0739073a37153717031
private theorem box27686_31_gram770_checked : box27686_31_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram768_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram770_run (by decide +kernel)

def box27686_31_gram768 : Tree 12 := .split 3 0xa04175a1a471 3 7 (-18770738986534) box27686_31_gram769 box27686_31_gram770
private theorem box27686_31_gram768_checked : box27686_31_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram767_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram768_run box27686_31_gram768_left_eq box27686_31_gram768_right_eq box27686_31_gram769_checked box27686_31_gram770_checked

private def box27686_31_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram767_right.bind (run row27686Orientation.signs 28 0x82a1a273ba8132a0b193a273b398987387a1a03132a097409140b3a887a381a390a3a983a2739173a341a031a940974075a1a471a371a031))).map Grid.toRows)
private def box27686_31_gram771_run0 : Option (Grid 12) := box27686_31_gram771_run0Rows.map Grid.ofRows
private theorem box27686_31_gram771_run0_eq : (box27686_31_gram767_right.bind (run row27686Orientation.signs 28 0x82a1a273ba8132a0b193a273b398987387a1a03132a097409140b3a887a381a390a3a983a2739173a341a031a940974075a1a471a371a031)) = box27686_31_gram771_run0 := by decide +kernel

private theorem box27686_31_gram771_run : box27686_31_gram767_right.bind (run row27686Orientation.signs 28 0x82a1a273ba8132a0b193a273b398987387a1a03132a097409140b3a887a381a390a3a983a2739173a341a031a940974075a1a471a371a031) = box27686_31_gram771_run0 :=
  box27686_31_gram771_run0_eq

private def box27686_31_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram771_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram771_left : Option (Grid 12) := box27686_31_gram771_leftRows.map Grid.ofRows
private theorem box27686_31_gram771_left_eq : splitChild? row27686Orientation.signs box27686_31_gram771_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram771_left := by decide +kernel

private def box27686_31_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram771_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram771_right : Option (Grid 12) := box27686_31_gram771_rightRows.map Grid.ofRows
private theorem box27686_31_gram771_right_eq : splitChild? row27686Orientation.signs box27686_31_gram771_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram771_right := by decide +kernel

private def box27686_31_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram771_left.bind (run row27686Orientation.signs 32 0x7053537250727052753252b6b573b792503192a0a9b8b7a8b2a8b398b26590a387939783a9739873b573a2738273527382a1ba81b7815371a03132a03270a9409740b7a8b3a8b398b19887a375a39873a27391732173a0735073a371537170313270))).map Grid.toRows)
private def box27686_31_gram772_run0 : Option (Grid 12) := box27686_31_gram772_run0Rows.map Grid.ofRows
private theorem box27686_31_gram772_run0_eq : (box27686_31_gram771_left.bind (run row27686Orientation.signs 32 0x7053537250727052753252b6b573b792503192a0a9b8b7a8b2a8b398b26590a387939783a9739873b573a2738273527382a1ba81b7815371a03132a03270a9409740b7a8b3a8b398b19887a375a39873a27391732173a0735073a371537170313270)) = box27686_31_gram772_run0 := by decide +kernel

private def box27686_31_gram772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram772_run0.bind (run row27686Orientation.signs 17 0x7053537250727052753252b6b573b792503192a0a9b8b7a8b2a8b398b26590a38793))).map Grid.toRows)
private def box27686_31_gram772_run32 : Option (Grid 12) := box27686_31_gram772_run32Rows.map Grid.ofRows
private theorem box27686_31_gram772_run32_eq : (box27686_31_gram772_run0.bind (run row27686Orientation.signs 17 0x7053537250727052753252b6b573b792503192a0a9b8b7a8b2a8b398b26590a38793)) = box27686_31_gram772_run32 := by decide +kernel

private theorem box27686_31_gram772_run : box27686_31_gram771_left.bind (run row27686Orientation.signs 49 0x7053537250727052753252b6b573b792503192a0a9b8b7a8b2a8b398b26590a387939783a9739873b573a2738273527382a1ba81b7815371a03132a03270a9409740b7a8b3a8b398b19887a375a39873a27391732173a0735073a371537170313270) = box27686_31_gram772_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x7053537250727052753252b6b573b792503192a0a9b8b7a8b2a8b398b26590a387939783a9739873b573a2738273527382a1ba81b7815371a03132a03270a9409740b7a8b3a8b398b19887a375a39873a27391732173a0735073a371537170313270 box27686_31_gram772_run0_eq (box27686_31_gram772_run32_eq)

def box27686_31_gram772 : Tree 12 := .close 49 0x7053537250727052753252b6b573b792503192a0a9b8b7a8b2a8b398b26590a387939783a9739873b573a2738273527382a1ba81b7815371a03132a03270a9409740b7a8b3a8b398b19887a375a39873a27391732173a0735073a371537170313270
private theorem box27686_31_gram772_checked : box27686_31_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram771_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram772_run (by decide +kernel)

private def box27686_31_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram771_right.bind (run row27686Orientation.signs 32 0x1053537250725041403143b952b6b375b793b573b562b352b732b2a852b6b265b573a2735273b79282a192a032a0a940a9b8b7a8b2a8b398b26590a3879397839873b573a27382735273ba81b78154715371a03132a03270a9409740b7a8b3a8b398b19887a375a381a38793a98398739173a073a37153717031))).map Grid.toRows)
private def box27686_31_gram773_run0 : Option (Grid 12) := box27686_31_gram773_run0Rows.map Grid.ofRows
private theorem box27686_31_gram773_run0_eq : (box27686_31_gram771_right.bind (run row27686Orientation.signs 32 0x1053537250725041403143b952b6b375b793b573b562b352b732b2a852b6b265b573a2735273b79282a192a032a0a940a9b8b7a8b2a8b398b26590a3879397839873b573a27382735273ba81b78154715371a03132a03270a9409740b7a8b3a8b398b19887a375a381a38793a98398739173a073a37153717031)) = box27686_31_gram773_run0 := by decide +kernel

private def box27686_31_gram773_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram773_run0.bind (run row27686Orientation.signs 29 0x1053537250725041403143b952b6b375b793b573b562b352b732b2a852b6b265b573a2735273b79282a192a032a0a940a9b8b7a8b2a8b398b265))).map Grid.toRows)
private def box27686_31_gram773_run32 : Option (Grid 12) := box27686_31_gram773_run32Rows.map Grid.ofRows
private theorem box27686_31_gram773_run32_eq : (box27686_31_gram773_run0.bind (run row27686Orientation.signs 29 0x1053537250725041403143b952b6b375b793b573b562b352b732b2a852b6b265b573a2735273b79282a192a032a0a940a9b8b7a8b2a8b398b265)) = box27686_31_gram773_run32 := by decide +kernel

private theorem box27686_31_gram773_run : box27686_31_gram771_right.bind (run row27686Orientation.signs 61 0x1053537250725041403143b952b6b375b793b573b562b352b732b2a852b6b265b573a2735273b79282a192a032a0a940a9b8b7a8b2a8b398b26590a3879397839873b573a27382735273ba81b78154715371a03132a03270a9409740b7a8b3a8b398b19887a375a381a38793a98398739173a073a37153717031) = box27686_31_gram773_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x1053537250725041403143b952b6b375b793b573b562b352b732b2a852b6b265b573a2735273b79282a192a032a0a940a9b8b7a8b2a8b398b26590a3879397839873b573a27382735273ba81b78154715371a03132a03270a9409740b7a8b3a8b398b19887a375a381a38793a98398739173a073a37153717031 box27686_31_gram773_run0_eq (box27686_31_gram773_run32_eq)

def box27686_31_gram773 : Tree 12 := .close 61 0x1053537250725041403143b952b6b375b793b573b562b352b732b2a852b6b265b573a2735273b79282a192a032a0a940a9b8b7a8b2a8b398b26590a3879397839873b573a27382735273ba81b78154715371a03132a03270a9409740b7a8b3a8b398b19887a375a381a38793a98398739173a073a37153717031
private theorem box27686_31_gram773_checked : box27686_31_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram771_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram773_run (by decide +kernel)

def box27686_31_gram771 : Tree 12 := .split 28 0x82a1a273ba8132a0b193a273b398987387a1a03132a097409140b3a887a381a390a3a983a2739173a341a031a940974075a1a471a371a031 3 7 (-18770738986534) box27686_31_gram772 box27686_31_gram773
private theorem box27686_31_gram771_checked : box27686_31_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram767_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram771_run box27686_31_gram771_left_eq box27686_31_gram771_right_eq box27686_31_gram772_checked box27686_31_gram773_checked

def box27686_31_gram767 : Tree 12 := .split 21 0x90739840974080a380918471a041403187a38493a073985395439143a4715471a3715371437197417031 1 10 (152168384766561) box27686_31_gram768 box27686_31_gram771
private theorem box27686_31_gram767_checked : box27686_31_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram766_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram767_run box27686_31_gram767_left_eq box27686_31_gram767_right_eq box27686_31_gram768_checked box27686_31_gram771_checked

private def box27686_31_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram766_right.bind (run row27686Orientation.signs 23 0x984090a380a38471a03140313270a94087a38493a983a07380739853954387a1a4715471a3715371437197417031))).map Grid.toRows)
private def box27686_31_gram774_run0 : Option (Grid 12) := box27686_31_gram774_run0Rows.map Grid.ofRows
private theorem box27686_31_gram774_run0_eq : (box27686_31_gram766_right.bind (run row27686Orientation.signs 23 0x984090a380a38471a03140313270a94087a38493a983a07380739853954387a1a4715471a3715371437197417031)) = box27686_31_gram774_run0 := by decide +kernel

private theorem box27686_31_gram774_run : box27686_31_gram766_right.bind (run row27686Orientation.signs 23 0x984090a380a38471a03140313270a94087a38493a983a07380739853954387a1a4715471a3715371437197417031) = box27686_31_gram774_run0 :=
  box27686_31_gram774_run0_eq

private def box27686_31_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram774_run0 0 0 1 10 (152168384766561) false).map Grid.toRows)
private def box27686_31_gram774_left : Option (Grid 12) := box27686_31_gram774_leftRows.map Grid.ofRows
private theorem box27686_31_gram774_left_eq : splitChild? row27686Orientation.signs box27686_31_gram774_run0 0 0 1 10 (152168384766561) false = box27686_31_gram774_left := by decide +kernel

private def box27686_31_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram774_run0 0 0 1 10 (152168384766561) true).map Grid.toRows)
private def box27686_31_gram774_right : Option (Grid 12) := box27686_31_gram774_rightRows.map Grid.ofRows
private theorem box27686_31_gram774_right_eq : splitChild? row27686Orientation.signs box27686_31_gram774_run0 0 0 1 10 (152168384766561) true = box27686_31_gram774_right := by decide +kernel

private def box27686_31_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram774_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_31_gram775_run0 : Option (Grid 12) := box27686_31_gram775_run0Rows.map Grid.ofRows
private theorem box27686_31_gram775_run0_eq : (box27686_31_gram774_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_31_gram775_run0 := by decide +kernel

private theorem box27686_31_gram775_run : box27686_31_gram774_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_31_gram775_run0 :=
  box27686_31_gram775_run0_eq

private def box27686_31_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram775_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram775_left : Option (Grid 12) := box27686_31_gram775_leftRows.map Grid.ofRows
private theorem box27686_31_gram775_left_eq : splitChild? row27686Orientation.signs box27686_31_gram775_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram775_left := by decide +kernel

private def box27686_31_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram775_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram775_right : Option (Grid 12) := box27686_31_gram775_rightRows.map Grid.ofRows
private theorem box27686_31_gram775_right_eq : splitChild? row27686Orientation.signs box27686_31_gram775_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram775_right := by decide +kernel

private def box27686_31_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram775_left.bind (run row27686Orientation.signs 14 0x60525031632052736052537150314031327075a35273537143717031))).map Grid.toRows)
private def box27686_31_gram776_run0 : Option (Grid 12) := box27686_31_gram776_run0Rows.map Grid.ofRows
private theorem box27686_31_gram776_run0_eq : (box27686_31_gram775_left.bind (run row27686Orientation.signs 14 0x60525031632052736052537150314031327075a35273537143717031)) = box27686_31_gram776_run0 := by decide +kernel

private theorem box27686_31_gram776_run : box27686_31_gram775_left.bind (run row27686Orientation.signs 14 0x60525031632052736052537150314031327075a35273537143717031) = box27686_31_gram776_run0 :=
  box27686_31_gram776_run0_eq

private def box27686_31_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram776_run0 0 0 1 7 (-103255660246080) false).map Grid.toRows)
private def box27686_31_gram776_left : Option (Grid 12) := box27686_31_gram776_leftRows.map Grid.ofRows
private theorem box27686_31_gram776_left_eq : splitChild? row27686Orientation.signs box27686_31_gram776_run0 0 0 1 7 (-103255660246080) false = box27686_31_gram776_left := by decide +kernel

private def box27686_31_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram776_run0 0 0 1 7 (-103255660246080) true).map Grid.toRows)
private def box27686_31_gram776_right : Option (Grid 12) := box27686_31_gram776_rightRows.map Grid.ofRows
private theorem box27686_31_gram776_right_eq : splitChild? row27686Orientation.signs box27686_31_gram776_run0 0 0 1 7 (-103255660246080) true = box27686_31_gram776_right := by decide +kernel

private def box27686_31_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram776_left.bind (run row27686Orientation.signs 32 0x219696a561a5a695a9659265a6939573a653965263525371a9409740529675a392a390a39673957352737653635276325371a0414031962192a096703270a9409740914061a590a3a27352732173a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram777_run0 : Option (Grid 12) := box27686_31_gram777_run0Rows.map Grid.ofRows
private theorem box27686_31_gram777_run0_eq : (box27686_31_gram776_left.bind (run row27686Orientation.signs 32 0x219696a561a5a695a9659265a6939573a653965263525371a9409740529675a392a390a39673957352737653635276325371a0414031962192a096703270a9409740914061a590a3a27352732173a073a65376539143635275a1a471a3716371537143717031)) = box27686_31_gram777_run0 := by decide +kernel

private def box27686_31_gram777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram777_run0.bind (run row27686Orientation.signs 19 0x219696a561a5a695a9659265a6939573a653965263525371a9409740529675a392a390a39673))).map Grid.toRows)
private def box27686_31_gram777_run32 : Option (Grid 12) := box27686_31_gram777_run32Rows.map Grid.ofRows
private theorem box27686_31_gram777_run32_eq : (box27686_31_gram777_run0.bind (run row27686Orientation.signs 19 0x219696a561a5a695a9659265a6939573a653965263525371a9409740529675a392a390a39673)) = box27686_31_gram777_run32 := by decide +kernel

private theorem box27686_31_gram777_run : box27686_31_gram776_left.bind (run row27686Orientation.signs 51 0x219696a561a5a695a9659265a6939573a653965263525371a9409740529675a392a390a39673957352737653635276325371a0414031962192a096703270a9409740914061a590a3a27352732173a073a65376539143635275a1a471a3716371537143717031) = box27686_31_gram777_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x219696a561a5a695a9659265a6939573a653965263525371a9409740529675a392a390a39673957352737653635276325371a0414031962192a096703270a9409740914061a590a3a27352732173a073a65376539143635275a1a471a3716371537143717031 box27686_31_gram777_run0_eq (box27686_31_gram777_run32_eq)

def box27686_31_gram777 : Tree 12 := .close 51 0x219696a561a5a695a9659265a6939573a653965263525371a9409740529675a392a390a39673957352737653635276325371a0414031962192a096703270a9409740914061a590a3a27352732173a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_31_gram777_checked : box27686_31_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram776_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram777_run (by decide +kernel)

private def box27686_31_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram776_right.bind (run row27686Orientation.signs 32 0x92659273975395629652529696a392a39573a2735273635296713270a9409740914061a5a67575a390a3a073a653765391436352a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram778_run0 : Option (Grid 12) := box27686_31_gram778_run0Rows.map Grid.ofRows
private theorem box27686_31_gram778_run0_eq : (box27686_31_gram776_right.bind (run row27686Orientation.signs 32 0x92659273975395629652529696a392a39573a2735273635296713270a9409740914061a5a67575a390a3a073a653765391436352a471a3716371537143717031)) = box27686_31_gram778_run0 := by decide +kernel

private theorem box27686_31_gram778_run : box27686_31_gram776_right.bind (run row27686Orientation.signs 32 0x92659273975395629652529696a392a39573a2735273635296713270a9409740914061a5a67575a390a3a073a653765391436352a471a3716371537143717031) = box27686_31_gram778_run0 :=
  box27686_31_gram778_run0_eq

def box27686_31_gram778 : Tree 12 := .close 32 0x92659273975395629652529696a392a39573a2735273635296713270a9409740914061a5a67575a390a3a073a653765391436352a471a3716371537143717031
private theorem box27686_31_gram778_checked : box27686_31_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram776_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram778_run (by decide +kernel)

def box27686_31_gram776 : Tree 12 := .split 14 0x60525031632052736052537150314031327075a35273537143717031 1 7 (-103255660246080) box27686_31_gram777 box27686_31_gram778
private theorem box27686_31_gram776_checked : box27686_31_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram775_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram776_run box27686_31_gram776_left_eq box27686_31_gram776_right_eq box27686_31_gram777_checked box27686_31_gram778_checked

private def box27686_31_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram775_right.bind (run row27686Orientation.signs 20 0x76326352632098735273605287a13270a940974087a375a390a352738173a0735073a37153717031))).map Grid.toRows)
private def box27686_31_gram779_run0 : Option (Grid 12) := box27686_31_gram779_run0Rows.map Grid.ofRows
private theorem box27686_31_gram779_run0_eq : (box27686_31_gram775_right.bind (run row27686Orientation.signs 20 0x76326352632098735273605287a13270a940974087a375a390a352738173a0735073a37153717031)) = box27686_31_gram779_run0 := by decide +kernel

private theorem box27686_31_gram779_run : box27686_31_gram775_right.bind (run row27686Orientation.signs 20 0x76326352632098735273605287a13270a940974087a375a390a352738173a0735073a37153717031) = box27686_31_gram779_run0 :=
  box27686_31_gram779_run0_eq

private def box27686_31_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram779_run0 0 0 1 7 (-103255660246080) false).map Grid.toRows)
private def box27686_31_gram779_left : Option (Grid 12) := box27686_31_gram779_leftRows.map Grid.ofRows
private theorem box27686_31_gram779_left_eq : splitChild? row27686Orientation.signs box27686_31_gram779_run0 0 0 1 7 (-103255660246080) false = box27686_31_gram779_left := by decide +kernel

private def box27686_31_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram779_run0 0 0 1 7 (-103255660246080) true).map Grid.toRows)
private def box27686_31_gram779_right : Option (Grid 12) := box27686_31_gram779_rightRows.map Grid.ofRows
private theorem box27686_31_gram779_right_eq : splitChild? row27686Orientation.signs box27686_31_gram779_run0 0 0 1 7 (-103255660246080) true = box27686_31_gram779_right := by decide +kernel

private def box27686_31_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram779_left.bind (run row27686Orientation.signs 32 0x76b3b7a3ba937693a9539753769295629652b3526352b532b26192a0a940974096b8b398b19895b6529661a5b26592a390a3b19398739673b57395738173a6537692635276325371a05150318621632192a0a940974086b9b39861a5b794b18475a392a390a387938493b7839873a2738273527381732173a653635296715371a051874140313270a9409740914061a587a375a390a3849352738173a0735073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram780_run0 : Option (Grid 12) := box27686_31_gram780_run0Rows.map Grid.ofRows
private theorem box27686_31_gram780_run0_eq : (box27686_31_gram779_left.bind (run row27686Orientation.signs 32 0x76b3b7a3ba937693a9539753769295629652b3526352b532b26192a0a940974096b8b398b19895b6529661a5b26592a390a3b19398739673b57395738173a6537692635276325371a05150318621632192a0a940974086b9b39861a5b794b18475a392a390a387938493b7839873a2738273527381732173a653635296715371a051874140313270a9409740914061a587a375a390a3849352738173a0735073a65376539143635275a1a471a3716371537143717031)) = box27686_31_gram780_run0 := by decide +kernel

private def box27686_31_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram780_run0.bind (run row27686Orientation.signs 32 0x76b3b7a3ba937693a9539753769295629652b3526352b532b26192a0a940974096b8b398b19895b6529661a5b26592a390a3b19398739673b57395738173a6537692635276325371a05150318621632192a0a940974086b9b39861a5b794b18475a392a390a387938493b7839873a273827352738173))).map Grid.toRows)
private def box27686_31_gram780_run32 : Option (Grid 12) := box27686_31_gram780_run32Rows.map Grid.ofRows
private theorem box27686_31_gram780_run32_eq : (box27686_31_gram780_run0.bind (run row27686Orientation.signs 32 0x76b3b7a3ba937693a9539753769295629652b3526352b532b26192a0a940974096b8b398b19895b6529661a5b26592a390a3b19398739673b57395738173a6537692635276325371a05150318621632192a0a940974086b9b39861a5b794b18475a392a390a387938493b7839873a273827352738173)) = box27686_31_gram780_run32 := by decide +kernel

private def box27686_31_gram780_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram780_run32.bind (run row27686Orientation.signs 27 0x76b3b7a3ba937693a9539753769295629652b3526352b532b26192a0a940974096b8b398b19895b6529661a5b26592a390a3b1939873))).map Grid.toRows)
private def box27686_31_gram780_run64 : Option (Grid 12) := box27686_31_gram780_run64Rows.map Grid.ofRows
private theorem box27686_31_gram780_run64_eq : (box27686_31_gram780_run32.bind (run row27686Orientation.signs 27 0x76b3b7a3ba937693a9539753769295629652b3526352b532b26192a0a940974096b8b398b19895b6529661a5b26592a390a3b1939873)) = box27686_31_gram780_run64 := by decide +kernel

private theorem box27686_31_gram780_run : box27686_31_gram779_left.bind (run row27686Orientation.signs 91 0x76b3b7a3ba937693a9539753769295629652b3526352b532b26192a0a940974096b8b398b19895b6529661a5b26592a390a3b19398739673b57395738173a6537692635276325371a05150318621632192a0a940974086b9b39861a5b794b18475a392a390a387938493b7839873a2738273527381732173a653635296715371a051874140313270a9409740914061a587a375a390a3849352738173a0735073a65376539143635275a1a471a3716371537143717031) = box27686_31_gram780_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x76b3b7a3ba937693a9539753769295629652b3526352b532b26192a0a940974096b8b398b19895b6529661a5b26592a390a3b19398739673b57395738173a6537692635276325371a05150318621632192a0a940974086b9b39861a5b794b18475a392a390a387938493b7839873a2738273527381732173a653635296715371a051874140313270a9409740914061a587a375a390a3849352738173a0735073a65376539143635275a1a471a3716371537143717031 box27686_31_gram780_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x76b3b7a3ba937693a9539753769295629652b3526352b532b26192a0a940974096b8b398b19895b6529661a5b26592a390a3b19398739673b57395738173a6537692635276325371a05150318621632192a0a940974086b9b39861a5b794b18475a392a390a387938493b7839873a273827352738173 box27686_31_gram780_run32_eq (box27686_31_gram780_run64_eq))

def box27686_31_gram780 : Tree 12 := .close 91 0x76b3b7a3ba937693a9539753769295629652b3526352b532b26192a0a940974096b8b398b19895b6529661a5b26592a390a3b19398739673b57395738173a6537692635276325371a05150318621632192a0a940974086b9b39861a5b794b18475a392a390a387938493b7839873a2738273527381732173a653635296715371a051874140313270a9409740914061a587a375a390a3849352738173a0735073a65376539143635275a1a471a3716371537143717031
private theorem box27686_31_gram780_checked : box27686_31_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram779_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram780_run (by decide +kernel)

private def box27686_31_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram779_right.bind (run row27686Orientation.signs 32 0x926592a39573a9539562965292a0a9409740529696a392a39573a2735273a6536352967140313270a9409740914061a5a67575a390a35273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram781_run0 : Option (Grid 12) := box27686_31_gram781_run0Rows.map Grid.ofRows
private theorem box27686_31_gram781_run0_eq : (box27686_31_gram779_right.bind (run row27686Orientation.signs 32 0x926592a39573a9539562965292a0a9409740529696a392a39573a2735273a6536352967140313270a9409740914061a5a67575a390a35273a073a65376539143635275a1a471a3716371537143717031)) = box27686_31_gram781_run0 := by decide +kernel

private def box27686_31_gram781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram781_run0.bind (run row27686Orientation.signs 8 0x926592a39573a9539562965292a0a940))).map Grid.toRows)
private def box27686_31_gram781_run32 : Option (Grid 12) := box27686_31_gram781_run32Rows.map Grid.ofRows
private theorem box27686_31_gram781_run32_eq : (box27686_31_gram781_run0.bind (run row27686Orientation.signs 8 0x926592a39573a9539562965292a0a940)) = box27686_31_gram781_run32 := by decide +kernel

private theorem box27686_31_gram781_run : box27686_31_gram779_right.bind (run row27686Orientation.signs 40 0x926592a39573a9539562965292a0a9409740529696a392a39573a2735273a6536352967140313270a9409740914061a5a67575a390a35273a073a65376539143635275a1a471a3716371537143717031) = box27686_31_gram781_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x926592a39573a9539562965292a0a9409740529696a392a39573a2735273a6536352967140313270a9409740914061a5a67575a390a35273a073a65376539143635275a1a471a3716371537143717031 box27686_31_gram781_run0_eq (box27686_31_gram781_run32_eq)

def box27686_31_gram781 : Tree 12 := .close 40 0x926592a39573a9539562965292a0a9409740529696a392a39573a2735273a6536352967140313270a9409740914061a5a67575a390a35273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_31_gram781_checked : box27686_31_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram779_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram781_run (by decide +kernel)

def box27686_31_gram779 : Tree 12 := .split 20 0x76326352632098735273605287a13270a940974087a375a390a352738173a0735073a37153717031 1 7 (-103255660246080) box27686_31_gram780 box27686_31_gram781
private theorem box27686_31_gram779_checked : box27686_31_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram775_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram779_run box27686_31_gram779_left_eq box27686_31_gram779_right_eq box27686_31_gram780_checked box27686_31_gram781_checked

def box27686_31_gram775 : Tree 12 := .split 1 0x75a1 3 7 (-18770738986534) box27686_31_gram776 box27686_31_gram779
private theorem box27686_31_gram775_checked : box27686_31_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram774_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram775_run box27686_31_gram775_left_eq box27686_31_gram775_right_eq box27686_31_gram776_checked box27686_31_gram779_checked

private def box27686_31_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram774_right.bind (run row27686Orientation.signs 32 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783b083b573a273827352732173a6539652635292a032a0a940b7a8b39895b696a392a390a3b7839873b5739573a2735273a653635287a1ba81a0315031632196a032a0a9409740a620b7a8b39887a375a381a321a390a3b193b7839873a27352732173605287a1ba815371a341a0315031403132a0a94097406320b3a8b39875a381a3b1939873a2735273a0739143605287a175a1a47153714371a341a031703132a097409140b3a887a381a371a390a3a983a2735273507375a1a471a371a031))).map Grid.toRows)
private def box27686_31_gram782_run0 : Option (Grid 12) := box27686_31_gram782_run0Rows.map Grid.ofRows
private theorem box27686_31_gram782_run0_eq : (box27686_31_gram774_right.bind (run row27686Orientation.signs 32 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783b083b573a273827352732173a6539652635292a032a0a940b7a8b39895b696a392a390a3b7839873b5739573a2735273a653635287a1ba81a0315031632196a032a0a9409740a620b7a8b39887a375a381a321a390a3b193b7839873a27352732173605287a1ba815371a341a0315031403132a0a94097406320b3a8b39875a381a3b1939873a2735273a0739143605287a175a1a47153714371a341a031703132a097409140b3a887a381a371a390a3a983a2735273507375a1a471a371a031)) = box27686_31_gram782_run0 := by decide +kernel

private def box27686_31_gram782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram782_run0.bind (run row27686Orientation.signs 32 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783b083b573a273827352732173a6539652635292a032a0a940b7a8b39895b696a392a390a3b7839873b5739573a2735273a653635287a1ba81a0315031632196a032a0a9409740a620b7a8b39887a375a381a321a390a3b193b7839873a27352732173605287a1ba815371a341a0315031403132a0a94097406320b3a8b39875a3))).map Grid.toRows)
private def box27686_31_gram782_run32 : Option (Grid 12) := box27686_31_gram782_run32Rows.map Grid.ofRows
private theorem box27686_31_gram782_run32_eq : (box27686_31_gram782_run0.bind (run row27686Orientation.signs 32 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783b083b573a273827352732173a6539652635292a032a0a940b7a8b39895b696a392a390a3b7839873b5739573a2735273a653635287a1ba81a0315031632196a032a0a9409740a620b7a8b39887a375a381a321a390a3b193b7839873a27352732173605287a1ba815371a341a0315031403132a0a94097406320b3a8b39875a3)) = box27686_31_gram782_run32 := by decide +kernel

private def box27686_31_gram782_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram782_run32.bind (run row27686Orientation.signs 32 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783b083b573a273827352732173a6539652635292a032a0a940b7a8b39895b696a392a390a3b7839873b5739573a2735273a653635287a1ba81a0315031632196a0))).map Grid.toRows)
private def box27686_31_gram782_run64 : Option (Grid 12) := box27686_31_gram782_run64Rows.map Grid.ofRows
private theorem box27686_31_gram782_run64_eq : (box27686_31_gram782_run32.bind (run row27686Orientation.signs 32 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783b083b573a273827352732173a6539652635292a032a0a940b7a8b39895b696a392a390a3b7839873b5739573a2735273a653635287a1ba81a0315031632196a0)) = box27686_31_gram782_run64 := by decide +kernel

private def box27686_31_gram782_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram782_run64.bind (run row27686Orientation.signs 32 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783))).map Grid.toRows)
private def box27686_31_gram782_run96 : Option (Grid 12) := box27686_31_gram782_run96Rows.map Grid.ofRows
private theorem box27686_31_gram782_run96_eq : (box27686_31_gram782_run64.bind (run row27686Orientation.signs 32 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783)) = box27686_31_gram782_run96 := by decide +kernel

private def box27686_31_gram782_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram782_run96.bind (run row27686Orientation.signs 7 0x63b8b3a8ba98b39898b696526352))).map Grid.toRows)
private def box27686_31_gram782_run128 : Option (Grid 12) := box27686_31_gram782_run128Rows.map Grid.ofRows
private theorem box27686_31_gram782_run128_eq : (box27686_31_gram782_run96.bind (run row27686Orientation.signs 7 0x63b8b3a8ba98b39898b696526352)) = box27686_31_gram782_run128 := by decide +kernel

private theorem box27686_31_gram782_run : box27686_31_gram774_right.bind (run row27686Orientation.signs 135 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783b083b573a273827352732173a6539652635292a032a0a940b7a8b39895b696a392a390a3b7839873b5739573a2735273a653635287a1ba81a0315031632196a032a0a9409740a620b7a8b39887a375a381a321a390a3b193b7839873a27352732173605287a1ba815371a341a0315031403132a0a94097406320b3a8b39875a381a3b1939873a2735273a0739143605287a175a1a47153714371a341a031703132a097409140b3a887a381a371a390a3a983a2735273507375a1a471a371a031) = box27686_31_gram782_run128 :=
  run_from_eq row27686Orientation.signs 32 103 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783b083b573a273827352732173a6539652635292a032a0a940b7a8b39895b696a392a390a3b7839873b5739573a2735273a653635287a1ba81a0315031632196a032a0a9409740a620b7a8b39887a375a381a321a390a3b193b7839873a27352732173605287a1ba815371a341a0315031403132a0a94097406320b3a8b39875a381a3b1939873a2735273a0739143605287a175a1a47153714371a341a031703132a097409140b3a887a381a371a390a3a983a2735273507375a1a471a371a031 box27686_31_gram782_run0_eq (run_from_eq row27686Orientation.signs 32 71 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783b083b573a273827352732173a6539652635292a032a0a940b7a8b39895b696a392a390a3b7839873b5739573a2735273a653635287a1ba81a0315031632196a032a0a9409740a620b7a8b39887a375a381a321a390a3b193b7839873a27352732173605287a1ba815371a341a0315031403132a0a94097406320b3a8b39875a3 box27686_31_gram782_run32_eq (run_from_eq row27686Orientation.signs 32 39 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783b083b573a273827352732173a6539652635292a032a0a940b7a8b39895b696a392a390a3b7839873b5739573a2735273a653635287a1ba81a0315031632196a0 box27686_31_gram782_run64_eq (run_from_eq row27686Orientation.signs 32 7 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783 box27686_31_gram782_run96_eq (box27686_31_gram782_run128_eq))))

def box27686_31_gram782 : Tree 12 := .close 135 0x63b8b3a8ba98b39898b696526352862132a0ba9086b996b898b695b6529661a5b06592a321a3b573a273827352732173a653965263526052862192a032a086b995b6529661a592a321a390a3b783b083b573a273827352732173a6539652635292a032a0a940b7a8b39895b696a392a390a3b7839873b5739573a2735273a653635287a1ba81a0315031632196a032a0a9409740a620b7a8b39887a375a381a321a390a3b193b7839873a27352732173605287a1ba815371a341a0315031403132a0a94097406320b3a8b39875a381a3b1939873a2735273a0739143605287a175a1a47153714371a341a031703132a097409140b3a887a381a371a390a3a983a2735273507375a1a471a371a031
private theorem box27686_31_gram782_checked : box27686_31_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram774_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram782_run (by decide +kernel)

def box27686_31_gram774 : Tree 12 := .split 23 0x984090a380a38471a03140313270a94087a38493a983a07380739853954387a1a4715471a3715371437197417031 1 10 (152168384766561) box27686_31_gram775 box27686_31_gram782
private theorem box27686_31_gram774_checked : box27686_31_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram766_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram774_run box27686_31_gram774_left_eq box27686_31_gram774_right_eq box27686_31_gram775_checked box27686_31_gram782_checked

def box27686_31_gram766 : Tree 12 := .split 3 0x75a3a3715371 1 7 (-108857933793625) box27686_31_gram767 box27686_31_gram774
theorem box27686_31_gram766_checked : box27686_31_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram765_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram766_run box27686_31_gram766_left_eq box27686_31_gram766_right_eq box27686_31_gram767_checked box27686_31_gram774_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
