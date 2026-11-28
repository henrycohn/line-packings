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
private theorem box27686_31_gram2366_run : box27686_31_gram2365_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2365_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2365_left

private def box27686_31_gram2366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2365_left 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram2366_left : Option (Grid 12) := box27686_31_gram2366_leftRows.map Grid.ofRows
private theorem box27686_31_gram2366_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2365_left 0 0 1 7 (-84797596348971) false = box27686_31_gram2366_left := by decide +kernel

private def box27686_31_gram2366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2365_left 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram2366_right : Option (Grid 12) := box27686_31_gram2366_rightRows.map Grid.ofRows
private theorem box27686_31_gram2366_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2365_left 0 0 1 7 (-84797596348971) true = box27686_31_gram2366_right := by decide +kernel

private def box27686_31_gram2367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2366_left.bind (run row27686Orientation.signs 32 0xb7a8ba81b78184718741b198b19381939140b39898a390a3a94090a38493a9839873a073a05170515031a9409740981087a3a07380735371a34150419731403187a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram2367_run0 : Option (Grid 12) := box27686_31_gram2367_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2367_run0_eq : (box27686_31_gram2366_left.bind (run row27686Orientation.signs 32 0xb7a8ba81b78184718741b198b19381939140b39898a390a3a94090a38493a9839873a073a05170515031a9409740981087a3a07380735371a34150419731403187a3914375a1a471a37143717031)) = box27686_31_gram2367_run0 := by decide +kernel

private def box27686_31_gram2367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2367_run0.bind (run row27686Orientation.signs 7 0xb7a8ba81b78184718741b198b193))).map Grid.toRows)
private def box27686_31_gram2367_run32 : Option (Grid 12) := box27686_31_gram2367_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2367_run32_eq : (box27686_31_gram2367_run0.bind (run row27686Orientation.signs 7 0xb7a8ba81b78184718741b198b193)) = box27686_31_gram2367_run32 := by decide +kernel

private theorem box27686_31_gram2367_run : box27686_31_gram2366_left.bind (run row27686Orientation.signs 39 0xb7a8ba81b78184718741b198b19381939140b39898a390a3a94090a38493a9839873a073a05170515031a9409740981087a3a07380735371a34150419731403187a3914375a1a471a37143717031) = box27686_31_gram2367_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb7a8ba81b78184718741b198b19381939140b39898a390a3a94090a38493a9839873a073a05170515031a9409740981087a3a07380735371a34150419731403187a3914375a1a471a37143717031 box27686_31_gram2367_run0_eq (box27686_31_gram2367_run32_eq)

private def box27686_31_gram2367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2367_run32 0 0 3 7 (28094819297768) false).map Grid.toRows)
private def box27686_31_gram2367_left : Option (Grid 12) := box27686_31_gram2367_leftRows.map Grid.ofRows
private theorem box27686_31_gram2367_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2367_run32 0 0 3 7 (28094819297768) false = box27686_31_gram2367_left := by decide +kernel

private def box27686_31_gram2367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2367_run32 0 0 3 7 (28094819297768) true).map Grid.toRows)
private def box27686_31_gram2367_right : Option (Grid 12) := box27686_31_gram2367_rightRows.map Grid.ofRows
private theorem box27686_31_gram2367_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2367_run32 0 0 3 7 (28094819297768) true = box27686_31_gram2367_right := by decide +kernel

private def box27686_31_gram2368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2367_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573a273b732a341b7a8b398b26587939873b5735273b79292a03270a9409740b26587a392a390a39783b573a2735273a073a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram2368_run0 : Option (Grid 12) := box27686_31_gram2368_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2368_run0_eq : (box27686_31_gram2367_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573a273b732a341b7a8b398b26587939873b5735273b79292a03270a9409740b26587a392a390a39783b573a2735273a073a3715371437170313270)) = box27686_31_gram2368_run0 := by decide +kernel

private def box27686_31_gram2368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2368_run0.bind (run row27686Orientation.signs 2 0x52b6b265))).map Grid.toRows)
private def box27686_31_gram2368_run32 : Option (Grid 12) := box27686_31_gram2368_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2368_run32_eq : (box27686_31_gram2368_run0.bind (run row27686Orientation.signs 2 0x52b6b265)) = box27686_31_gram2368_run32 := by decide +kernel

private theorem box27686_31_gram2368_run : box27686_31_gram2367_left.bind (run row27686Orientation.signs 34 0x52b6b265b2a3ba73b573a273b732a341b7a8b398b26587939873b5735273b79292a03270a9409740b26587a392a390a39783b573a2735273a073a3715371437170313270) = box27686_31_gram2368_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b265b2a3ba73b573a273b732a341b7a8b398b26587939873b5735273b79292a03270a9409740b26587a392a390a39783b573a2735273a073a3715371437170313270 box27686_31_gram2368_run0_eq (box27686_31_gram2368_run32_eq)

def box27686_31_gram2368 : Tree 12 := .close 34 0x52b6b265b2a3ba73b573a273b732a341b7a8b398b26587939873b5735273b79292a03270a9409740b26587a392a390a39783b573a2735273a073a3715371437170313270
private theorem box27686_31_gram2368_checked : box27686_31_gram2368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2367_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2368_run (by decide +kernel)

private def box27686_31_gram2369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2367_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b781b281b7a8b398b198b265b184917498a39783b5738273527381732173ba81b7818741a3413270a940b398b198917498a387a390a38493a9839783a073a37143717031))).map Grid.toRows)
private def box27686_31_gram2369_run0 : Option (Grid 12) := box27686_31_gram2369_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2369_run0_eq : (box27686_31_gram2367_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b781b281b7a8b398b198b265b184917498a39783b5738273527381732173ba81b7818741a3413270a940b398b198917498a387a390a38493a9839783a073a37143717031)) = box27686_31_gram2369_run0 := by decide +kernel

private def box27686_31_gram2369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2369_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b273b732b781b281))).map Grid.toRows)
private def box27686_31_gram2369_run32 : Option (Grid 12) := box27686_31_gram2369_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2369_run32_eq : (box27686_31_gram2369_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b273b732b781b281)) = box27686_31_gram2369_run32 := by decide +kernel

private theorem box27686_31_gram2369_run : box27686_31_gram2367_right.bind (run row27686Orientation.signs 39 0x52b6b265b573b273b732b781b281b7a8b398b198b265b184917498a39783b5738273527381732173ba81b7818741a3413270a940b398b198917498a387a390a38493a9839783a073a37143717031) = box27686_31_gram2369_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b265b573b273b732b781b281b7a8b398b198b265b184917498a39783b5738273527381732173ba81b7818741a3413270a940b398b198917498a387a390a38493a9839783a073a37143717031 box27686_31_gram2369_run0_eq (box27686_31_gram2369_run32_eq)

def box27686_31_gram2369 : Tree 12 := .close 39 0x52b6b265b573b273b732b781b281b7a8b398b198b265b184917498a39783b5738273527381732173ba81b7818741a3413270a940b398b198917498a387a390a38493a9839783a073a37143717031
private theorem box27686_31_gram2369_checked : box27686_31_gram2369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2367_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2369_run (by decide +kernel)

def box27686_31_gram2367 : Tree 12 := .split 39 0xb7a8ba81b78184718741b198b19381939140b39898a390a3a94090a38493a9839873a073a05170515031a9409740981087a3a07380735371a34150419731403187a3914375a1a471a37143717031 3 7 (28094819297768) box27686_31_gram2368 box27686_31_gram2369
private theorem box27686_31_gram2367_checked : box27686_31_gram2367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2366_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2367_run box27686_31_gram2367_left_eq box27686_31_gram2367_right_eq box27686_31_gram2368_checked box27686_31_gram2369_checked

private def box27686_31_gram2370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2366_right.bind (run row27686Orientation.signs 32 0x84719740914090a381939873a9409740914097a390a3a983a073a051705150415031a940984087a3a0738073847154715371a341403184a7a67587a3914387a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_31_gram2370_run0 : Option (Grid 12) := box27686_31_gram2370_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2370_run0_eq : (box27686_31_gram2366_right.bind (run row27686Orientation.signs 32 0x84719740914090a381939873a9409740914097a390a3a983a073a051705150415031a940984087a3a0738073847154715371a341403184a7a67587a3914387a175a1a471a371637143717031)) = box27686_31_gram2370_run0 := by decide +kernel

private def box27686_31_gram2370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2370_run0.bind (run row27686Orientation.signs 6 0x84719740914090a381939873))).map Grid.toRows)
private def box27686_31_gram2370_run32 : Option (Grid 12) := box27686_31_gram2370_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2370_run32_eq : (box27686_31_gram2370_run0.bind (run row27686Orientation.signs 6 0x84719740914090a381939873)) = box27686_31_gram2370_run32 := by decide +kernel

private theorem box27686_31_gram2370_run : box27686_31_gram2366_right.bind (run row27686Orientation.signs 38 0x84719740914090a381939873a9409740914097a390a3a983a073a051705150415031a940984087a3a0738073847154715371a341403184a7a67587a3914387a175a1a471a371637143717031) = box27686_31_gram2370_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x84719740914090a381939873a9409740914097a390a3a983a073a051705150415031a940984087a3a0738073847154715371a341403184a7a67587a3914387a175a1a471a371637143717031 box27686_31_gram2370_run0_eq (box27686_31_gram2370_run32_eq)

private def box27686_31_gram2370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2370_run32 0 0 3 7 (28094819297768) false).map Grid.toRows)
private def box27686_31_gram2370_left : Option (Grid 12) := box27686_31_gram2370_leftRows.map Grid.ofRows
private theorem box27686_31_gram2370_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2370_run32 0 0 3 7 (28094819297768) false = box27686_31_gram2370_left := by decide +kernel

private def box27686_31_gram2370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2370_run32 0 0 3 7 (28094819297768) true).map Grid.toRows)
private def box27686_31_gram2370_right : Option (Grid 12) := box27686_31_gram2370_rightRows.map Grid.ofRows
private theorem box27686_31_gram2370_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2370_run32 0 0 3 7 (28094819297768) true = box27686_31_gram2370_right := by decide +kernel

private def box27686_31_gram2371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2370_left.bind (run row27686Orientation.signs 32 0x549395639653956263a996b863b8b398a68598a396a385736352957185718741a621862192a0a94086b996b861a598a396a392a390a39873a2738273527381732173a65363529671874186213270a940974061a587a390a3a98397838273527381732173a073a65376536352847170518741a341503140313270a94087a390a384938193a98398735273a0736372a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram2371_run0 : Option (Grid 12) := box27686_31_gram2371_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2371_run0_eq : (box27686_31_gram2370_left.bind (run row27686Orientation.signs 32 0x549395639653956263a996b863b8b398a68598a396a385736352957185718741a621862192a0a94086b996b861a598a396a392a390a39873a2738273527381732173a65363529671874186213270a940974061a587a390a3a98397838273527381732173a073a65376536352847170518741a341503140313270a94087a390a384938193a98398735273a0736372a3715371437170313270)) = box27686_31_gram2371_run0 := by decide +kernel

private def box27686_31_gram2371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2371_run0.bind (run row27686Orientation.signs 32 0x549395639653956263a996b863b8b398a68598a396a385736352957185718741a621862192a0a94086b996b861a598a396a392a390a39873a2738273527381732173a65363529671874186213270a940974061a587a390a3))).map Grid.toRows)
private def box27686_31_gram2371_run32 : Option (Grid 12) := box27686_31_gram2371_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2371_run32_eq : (box27686_31_gram2371_run0.bind (run row27686Orientation.signs 32 0x549395639653956263a996b863b8b398a68598a396a385736352957185718741a621862192a0a94086b996b861a598a396a392a390a39873a2738273527381732173a65363529671874186213270a940974061a587a390a3)) = box27686_31_gram2371_run32 := by decide +kernel

private def box27686_31_gram2371_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2371_run32.bind (run row27686Orientation.signs 12 0x549395639653956263a996b863b8b398a68598a396a38573))).map Grid.toRows)
private def box27686_31_gram2371_run64 : Option (Grid 12) := box27686_31_gram2371_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2371_run64_eq : (box27686_31_gram2371_run32.bind (run row27686Orientation.signs 12 0x549395639653956263a996b863b8b398a68598a396a38573)) = box27686_31_gram2371_run64 := by decide +kernel

private theorem box27686_31_gram2371_run : box27686_31_gram2370_left.bind (run row27686Orientation.signs 76 0x549395639653956263a996b863b8b398a68598a396a385736352957185718741a621862192a0a94086b996b861a598a396a392a390a39873a2738273527381732173a65363529671874186213270a940974061a587a390a3a98397838273527381732173a073a65376536352847170518741a341503140313270a94087a390a384938193a98398735273a0736372a3715371437170313270) = box27686_31_gram2371_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x549395639653956263a996b863b8b398a68598a396a385736352957185718741a621862192a0a94086b996b861a598a396a392a390a39873a2738273527381732173a65363529671874186213270a940974061a587a390a3a98397838273527381732173a073a65376536352847170518741a341503140313270a94087a390a384938193a98398735273a0736372a3715371437170313270 box27686_31_gram2371_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x549395639653956263a996b863b8b398a68598a396a385736352957185718741a621862192a0a94086b996b861a598a396a392a390a39873a2738273527381732173a65363529671874186213270a940974061a587a390a3 box27686_31_gram2371_run32_eq (box27686_31_gram2371_run64_eq))

def box27686_31_gram2371 : Tree 12 := .close 76 0x549395639653956263a996b863b8b398a68598a396a385736352957185718741a621862192a0a94086b996b861a598a396a392a390a39873a2738273527381732173a65363529671874186213270a940974061a587a390a3a98397838273527381732173a073a65376536352847170518741a341503140313270a94087a390a384938193a98398735273a0736372a3715371437170313270
private theorem box27686_31_gram2371_checked : box27686_31_gram2371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2370_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2371_run (by decide +kernel)

private def box27686_31_gram2372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2370_right.bind (run row27686Orientation.signs 32 0x529696a5a693956296b8862186b996b861a598a396a381939873a65363529571862192a0a9409740914061a592a390a3a2738273527381732173a653635287414031327087a38493a98352738173a07391436372a37163715371437170313270))).map Grid.toRows)
private def box27686_31_gram2372_run0 : Option (Grid 12) := box27686_31_gram2372_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2372_run0_eq : (box27686_31_gram2370_right.bind (run row27686Orientation.signs 32 0x529696a5a693956296b8862186b996b861a598a396a381939873a65363529571862192a0a9409740914061a592a390a3a2738273527381732173a653635287414031327087a38493a98352738173a07391436372a37163715371437170313270)) = box27686_31_gram2372_run0 := by decide +kernel

private def box27686_31_gram2372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2372_run0.bind (run row27686Orientation.signs 16 0x529696a5a693956296b8862186b996b861a598a396a381939873a65363529571))).map Grid.toRows)
private def box27686_31_gram2372_run32 : Option (Grid 12) := box27686_31_gram2372_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2372_run32_eq : (box27686_31_gram2372_run0.bind (run row27686Orientation.signs 16 0x529696a5a693956296b8862186b996b861a598a396a381939873a65363529571)) = box27686_31_gram2372_run32 := by decide +kernel

private theorem box27686_31_gram2372_run : box27686_31_gram2370_right.bind (run row27686Orientation.signs 48 0x529696a5a693956296b8862186b996b861a598a396a381939873a65363529571862192a0a9409740914061a592a390a3a2738273527381732173a653635287414031327087a38493a98352738173a07391436372a37163715371437170313270) = box27686_31_gram2372_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x529696a5a693956296b8862186b996b861a598a396a381939873a65363529571862192a0a9409740914061a592a390a3a2738273527381732173a653635287414031327087a38493a98352738173a07391436372a37163715371437170313270 box27686_31_gram2372_run0_eq (box27686_31_gram2372_run32_eq)

def box27686_31_gram2372 : Tree 12 := .close 48 0x529696a5a693956296b8862186b996b861a598a396a381939873a65363529571862192a0a9409740914061a592a390a3a2738273527381732173a653635287414031327087a38493a98352738173a07391436372a37163715371437170313270
private theorem box27686_31_gram2372_checked : box27686_31_gram2372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2370_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2372_run (by decide +kernel)

def box27686_31_gram2370 : Tree 12 := .split 38 0x84719740914090a381939873a9409740914097a390a3a983a073a051705150415031a940984087a3a0738073847154715371a341403184a7a67587a3914387a175a1a471a371637143717031 3 7 (28094819297768) box27686_31_gram2371 box27686_31_gram2372
private theorem box27686_31_gram2370_checked : box27686_31_gram2370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2366_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2370_run box27686_31_gram2370_left_eq box27686_31_gram2370_right_eq box27686_31_gram2371_checked box27686_31_gram2372_checked

def box27686_31_gram2366 : Tree 12 := .split 0 0x0 1 7 (-84797596348971) box27686_31_gram2367 box27686_31_gram2370
theorem box27686_31_gram2366_checked : box27686_31_gram2366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2365_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2366_run box27686_31_gram2366_left_eq box27686_31_gram2366_right_eq box27686_31_gram2367_checked box27686_31_gram2370_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
