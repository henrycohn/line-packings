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
private def box27686_31_gram3027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3011_right.bind (run row27686Orientation.signs 7 0x637232a0a273a031a072a3717031))).map Grid.toRows)
private def box27686_31_gram3027_run0 : Option (Grid 12) := box27686_31_gram3027_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3027_run0_eq : (box27686_31_gram3011_right.bind (run row27686Orientation.signs 7 0x637232a0a273a031a072a3717031)) = box27686_31_gram3027_run0 := by decide +kernel

private theorem box27686_31_gram3027_run : box27686_31_gram3011_right.bind (run row27686Orientation.signs 7 0x637232a0a273a031a072a3717031) = box27686_31_gram3027_run0 :=
  box27686_31_gram3027_run0_eq

private def box27686_31_gram3027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3027_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram3027_left : Option (Grid 12) := box27686_31_gram3027_leftRows.map Grid.ofRows
private theorem box27686_31_gram3027_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3027_run0 0 0 1 10 (153676122173985) false = box27686_31_gram3027_left := by decide +kernel

private def box27686_31_gram3027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3027_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram3027_right : Option (Grid 12) := box27686_31_gram3027_rightRows.map Grid.ofRows
private theorem box27686_31_gram3027_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3027_run0 0 0 1 10 (153676122173985) true = box27686_31_gram3027_right := by decide +kernel

private def box27686_31_gram3028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3027_left.bind (run row27686Orientation.signs 9 0x527332a0a273537143a775a154a1a471a031))).map Grid.toRows)
private def box27686_31_gram3028_run0 : Option (Grid 12) := box27686_31_gram3028_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3028_run0_eq : (box27686_31_gram3027_left.bind (run row27686Orientation.signs 9 0x527332a0a273537143a775a154a1a471a031)) = box27686_31_gram3028_run0 := by decide +kernel

private theorem box27686_31_gram3028_run : box27686_31_gram3027_left.bind (run row27686Orientation.signs 9 0x527332a0a273537143a775a154a1a471a031) = box27686_31_gram3028_run0 :=
  box27686_31_gram3028_run0_eq

private def box27686_31_gram3028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3028_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram3028_left : Option (Grid 12) := box27686_31_gram3028_leftRows.map Grid.ofRows
private theorem box27686_31_gram3028_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3028_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram3028_left := by decide +kernel

private def box27686_31_gram3028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3028_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram3028_right : Option (Grid 12) := box27686_31_gram3028_rightRows.map Grid.ofRows
private theorem box27686_31_gram3028_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3028_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram3028_right := by decide +kernel

private def box27686_31_gram3029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3028_left.bind (run row27686Orientation.signs 1 0x9541))).map Grid.toRows)
private def box27686_31_gram3029_run0 : Option (Grid 12) := box27686_31_gram3029_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3029_run0_eq : (box27686_31_gram3028_left.bind (run row27686Orientation.signs 1 0x9541)) = box27686_31_gram3029_run0 := by decide +kernel

private theorem box27686_31_gram3029_run : box27686_31_gram3028_left.bind (run row27686Orientation.signs 1 0x9541) = box27686_31_gram3029_run0 :=
  box27686_31_gram3029_run0_eq

private def box27686_31_gram3029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3029_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram3029_left : Option (Grid 12) := box27686_31_gram3029_leftRows.map Grid.ofRows
private theorem box27686_31_gram3029_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3029_run0 0 0 3 7 (63243988010995) false = box27686_31_gram3029_left := by decide +kernel

private def box27686_31_gram3029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3029_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram3029_right : Option (Grid 12) := box27686_31_gram3029_rightRows.map Grid.ofRows
private theorem box27686_31_gram3029_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3029_run0 0 0 3 7 (63243988010995) true = box27686_31_gram3029_right := by decide +kernel

private def box27686_31_gram3030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3029_left.bind (run row27686Orientation.signs 16 0x61a52173a62132a021a761a5a2732173403132a087a3a073a072a37143717031))).map Grid.toRows)
private def box27686_31_gram3030_run0 : Option (Grid 12) := box27686_31_gram3030_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3030_run0_eq : (box27686_31_gram3029_left.bind (run row27686Orientation.signs 16 0x61a52173a62132a021a761a5a2732173403132a087a3a073a072a37143717031)) = box27686_31_gram3030_run0 := by decide +kernel

private theorem box27686_31_gram3030_run : box27686_31_gram3029_left.bind (run row27686Orientation.signs 16 0x61a52173a62132a021a761a5a2732173403132a087a3a073a072a37143717031) = box27686_31_gram3030_run0 :=
  box27686_31_gram3030_run0_eq

private def box27686_31_gram3030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3030_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram3030_left : Option (Grid 12) := box27686_31_gram3030_leftRows.map Grid.ofRows
private theorem box27686_31_gram3030_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3030_run0 0 0 1 10 (148073848626440) false = box27686_31_gram3030_left := by decide +kernel

private def box27686_31_gram3030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3030_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram3030_right : Option (Grid 12) := box27686_31_gram3030_rightRows.map Grid.ofRows
private theorem box27686_31_gram3030_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3030_run0 0 0 1 10 (148073848626440) true = box27686_31_gram3030_right := by decide +kernel

private def box27686_31_gram3031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3030_left.bind (run row27686Orientation.signs 23 0x862132a021a761a58573a27382738173217332a0a27387a1a051705150315371a62161a58173507387a175a1a621))).map Grid.toRows)
private def box27686_31_gram3031_run0 : Option (Grid 12) := box27686_31_gram3031_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3031_run0_eq : (box27686_31_gram3030_left.bind (run row27686Orientation.signs 23 0x862132a021a761a58573a27382738173217332a0a27387a1a051705150315371a62161a58173507387a175a1a621)) = box27686_31_gram3031_run0 := by decide +kernel

private theorem box27686_31_gram3031_run : box27686_31_gram3030_left.bind (run row27686Orientation.signs 23 0x862132a021a761a58573a27382738173217332a0a27387a1a051705150315371a62161a58173507387a175a1a621) = box27686_31_gram3031_run0 :=
  box27686_31_gram3031_run0_eq

private def box27686_31_gram3031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3031_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram3031_left : Option (Grid 12) := box27686_31_gram3031_leftRows.map Grid.ofRows
private theorem box27686_31_gram3031_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3031_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram3031_left := by decide +kernel

private def box27686_31_gram3031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3031_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram3031_right : Option (Grid 12) := box27686_31_gram3031_rightRows.map Grid.ofRows
private theorem box27686_31_gram3031_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3031_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram3031_right := by decide +kernel

private def box27686_31_gram3032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3031_left.bind (run row27686Orientation.signs 32 0xa283a273a382826132a086b996b821a798b66175a27382738173217398a287a182a1967197318621762192a032a0a94086b921a798b69675617587a3a27381732173a07398539753954391439043a07275a1a4715471a37153714371705170317621))).map Grid.toRows)
private def box27686_31_gram3032_run0 : Option (Grid 12) := box27686_31_gram3032_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3032_run0_eq : (box27686_31_gram3031_left.bind (run row27686Orientation.signs 32 0xa283a273a382826132a086b996b821a798b66175a27382738173217398a287a182a1967197318621762192a032a0a94086b921a798b69675617587a3a27381732173a07398539753954391439043a07275a1a4715471a37153714371705170317621)) = box27686_31_gram3032_run0 := by decide +kernel

private def box27686_31_gram3032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3032_run0.bind (run row27686Orientation.signs 17 0xa283a273a382826132a086b996b821a798b66175a27382738173217398a287a182a1))).map Grid.toRows)
private def box27686_31_gram3032_run32 : Option (Grid 12) := box27686_31_gram3032_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3032_run32_eq : (box27686_31_gram3032_run0.bind (run row27686Orientation.signs 17 0xa283a273a382826132a086b996b821a798b66175a27382738173217398a287a182a1)) = box27686_31_gram3032_run32 := by decide +kernel

private theorem box27686_31_gram3032_run : box27686_31_gram3031_left.bind (run row27686Orientation.signs 49 0xa283a273a382826132a086b996b821a798b66175a27382738173217398a287a182a1967197318621762192a032a0a94086b921a798b69675617587a3a27381732173a07398539753954391439043a07275a1a4715471a37153714371705170317621) = box27686_31_gram3032_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa283a273a382826132a086b996b821a798b66175a27382738173217398a287a182a1967197318621762192a032a0a94086b921a798b69675617587a3a27381732173a07398539753954391439043a07275a1a4715471a37153714371705170317621 box27686_31_gram3032_run0_eq (box27686_31_gram3032_run32_eq)

def box27686_31_gram3032 : Tree 12 := .close 49 0xa283a273a382826132a086b996b821a798b66175a27382738173217398a287a182a1967197318621762192a032a0a94086b921a798b69675617587a3a27381732173a07398539753954391439043a07275a1a4715471a37153714371705170317621
private theorem box27686_31_gram3032_checked : box27686_31_gram3032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3031_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3032_run (by decide +kernel)

private def box27686_31_gram3033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3031_right.bind (run row27686Orientation.signs 32 0x816286b186b981a798b6b176b79487a382a3b193827398a2a372b16282a1b78196719731862192a032a0a94032a721a76175b38487a384a3b193a273a07391439043a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram3033_run0 : Option (Grid 12) := box27686_31_gram3033_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3033_run0_eq : (box27686_31_gram3031_right.bind (run row27686Orientation.signs 32 0x816286b186b981a798b6b176b79487a382a3b193827398a2a372b16282a1b78196719731862192a032a0a94032a721a76175b38487a384a3b193a273a07391439043a07287a175a1a471a371437170317621)) = box27686_31_gram3033_run0 := by decide +kernel

private def box27686_31_gram3033_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3033_run0.bind (run row27686Orientation.signs 9 0x816286b186b981a798b6b176b79487a382a3))).map Grid.toRows)
private def box27686_31_gram3033_run32 : Option (Grid 12) := box27686_31_gram3033_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3033_run32_eq : (box27686_31_gram3033_run0.bind (run row27686Orientation.signs 9 0x816286b186b981a798b6b176b79487a382a3)) = box27686_31_gram3033_run32 := by decide +kernel

private theorem box27686_31_gram3033_run : box27686_31_gram3031_right.bind (run row27686Orientation.signs 41 0x816286b186b981a798b6b176b79487a382a3b193827398a2a372b16282a1b78196719731862192a032a0a94032a721a76175b38487a384a3b193a273a07391439043a07287a175a1a471a371437170317621) = box27686_31_gram3033_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x816286b186b981a798b6b176b79487a382a3b193827398a2a372b16282a1b78196719731862192a032a0a94032a721a76175b38487a384a3b193a273a07391439043a07287a175a1a471a371437170317621 box27686_31_gram3033_run0_eq (box27686_31_gram3033_run32_eq)

def box27686_31_gram3033 : Tree 12 := .close 41 0x816286b186b981a798b6b176b79487a382a3b193827398a2a372b16282a1b78196719731862192a032a0a94032a721a76175b38487a384a3b193a273a07391439043a07287a175a1a471a371437170317621
private theorem box27686_31_gram3033_checked : box27686_31_gram3033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3031_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3033_run (by decide +kernel)

def box27686_31_gram3031 : Tree 12 := .split 23 0x862132a021a761a58573a27382738173217332a0a27387a1a051705150315371a62161a58173507387a175a1a621 1 7 (-46737551794285) box27686_31_gram3032 box27686_31_gram3033
private theorem box27686_31_gram3031_checked : box27686_31_gram3031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3030_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3031_run box27686_31_gram3031_left_eq box27686_31_gram3031_right_eq box27686_31_gram3032_checked box27686_31_gram3033_checked

private def box27686_31_gram3034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3030_right.bind (run row27686Orientation.signs 32 0x21b6b176b265b593b193b2838273b781b571b3a6957661a5b38497a387a396a3b193527397539543914381a2a372b1626371a6217621632132a0213084a743a721a761a5b794b38497a387a3a2738273a37287a15371a62132a0a940213084a732a721a761a5b783a273817387a175a154a1a471a371a031a621))).map Grid.toRows)
private def box27686_31_gram3034_run0 : Option (Grid 12) := box27686_31_gram3034_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3034_run0_eq : (box27686_31_gram3030_right.bind (run row27686Orientation.signs 32 0x21b6b176b265b593b193b2838273b781b571b3a6957661a5b38497a387a396a3b193527397539543914381a2a372b1626371a6217621632132a0213084a743a721a761a5b794b38497a387a3a2738273a37287a15371a62132a0a940213084a732a721a761a5b783a273817387a175a154a1a471a371a031a621)) = box27686_31_gram3034_run0 := by decide +kernel

private def box27686_31_gram3034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3034_run0.bind (run row27686Orientation.signs 29 0x21b6b176b265b593b193b2838273b781b571b3a6957661a5b38497a387a396a3b193527397539543914381a2a372b1626371a6217621632132a0))).map Grid.toRows)
private def box27686_31_gram3034_run32 : Option (Grid 12) := box27686_31_gram3034_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3034_run32_eq : (box27686_31_gram3034_run0.bind (run row27686Orientation.signs 29 0x21b6b176b265b593b193b2838273b781b571b3a6957661a5b38497a387a396a3b193527397539543914381a2a372b1626371a6217621632132a0)) = box27686_31_gram3034_run32 := by decide +kernel

private theorem box27686_31_gram3034_run : box27686_31_gram3030_right.bind (run row27686Orientation.signs 61 0x21b6b176b265b593b193b2838273b781b571b3a6957661a5b38497a387a396a3b193527397539543914381a2a372b1626371a6217621632132a0213084a743a721a761a5b794b38497a387a3a2738273a37287a15371a62132a0a940213084a732a721a761a5b783a273817387a175a154a1a471a371a031a621) = box27686_31_gram3034_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x21b6b176b265b593b193b2838273b781b571b3a6957661a5b38497a387a396a3b193527397539543914381a2a372b1626371a6217621632132a0213084a743a721a761a5b794b38497a387a3a2738273a37287a15371a62132a0a940213084a732a721a761a5b783a273817387a175a154a1a471a371a031a621 box27686_31_gram3034_run0_eq (box27686_31_gram3034_run32_eq)

def box27686_31_gram3034 : Tree 12 := .close 61 0x21b6b176b265b593b193b2838273b781b571b3a6957661a5b38497a387a396a3b193527397539543914381a2a372b1626371a6217621632132a0213084a743a721a761a5b794b38497a387a3a2738273a37287a15371a62132a0a940213084a732a721a761a5b783a273817387a175a154a1a471a371a031a621
private theorem box27686_31_gram3034_checked : box27686_31_gram3034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3030_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3034_run (by decide +kernel)

def box27686_31_gram3030 : Tree 12 := .split 16 0x61a52173a62132a021a761a5a2732173403132a087a3a073a072a37143717031 1 10 (148073848626440) box27686_31_gram3031 box27686_31_gram3034
private theorem box27686_31_gram3030_checked : box27686_31_gram3030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3029_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3030_run box27686_31_gram3030_left_eq box27686_31_gram3030_right_eq box27686_31_gram3031_checked box27686_31_gram3034_checked

private def box27686_31_gram3035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3029_right.bind (run row27686Orientation.signs 32 0x81732173a37287a132a061a587a3a273a073a372a62132a021a761a5a2732173a073a372a62132a021a761a5a273a37232a0a2732173a073403132a032a7a072a37143717031))).map Grid.toRows)
private def box27686_31_gram3035_run0 : Option (Grid 12) := box27686_31_gram3035_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3035_run0_eq : (box27686_31_gram3029_right.bind (run row27686Orientation.signs 32 0x81732173a37287a132a061a587a3a273a073a372a62132a021a761a5a2732173a073a372a62132a021a761a5a273a37232a0a2732173a073403132a032a7a072a37143717031)) = box27686_31_gram3035_run0 := by decide +kernel

private def box27686_31_gram3035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3035_run0.bind (run row27686Orientation.signs 3 0x81732173a372))).map Grid.toRows)
private def box27686_31_gram3035_run32 : Option (Grid 12) := box27686_31_gram3035_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3035_run32_eq : (box27686_31_gram3035_run0.bind (run row27686Orientation.signs 3 0x81732173a372)) = box27686_31_gram3035_run32 := by decide +kernel

private theorem box27686_31_gram3035_run : box27686_31_gram3029_right.bind (run row27686Orientation.signs 35 0x81732173a37287a132a061a587a3a273a073a372a62132a021a761a5a2732173a073a372a62132a021a761a5a273a37232a0a2732173a073403132a032a7a072a37143717031) = box27686_31_gram3035_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x81732173a37287a132a061a587a3a273a073a372a62132a021a761a5a2732173a073a372a62132a021a761a5a273a37232a0a2732173a073403132a032a7a072a37143717031 box27686_31_gram3035_run0_eq (box27686_31_gram3035_run32_eq)

private def box27686_31_gram3035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3035_run32 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram3035_left : Option (Grid 12) := box27686_31_gram3035_leftRows.map Grid.ofRows
private theorem box27686_31_gram3035_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3035_run32 0 0 1 10 (148073848626440) false = box27686_31_gram3035_left := by decide +kernel

private def box27686_31_gram3035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3035_run32 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram3035_right : Option (Grid 12) := box27686_31_gram3035_rightRows.map Grid.ofRows
private theorem box27686_31_gram3035_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3035_run32 0 0 1 10 (148073848626440) true = box27686_31_gram3035_right := by decide +kernel

private def box27686_31_gram3036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3035_left.bind (run row27686Orientation.signs 22 0x61a585738273817321739143a37287a1a62132a021a761a587a3a273a37232a0a051503150735371a62175a1))).map Grid.toRows)
private def box27686_31_gram3036_run0 : Option (Grid 12) := box27686_31_gram3036_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3036_run0_eq : (box27686_31_gram3035_left.bind (run row27686Orientation.signs 22 0x61a585738273817321739143a37287a1a62132a021a761a587a3a273a37232a0a051503150735371a62175a1)) = box27686_31_gram3036_run0 := by decide +kernel

private theorem box27686_31_gram3036_run : box27686_31_gram3035_left.bind (run row27686Orientation.signs 22 0x61a585738273817321739143a37287a1a62132a021a761a587a3a273a37232a0a051503150735371a62175a1) = box27686_31_gram3036_run0 :=
  box27686_31_gram3036_run0_eq

private def box27686_31_gram3036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3036_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram3036_left : Option (Grid 12) := box27686_31_gram3036_leftRows.map Grid.ofRows
private theorem box27686_31_gram3036_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3036_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram3036_left := by decide +kernel

private def box27686_31_gram3036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3036_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram3036_right : Option (Grid 12) := box27686_31_gram3036_rightRows.map Grid.ofRows
private theorem box27686_31_gram3036_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3036_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram3036_right := by decide +kernel

private def box27686_31_gram3037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3036_left.bind (run row27686Orientation.signs 32 0x96b898b6967197318621762198a082a0a940213086b932a721a798b69675617580a3a2738173a073807398539753954391439043a07275a1a4715471a3715371437170519731703186217621))).map Grid.toRows)
private def box27686_31_gram3037_run0 : Option (Grid 12) := box27686_31_gram3037_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3037_run0_eq : (box27686_31_gram3036_left.bind (run row27686Orientation.signs 32 0x96b898b6967197318621762198a082a0a940213086b932a721a798b69675617580a3a2738173a073807398539753954391439043a07275a1a4715471a3715371437170519731703186217621)) = box27686_31_gram3037_run0 := by decide +kernel

private def box27686_31_gram3037_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3037_run0.bind (run row27686Orientation.signs 6 0x96b898b69671973186217621))).map Grid.toRows)
private def box27686_31_gram3037_run32 : Option (Grid 12) := box27686_31_gram3037_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3037_run32_eq : (box27686_31_gram3037_run0.bind (run row27686Orientation.signs 6 0x96b898b69671973186217621)) = box27686_31_gram3037_run32 := by decide +kernel

private theorem box27686_31_gram3037_run : box27686_31_gram3036_left.bind (run row27686Orientation.signs 38 0x96b898b6967197318621762198a082a0a940213086b932a721a798b69675617580a3a2738173a073807398539753954391439043a07275a1a4715471a3715371437170519731703186217621) = box27686_31_gram3037_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96b898b6967197318621762198a082a0a940213086b932a721a798b69675617580a3a2738173a073807398539753954391439043a07275a1a4715471a3715371437170519731703186217621 box27686_31_gram3037_run0_eq (box27686_31_gram3037_run32_eq)

def box27686_31_gram3037 : Tree 12 := .close 38 0x96b898b6967197318621762198a082a0a940213086b932a721a798b69675617580a3a2738173a073807398539753954391439043a07275a1a4715471a3715371437170519731703186217621
private theorem box27686_31_gram3037_checked : box27686_31_gram3037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3036_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3037_run (by decide +kernel)

private def box27686_31_gram3038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3036_right.bind (run row27686Orientation.signs 31 0x81b6b176b78586756175b79487a385a3b1938573a372b1627621a32132a097402130321032a721a7b38487a384a39143a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram3038_run0 : Option (Grid 12) := box27686_31_gram3038_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3038_run0_eq : (box27686_31_gram3036_right.bind (run row27686Orientation.signs 31 0x81b6b176b78586756175b79487a385a3b1938573a372b1627621a32132a097402130321032a721a7b38487a384a39143a07275a1a471a371537143717031)) = box27686_31_gram3038_run0 := by decide +kernel

private theorem box27686_31_gram3038_run : box27686_31_gram3036_right.bind (run row27686Orientation.signs 31 0x81b6b176b78586756175b79487a385a3b1938573a372b1627621a32132a097402130321032a721a7b38487a384a39143a07275a1a471a371537143717031) = box27686_31_gram3038_run0 :=
  box27686_31_gram3038_run0_eq

def box27686_31_gram3038 : Tree 12 := .close 31 0x81b6b176b78586756175b79487a385a3b1938573a372b1627621a32132a097402130321032a721a7b38487a384a39143a07275a1a471a371537143717031
private theorem box27686_31_gram3038_checked : box27686_31_gram3038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3036_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3038_run (by decide +kernel)

def box27686_31_gram3036 : Tree 12 := .split 22 0x61a585738273817321739143a37287a1a62132a021a761a587a3a273a37232a0a051503150735371a62175a1 1 7 (-46737551794285) box27686_31_gram3037 box27686_31_gram3038
private theorem box27686_31_gram3036_checked : box27686_31_gram3036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3035_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3036_run box27686_31_gram3036_left_eq box27686_31_gram3036_right_eq box27686_31_gram3037_checked box27686_31_gram3038_checked

private def box27686_31_gram3039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3035_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a68675637587a396a38573a37287a185a15371a62186217621a321632132a0a94098402130321084a732a781a721a761a587a390a380a3a27387a175a182a180a1a371a031a621a321a940))).map Grid.toRows)
private def box27686_31_gram3039_run0 : Option (Grid 12) := box27686_31_gram3039_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3039_run0_eq : (box27686_31_gram3035_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a68675637587a396a38573a37287a185a15371a62186217621a321632132a0a94098402130321084a732a781a721a761a587a390a380a3a27387a175a182a180a1a371a031a621a321a940)) = box27686_31_gram3039_run0 := by decide +kernel

private def box27686_31_gram3039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3039_run0.bind (run row27686Orientation.signs 9 0x63b996b898b6b3a68675637587a396a38573))).map Grid.toRows)
private def box27686_31_gram3039_run32 : Option (Grid 12) := box27686_31_gram3039_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3039_run32_eq : (box27686_31_gram3039_run0.bind (run row27686Orientation.signs 9 0x63b996b898b6b3a68675637587a396a38573)) = box27686_31_gram3039_run32 := by decide +kernel

private theorem box27686_31_gram3039_run : box27686_31_gram3035_right.bind (run row27686Orientation.signs 41 0x63b996b898b6b3a68675637587a396a38573a37287a185a15371a62186217621a321632132a0a94098402130321084a732a781a721a761a587a390a380a3a27387a175a182a180a1a371a031a621a321a940) = box27686_31_gram3039_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b898b6b3a68675637587a396a38573a37287a185a15371a62186217621a321632132a0a94098402130321084a732a781a721a761a587a390a380a3a27387a175a182a180a1a371a031a621a321a940 box27686_31_gram3039_run0_eq (box27686_31_gram3039_run32_eq)

def box27686_31_gram3039 : Tree 12 := .close 41 0x63b996b898b6b3a68675637587a396a38573a37287a185a15371a62186217621a321632132a0a94098402130321084a732a781a721a761a587a390a380a3a27387a175a182a180a1a371a031a621a321a940
private theorem box27686_31_gram3039_checked : box27686_31_gram3039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3035_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3039_run (by decide +kernel)

def box27686_31_gram3035 : Tree 12 := .split 35 0x81732173a37287a132a061a587a3a273a073a372a62132a021a761a5a2732173a073a372a62132a021a761a5a273a37232a0a2732173a073403132a032a7a072a37143717031 1 10 (148073848626440) box27686_31_gram3036 box27686_31_gram3039
private theorem box27686_31_gram3035_checked : box27686_31_gram3035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3029_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3035_run box27686_31_gram3035_left_eq box27686_31_gram3035_right_eq box27686_31_gram3036_checked box27686_31_gram3039_checked

def box27686_31_gram3029 : Tree 12 := .split 1 0x9541 3 7 (63243988010995) box27686_31_gram3030 box27686_31_gram3035
private theorem box27686_31_gram3029_checked : box27686_31_gram3029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3028_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3029_run box27686_31_gram3029_left_eq box27686_31_gram3029_right_eq box27686_31_gram3030_checked box27686_31_gram3035_checked

private def box27686_31_gram3040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3028_right.bind (run row27686Orientation.signs 32 0xb57184a743a7b794b18487a3a37287a1b78195419731762132a0b193a273817321739143b384a03132a084a743a761a587a3a6537653a072635287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_31_gram3040_run0 : Option (Grid 12) := box27686_31_gram3040_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3040_run0_eq : (box27686_31_gram3028_right.bind (run row27686Orientation.signs 32 0xb57184a743a7b794b18487a3a37287a1b78195419731762132a0b193a273817321739143b384a03132a084a743a761a587a3a6537653a072635287a175a1a4715471a371537143717031)) = box27686_31_gram3040_run0 := by decide +kernel

private def box27686_31_gram3040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3040_run0.bind (run row27686Orientation.signs 5 0xb57184a743a7b794b184))).map Grid.toRows)
private def box27686_31_gram3040_run32 : Option (Grid 12) := box27686_31_gram3040_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3040_run32_eq : (box27686_31_gram3040_run0.bind (run row27686Orientation.signs 5 0xb57184a743a7b794b184)) = box27686_31_gram3040_run32 := by decide +kernel

private theorem box27686_31_gram3040_run : box27686_31_gram3028_right.bind (run row27686Orientation.signs 37 0xb57184a743a7b794b18487a3a37287a1b78195419731762132a0b193a273817321739143b384a03132a084a743a761a587a3a6537653a072635287a175a1a4715471a371537143717031) = box27686_31_gram3040_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb57184a743a7b794b18487a3a37287a1b78195419731762132a0b193a273817321739143b384a03132a084a743a761a587a3a6537653a072635287a175a1a4715471a371537143717031 box27686_31_gram3040_run0_eq (box27686_31_gram3040_run32_eq)

private def box27686_31_gram3040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3040_run32 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram3040_left : Option (Grid 12) := box27686_31_gram3040_leftRows.map Grid.ofRows
private theorem box27686_31_gram3040_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3040_run32 0 0 3 7 (63243988010995) false = box27686_31_gram3040_left := by decide +kernel

private def box27686_31_gram3040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3040_run32 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram3040_right : Option (Grid 12) := box27686_31_gram3040_rightRows.map Grid.ofRows
private theorem box27686_31_gram3040_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3040_run32 0 0 3 7 (63243988010995) true = box27686_31_gram3040_right := by decide +kernel

private def box27686_31_gram3041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3040_left.bind (run row27686Orientation.signs 32 0xb281b2612130321021a7b1766175b265b79475a382a352a3b593b193a2738273527395439143a372813282a153715341762132a0213043a732a721a76175b38487a375a3b493a2738273a072a371537197317031))).map Grid.toRows)
private def box27686_31_gram3041_run0 : Option (Grid 12) := box27686_31_gram3041_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3041_run0_eq : (box27686_31_gram3040_left.bind (run row27686Orientation.signs 32 0xb281b2612130321021a7b1766175b265b79475a382a352a3b593b193a2738273527395439143a372813282a153715341762132a0213043a732a721a76175b38487a375a3b493a2738273a072a371537197317031)) = box27686_31_gram3041_run0 := by decide +kernel

private def box27686_31_gram3041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3041_run0.bind (run row27686Orientation.signs 10 0xb281b2612130321021a7b1766175b265b79475a3))).map Grid.toRows)
private def box27686_31_gram3041_run32 : Option (Grid 12) := box27686_31_gram3041_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3041_run32_eq : (box27686_31_gram3041_run0.bind (run row27686Orientation.signs 10 0xb281b2612130321021a7b1766175b265b79475a3)) = box27686_31_gram3041_run32 := by decide +kernel

private theorem box27686_31_gram3041_run : box27686_31_gram3040_left.bind (run row27686Orientation.signs 42 0xb281b2612130321021a7b1766175b265b79475a382a352a3b593b193a2738273527395439143a372813282a153715341762132a0213043a732a721a76175b38487a375a3b493a2738273a072a371537197317031) = box27686_31_gram3041_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb281b2612130321021a7b1766175b265b79475a382a352a3b593b193a2738273527395439143a372813282a153715341762132a0213043a732a721a76175b38487a375a3b493a2738273a072a371537197317031 box27686_31_gram3041_run0_eq (box27686_31_gram3041_run32_eq)

def box27686_31_gram3041 : Tree 12 := .close 42 0xb281b2612130321021a7b1766175b265b79475a382a352a3b593b193a2738273527395439143a372813282a153715341762132a0213043a732a721a76175b38487a375a3b493a2738273a072a371537197317031
private theorem box27686_31_gram3041_checked : box27686_31_gram3041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3040_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3041_run (by decide +kernel)

private def box27686_31_gram3042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3040_right.bind (run row27686Orientation.signs 3 0x312032a721a7))).map Grid.toRows)
private def box27686_31_gram3042_run0 : Option (Grid 12) := box27686_31_gram3042_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3042_run0_eq : (box27686_31_gram3040_right.bind (run row27686Orientation.signs 3 0x312032a721a7)) = box27686_31_gram3042_run0 := by decide +kernel

private theorem box27686_31_gram3042_run : box27686_31_gram3040_right.bind (run row27686Orientation.signs 3 0x312032a721a7) = box27686_31_gram3042_run0 :=
  box27686_31_gram3042_run0_eq

def box27686_31_gram3042 : Tree 12 := .close 3 0x312032a721a7
private theorem box27686_31_gram3042_checked : box27686_31_gram3042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3040_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3042_run (by decide +kernel)

def box27686_31_gram3040 : Tree 12 := .split 37 0xb57184a743a7b794b18487a3a37287a1b78195419731762132a0b193a273817321739143b384a03132a084a743a761a587a3a6537653a072635287a175a1a4715471a371537143717031 3 7 (63243988010995) box27686_31_gram3041 box27686_31_gram3042
private theorem box27686_31_gram3040_checked : box27686_31_gram3040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3028_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3040_run box27686_31_gram3040_left_eq box27686_31_gram3040_right_eq box27686_31_gram3041_checked box27686_31_gram3042_checked

def box27686_31_gram3028 : Tree 12 := .split 9 0x527332a0a273537143a775a154a1a471a031 1 7 (-41300402572187) box27686_31_gram3029 box27686_31_gram3040
private theorem box27686_31_gram3028_checked : box27686_31_gram3028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3027_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3028_run box27686_31_gram3028_left_eq box27686_31_gram3028_right_eq box27686_31_gram3029_checked box27686_31_gram3040_checked

private def box27686_31_gram3043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3027_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a3212130321032a721a721a3a273a32132a0321021a721a3a273a03132a032a7a273a371a031))).map Grid.toRows)
private def box27686_31_gram3043_run0 : Option (Grid 12) := box27686_31_gram3043_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3043_run0_eq : (box27686_31_gram3027_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a3212130321032a721a721a3a273a32132a0321021a721a3a273a03132a032a7a273a371a031)) = box27686_31_gram3043_run0 := by decide +kernel

private theorem box27686_31_gram3043_run : box27686_31_gram3027_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a3212130321032a721a721a3a273a32132a0321021a721a3a273a03132a032a7a273a371a031) = box27686_31_gram3043_run0 :=
  box27686_31_gram3043_run0_eq

def box27686_31_gram3043 : Tree 12 := .close 23 0x312032a721a7a273a3212130321032a721a721a3a273a32132a0321021a721a3a273a03132a032a7a273a371a031
private theorem box27686_31_gram3043_checked : box27686_31_gram3043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3027_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3043_run (by decide +kernel)

def box27686_31_gram3027 : Tree 12 := .split 7 0x637232a0a273a031a072a3717031 1 10 (153676122173985) box27686_31_gram3028 box27686_31_gram3043
theorem box27686_31_gram3027_checked : box27686_31_gram3027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3011_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3027_run box27686_31_gram3027_left_eq box27686_31_gram3027_right_eq box27686_31_gram3028_checked box27686_31_gram3043_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
