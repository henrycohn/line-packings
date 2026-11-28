module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2645_right.bind (run row27686Orientation.signs 8 0x32a0a273637232a0a273a072a3717031))).map Grid.toRows)
private def box27686_29_gram2661_run0 : Option (Grid 12) := box27686_29_gram2661_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2661_run0_eq : (box27686_29_gram2645_right.bind (run row27686Orientation.signs 8 0x32a0a273637232a0a273a072a3717031)) = box27686_29_gram2661_run0 := by decide +kernel

private theorem box27686_29_gram2661_run : box27686_29_gram2645_right.bind (run row27686Orientation.signs 8 0x32a0a273637232a0a273a072a3717031) = box27686_29_gram2661_run0 :=
  box27686_29_gram2661_run0_eq

private def box27686_29_gram2661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2661_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram2661_left : Option (Grid 12) := box27686_29_gram2661_leftRows.map Grid.ofRows
private theorem box27686_29_gram2661_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2661_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2661_left := by decide +kernel

private def box27686_29_gram2661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2661_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram2661_right : Option (Grid 12) := box27686_29_gram2661_rightRows.map Grid.ofRows
private theorem box27686_29_gram2661_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2661_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2661_right := by decide +kernel

private def box27686_29_gram2662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2661_left.bind (run row27686Orientation.signs 6 0x5273537143a775a154a1a471))).map Grid.toRows)
private def box27686_29_gram2662_run0 : Option (Grid 12) := box27686_29_gram2662_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2662_run0_eq : (box27686_29_gram2661_left.bind (run row27686Orientation.signs 6 0x5273537143a775a154a1a471)) = box27686_29_gram2662_run0 := by decide +kernel

private theorem box27686_29_gram2662_run : box27686_29_gram2661_left.bind (run row27686Orientation.signs 6 0x5273537143a775a154a1a471) = box27686_29_gram2662_run0 :=
  box27686_29_gram2662_run0_eq

private def box27686_29_gram2662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2662_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2662_left : Option (Grid 12) := box27686_29_gram2662_leftRows.map Grid.ofRows
private theorem box27686_29_gram2662_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2662_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2662_left := by decide +kernel

private def box27686_29_gram2662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2662_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2662_right : Option (Grid 12) := box27686_29_gram2662_rightRows.map Grid.ofRows
private theorem box27686_29_gram2662_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2662_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2662_right := by decide +kernel

private def box27686_29_gram2663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2662_left.bind (run row27686Orientation.signs 15 0x32a0a273a05170515031537132a061a55073a653a072635275a1a3717031))).map Grid.toRows)
private def box27686_29_gram2663_run0 : Option (Grid 12) := box27686_29_gram2663_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2663_run0_eq : (box27686_29_gram2662_left.bind (run row27686Orientation.signs 15 0x32a0a273a05170515031537132a061a55073a653a072635275a1a3717031)) = box27686_29_gram2663_run0 := by decide +kernel

private theorem box27686_29_gram2663_run : box27686_29_gram2662_left.bind (run row27686Orientation.signs 15 0x32a0a273a05170515031537132a061a55073a653a072635275a1a3717031) = box27686_29_gram2663_run0 :=
  box27686_29_gram2663_run0_eq

private def box27686_29_gram2663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2663_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2663_left : Option (Grid 12) := box27686_29_gram2663_leftRows.map Grid.ofRows
private theorem box27686_29_gram2663_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2663_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2663_left := by decide +kernel

private def box27686_29_gram2663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2663_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2663_right : Option (Grid 12) := box27686_29_gram2663_rightRows.map Grid.ofRows
private theorem box27686_29_gram2663_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2663_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2663_right := by decide +kernel

private def box27686_29_gram2664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2663_left.bind (run row27686Orientation.signs 12 0x95719731403132a0957487a321739143a072a37143717031))).map Grid.toRows)
private def box27686_29_gram2664_run0 : Option (Grid 12) := box27686_29_gram2664_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2664_run0_eq : (box27686_29_gram2663_left.bind (run row27686Orientation.signs 12 0x95719731403132a0957487a321739143a072a37143717031)) = box27686_29_gram2664_run0 := by decide +kernel

private theorem box27686_29_gram2664_run : box27686_29_gram2663_left.bind (run row27686Orientation.signs 12 0x95719731403132a0957487a321739143a072a37143717031) = box27686_29_gram2664_run0 :=
  box27686_29_gram2664_run0_eq

private def box27686_29_gram2664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2664_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2664_left : Option (Grid 12) := box27686_29_gram2664_leftRows.map Grid.ofRows
private theorem box27686_29_gram2664_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2664_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2664_left := by decide +kernel

private def box27686_29_gram2664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2664_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2664_right : Option (Grid 12) := box27686_29_gram2664_rightRows.map Grid.ofRows
private theorem box27686_29_gram2664_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2664_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2664_right := by decide +kernel

private def box27686_29_gram2665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2664_left.bind (run row27686Orientation.signs 20 0x862132a021a761a58573a27382738173217332a0a273a051705150315371a62161a587a175a1a621))).map Grid.toRows)
private def box27686_29_gram2665_run0 : Option (Grid 12) := box27686_29_gram2665_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2665_run0_eq : (box27686_29_gram2664_left.bind (run row27686Orientation.signs 20 0x862132a021a761a58573a27382738173217332a0a273a051705150315371a62161a587a175a1a621)) = box27686_29_gram2665_run0 := by decide +kernel

private theorem box27686_29_gram2665_run : box27686_29_gram2664_left.bind (run row27686Orientation.signs 20 0x862132a021a761a58573a27382738173217332a0a273a051705150315371a62161a587a175a1a621) = box27686_29_gram2665_run0 :=
  box27686_29_gram2665_run0_eq

private def box27686_29_gram2665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2665_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2665_left : Option (Grid 12) := box27686_29_gram2665_leftRows.map Grid.ofRows
private theorem box27686_29_gram2665_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2665_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2665_left := by decide +kernel

private def box27686_29_gram2665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2665_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2665_right : Option (Grid 12) := box27686_29_gram2665_rightRows.map Grid.ofRows
private theorem box27686_29_gram2665_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2665_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2665_right := by decide +kernel

private def box27686_29_gram2666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2665_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637197318621762198a0a94086b998b69675617581732173a073807398539753954391439043a07275a1a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_29_gram2666_run0 : Option (Grid 12) := box27686_29_gram2666_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2666_run0_eq : (box27686_29_gram2665_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637197318621762198a0a94086b998b69675617581732173a073807398539753954391439043a07275a1a4715471a371537143717051973170317621)) = box27686_29_gram2666_run0 := by decide +kernel

private def box27686_29_gram2666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2666_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_29_gram2666_run32 : Option (Grid 12) := box27686_29_gram2666_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2666_run32_eq : (box27686_29_gram2666_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_29_gram2666_run32 := by decide +kernel

private theorem box27686_29_gram2666_run : box27686_29_gram2665_left.bind (run row27686Orientation.signs 35 0x63b996b8b39898b69671637197318621762198a0a94086b998b69675617581732173a073807398539753954391439043a07275a1a4715471a371537143717051973170317621) = box27686_29_gram2666_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b69671637197318621762198a0a94086b998b69675617581732173a073807398539753954391439043a07275a1a4715471a371537143717051973170317621 box27686_29_gram2666_run0_eq (box27686_29_gram2666_run32_eq)

def box27686_29_gram2666 : Tree 12 := .close 35 0x63b996b8b39898b69671637197318621762198a0a94086b998b69675617581732173a073807398539753954391439043a07275a1a4715471a371537143717051973170317621
private theorem box27686_29_gram2666_checked : box27686_29_gram2666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2665_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2666_run (by decide +kernel)

private def box27686_29_gram2667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2665_right.bind (run row27686Orientation.signs 32 0x862186b996b881a721a798b661a59875617587a382a38573a273827321739543a37287a182a1967195718571547153719731a6218621762132a082a732a721a7617587a3a27381732173a0739143a07287a175a1a371437170317621))).map Grid.toRows)
private def box27686_29_gram2667_run0 : Option (Grid 12) := box27686_29_gram2667_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2667_run0_eq : (box27686_29_gram2665_right.bind (run row27686Orientation.signs 32 0x862186b996b881a721a798b661a59875617587a382a38573a273827321739543a37287a182a1967195718571547153719731a6218621762132a082a732a721a7617587a3a27381732173a0739143a07287a175a1a371437170317621)) = box27686_29_gram2667_run0 := by decide +kernel

private def box27686_29_gram2667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2667_run0.bind (run row27686Orientation.signs 14 0x862186b996b881a721a798b661a59875617587a382a38573a2738273))).map Grid.toRows)
private def box27686_29_gram2667_run32 : Option (Grid 12) := box27686_29_gram2667_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2667_run32_eq : (box27686_29_gram2667_run0.bind (run row27686Orientation.signs 14 0x862186b996b881a721a798b661a59875617587a382a38573a2738273)) = box27686_29_gram2667_run32 := by decide +kernel

private theorem box27686_29_gram2667_run : box27686_29_gram2665_right.bind (run row27686Orientation.signs 46 0x862186b996b881a721a798b661a59875617587a382a38573a273827321739543a37287a182a1967195718571547153719731a6218621762132a082a732a721a7617587a3a27381732173a0739143a07287a175a1a371437170317621) = box27686_29_gram2667_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862186b996b881a721a798b661a59875617587a382a38573a273827321739543a37287a182a1967195718571547153719731a6218621762132a082a732a721a7617587a3a27381732173a0739143a07287a175a1a371437170317621 box27686_29_gram2667_run0_eq (box27686_29_gram2667_run32_eq)

def box27686_29_gram2667 : Tree 12 := .close 46 0x862186b996b881a721a798b661a59875617587a382a38573a273827321739543a37287a182a1967195718571547153719731a6218621762132a082a732a721a7617587a3a27381732173a0739143a07287a175a1a371437170317621
private theorem box27686_29_gram2667_checked : box27686_29_gram2667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2665_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2667_run (by decide +kernel)

def box27686_29_gram2665 : Tree 12 := .split 20 0x862132a021a761a58573a27382738173217332a0a273a051705150315371a62161a587a175a1a621 1 7 (-45873244227345) box27686_29_gram2666 box27686_29_gram2667
private theorem box27686_29_gram2665_checked : box27686_29_gram2665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2664_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2665_run box27686_29_gram2665_left_eq box27686_29_gram2665_right_eq box27686_29_gram2666_checked box27686_29_gram2667_checked

private def box27686_29_gram2668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2664_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a62186216321a9409840213086b984a781a721a798b661a587a396a390a380a3a273827398a2a3726371a031a62186217621632192a032a0a940213021a761a587a390a3a2738273a0738073a37287a182a17051a62132a0a940213032a721a761a587a3a2738173a073507387a175a1a471a371a621))).map Grid.toRows)
private def box27686_29_gram2668_run0 : Option (Grid 12) := box27686_29_gram2668_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2668_run0_eq : (box27686_29_gram2664_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a62186216321a9409840213086b984a781a721a798b661a587a396a390a380a3a273827398a2a3726371a031a62186217621632192a032a0a940213021a761a587a390a3a2738273a0738073a37287a182a17051a62132a0a940213032a721a761a587a3a2738173a073507387a175a1a471a371a621)) = box27686_29_gram2668_run0 := by decide +kernel

private def box27686_29_gram2668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2668_run0.bind (run row27686Orientation.signs 31 0x63a996b898b696a3a62186216321a9409840213086b984a781a721a798b661a587a396a390a380a3a273827398a2a3726371a031a62186217621632192a0))).map Grid.toRows)
private def box27686_29_gram2668_run32 : Option (Grid 12) := box27686_29_gram2668_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2668_run32_eq : (box27686_29_gram2668_run0.bind (run row27686Orientation.signs 31 0x63a996b898b696a3a62186216321a9409840213086b984a781a721a798b661a587a396a390a380a3a273827398a2a3726371a031a62186217621632192a0)) = box27686_29_gram2668_run32 := by decide +kernel

private theorem box27686_29_gram2668_run : box27686_29_gram2664_right.bind (run row27686Orientation.signs 63 0x63a996b898b696a3a62186216321a9409840213086b984a781a721a798b661a587a396a390a380a3a273827398a2a3726371a031a62186217621632192a032a0a940213021a761a587a390a3a2738273a0738073a37287a182a17051a62132a0a940213032a721a761a587a3a2738173a073507387a175a1a471a371a621) = box27686_29_gram2668_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x63a996b898b696a3a62186216321a9409840213086b984a781a721a798b661a587a396a390a380a3a273827398a2a3726371a031a62186217621632192a032a0a940213021a761a587a390a3a2738273a0738073a37287a182a17051a62132a0a940213032a721a761a587a3a2738173a073507387a175a1a471a371a621 box27686_29_gram2668_run0_eq (box27686_29_gram2668_run32_eq)

def box27686_29_gram2668 : Tree 12 := .close 63 0x63a996b898b696a3a62186216321a9409840213086b984a781a721a798b661a587a396a390a380a3a273827398a2a3726371a031a62186217621632192a032a0a940213021a761a587a390a3a2738273a0738073a37287a182a17051a62132a0a940213032a721a761a587a3a2738173a073507387a175a1a471a371a621
private theorem box27686_29_gram2668_checked : box27686_29_gram2668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2664_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2668_run (by decide +kernel)

def box27686_29_gram2664 : Tree 12 := .split 12 0x95719731403132a0957487a321739143a072a37143717031 1 10 (147453632121714) box27686_29_gram2665 box27686_29_gram2668
private theorem box27686_29_gram2664_checked : box27686_29_gram2664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2663_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2664_run box27686_29_gram2664_left_eq box27686_29_gram2664_right_eq box27686_29_gram2665_checked box27686_29_gram2668_checked

private def box27686_29_gram2669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2663_right.bind (run row27686Orientation.signs 32 0x63a996b898b698a2a38296718261a621862186b996b898b661a592a382a3a27381732173a37287a196719731a62186217621632192a032a0a940984084a721a761a587a382a390a3a273827381732173a0738073975395439143a37287a182a1a62132a0a94021a761a587a390a3a27381732173a073a372a62132a0a94021a787a3a2732173a073a37287a1705195415031403132a032a7a273a073a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram2669_run0 : Option (Grid 12) := box27686_29_gram2669_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2669_run0_eq : (box27686_29_gram2663_right.bind (run row27686Orientation.signs 32 0x63a996b898b698a2a38296718261a621862186b996b898b661a592a382a3a27381732173a37287a196719731a62186217621632192a032a0a940984084a721a761a587a382a390a3a273827381732173a0738073975395439143a37287a182a1a62132a0a94021a761a587a390a3a27381732173a073a372a62132a0a94021a787a3a2732173a073a37287a1705195415031403132a032a7a273a073a072a371537143717031)) = box27686_29_gram2669_run0 := by decide +kernel

private def box27686_29_gram2669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2669_run0.bind (run row27686Orientation.signs 32 0x63a996b898b698a2a38296718261a621862186b996b898b661a592a382a3a27381732173a37287a196719731a62186217621632192a032a0a940984084a721a761a587a382a390a3a273827381732173a0738073975395439143a37287a182a1a62132a0a940))).map Grid.toRows)
private def box27686_29_gram2669_run32 : Option (Grid 12) := box27686_29_gram2669_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2669_run32_eq : (box27686_29_gram2669_run0.bind (run row27686Orientation.signs 32 0x63a996b898b698a2a38296718261a621862186b996b898b661a592a382a3a27381732173a37287a196719731a62186217621632192a032a0a940984084a721a761a587a382a390a3a273827381732173a0738073975395439143a37287a182a1a62132a0a940)) = box27686_29_gram2669_run32 := by decide +kernel

private def box27686_29_gram2669_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2669_run32.bind (run row27686Orientation.signs 19 0x63a996b898b698a2a38296718261a621862186b996b898b661a592a382a3a27381732173a372))).map Grid.toRows)
private def box27686_29_gram2669_run64 : Option (Grid 12) := box27686_29_gram2669_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2669_run64_eq : (box27686_29_gram2669_run32.bind (run row27686Orientation.signs 19 0x63a996b898b698a2a38296718261a621862186b996b898b661a592a382a3a27381732173a372)) = box27686_29_gram2669_run64 := by decide +kernel

private theorem box27686_29_gram2669_run : box27686_29_gram2663_right.bind (run row27686Orientation.signs 83 0x63a996b898b698a2a38296718261a621862186b996b898b661a592a382a3a27381732173a37287a196719731a62186217621632192a032a0a940984084a721a761a587a382a390a3a273827381732173a0738073975395439143a37287a182a1a62132a0a94021a761a587a390a3a27381732173a073a372a62132a0a94021a787a3a2732173a073a37287a1705195415031403132a032a7a273a073a072a371537143717031) = box27686_29_gram2669_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x63a996b898b698a2a38296718261a621862186b996b898b661a592a382a3a27381732173a37287a196719731a62186217621632192a032a0a940984084a721a761a587a382a390a3a273827381732173a0738073975395439143a37287a182a1a62132a0a94021a761a587a390a3a27381732173a073a372a62132a0a94021a787a3a2732173a073a37287a1705195415031403132a032a7a273a073a072a371537143717031 box27686_29_gram2669_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x63a996b898b698a2a38296718261a621862186b996b898b661a592a382a3a27381732173a37287a196719731a62186217621632192a032a0a940984084a721a761a587a382a390a3a273827381732173a0738073975395439143a37287a182a1a62132a0a940 box27686_29_gram2669_run32_eq (box27686_29_gram2669_run64_eq))

def box27686_29_gram2669 : Tree 12 := .close 83 0x63a996b898b698a2a38296718261a621862186b996b898b661a592a382a3a27381732173a37287a196719731a62186217621632192a032a0a940984084a721a761a587a382a390a3a273827381732173a0738073975395439143a37287a182a1a62132a0a94021a761a587a390a3a27381732173a073a372a62132a0a94021a787a3a2732173a073a37287a1705195415031403132a032a7a273a073a072a371537143717031
private theorem box27686_29_gram2669_checked : box27686_29_gram2669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2663_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2669_run (by decide +kernel)

def box27686_29_gram2663 : Tree 12 := .split 15 0x32a0a273a05170515031537132a061a55073a653a072635275a1a3717031 3 7 (62495161038212) box27686_29_gram2664 box27686_29_gram2669
private theorem box27686_29_gram2663_checked : box27686_29_gram2663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2662_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2663_run box27686_29_gram2663_left_eq box27686_29_gram2663_right_eq box27686_29_gram2664_checked box27686_29_gram2669_checked

private def box27686_29_gram2670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2662_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b2838273b3719541b1766175b184b781762184a76175b18487a3b1935273817321739143a37287a1762132a084a781a721a7b794b38497a387a3a273a37232a0a94084a743a787a3a2732173a37287a1a051503132a0a2735341a03132a061a576535043a072635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_29_gram2670_run0 : Option (Grid 12) := box27686_29_gram2670_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2670_run0_eq : (box27686_29_gram2662_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b2838273b3719541b1766175b184b781762184a76175b18487a3b1935273817321739143a37287a1762132a084a781a721a7b794b38497a387a3a273a37232a0a94084a743a787a3a2732173a37287a1a051503132a0a2735341a03132a061a576535043a072635275a1a4715471a371537143717031)) = box27686_29_gram2670_run0 := by decide +kernel

private def box27686_29_gram2670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2670_run0.bind (run row27686Orientation.signs 31 0x21b6b265b593b193b2838273b3719541b1766175b184b781762184a76175b18487a3b1935273817321739143a37287a1762132a084a781a721a7b794b384))).map Grid.toRows)
private def box27686_29_gram2670_run32 : Option (Grid 12) := box27686_29_gram2670_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2670_run32_eq : (box27686_29_gram2670_run0.bind (run row27686Orientation.signs 31 0x21b6b265b593b193b2838273b3719541b1766175b184b781762184a76175b18487a3b1935273817321739143a37287a1762132a084a781a721a7b794b384)) = box27686_29_gram2670_run32 := by decide +kernel

private theorem box27686_29_gram2670_run : box27686_29_gram2662_right.bind (run row27686Orientation.signs 63 0x21b6b265b593b193b2838273b3719541b1766175b184b781762184a76175b18487a3b1935273817321739143a37287a1762132a084a781a721a7b794b38497a387a3a273a37232a0a94084a743a787a3a2732173a37287a1a051503132a0a2735341a03132a061a576535043a072635275a1a4715471a371537143717031) = box27686_29_gram2670_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x21b6b265b593b193b2838273b3719541b1766175b184b781762184a76175b18487a3b1935273817321739143a37287a1762132a084a781a721a7b794b38497a387a3a273a37232a0a94084a743a787a3a2732173a37287a1a051503132a0a2735341a03132a061a576535043a072635275a1a4715471a371537143717031 box27686_29_gram2670_run0_eq (box27686_29_gram2670_run32_eq)

def box27686_29_gram2670 : Tree 12 := .close 63 0x21b6b265b593b193b2838273b3719541b1766175b184b781762184a76175b18487a3b1935273817321739143a37287a1762132a084a781a721a7b794b38497a387a3a273a37232a0a94084a743a787a3a2732173a37287a1a051503132a0a2735341a03132a061a576535043a072635275a1a4715471a371537143717031
private theorem box27686_29_gram2670_checked : box27686_29_gram2670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2662_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2670_run (by decide +kernel)

def box27686_29_gram2662 : Tree 12 := .split 6 0x5273537143a775a154a1a471 1 7 (-40357871039510) box27686_29_gram2663 box27686_29_gram2670
private theorem box27686_29_gram2662_checked : box27686_29_gram2662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2661_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2662_run box27686_29_gram2662_left_eq box27686_29_gram2662_right_eq box27686_29_gram2663_checked box27686_29_gram2670_checked

private def box27686_29_gram2671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2661_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b37698a396a3b781a62186217621a32163212130321032a721a761a5b175b18475a3b493a273827381a282a1b7815371a621a3212130321084a743a732a721a761a587a375a321a3b193a2738273914381a287a15371a621a321321043a732a721a761a5b794b384b18497a391a321a3a2738273a621a321a940321084a721a721a3a2735341a031403132a043a732a761a5a67587a381a3a27387a175a154a1a471a371a031))).map Grid.toRows)
private def box27686_29_gram2671_run0 : Option (Grid 12) := box27686_29_gram2671_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2671_run0_eq : (box27686_29_gram2661_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b37698a396a3b781a62186217621a32163212130321032a721a761a5b175b18475a3b493a273827381a282a1b7815371a621a3212130321084a743a732a721a761a587a375a321a3b193a2738273914381a287a15371a621a321321043a732a721a761a5b794b384b18497a391a321a3a2738273a621a321a940321084a721a721a3a2735341a031403132a043a732a761a5a67587a381a3a27387a175a154a1a471a371a031)) = box27686_29_gram2671_run0 := by decide +kernel

private def box27686_29_gram2671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2671_run0.bind (run row27686Orientation.signs 32 0x63b996b898b6b37698a396a3b781a62186217621a32163212130321032a721a761a5b175b18475a3b493a273827381a282a1b7815371a621a3212130321084a743a732a721a761a587a375a321a3b193a2738273914381a287a15371a621a321321043a732a721a761a5b794))).map Grid.toRows)
private def box27686_29_gram2671_run32 : Option (Grid 12) := box27686_29_gram2671_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2671_run32_eq : (box27686_29_gram2671_run0.bind (run row27686Orientation.signs 32 0x63b996b898b6b37698a396a3b781a62186217621a32163212130321032a721a761a5b175b18475a3b493a273827381a282a1b7815371a621a3212130321084a743a732a721a761a587a375a321a3b193a2738273914381a287a15371a621a321321043a732a721a761a5b794)) = box27686_29_gram2671_run32 := by decide +kernel

private def box27686_29_gram2671_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2671_run32.bind (run row27686Orientation.signs 22 0x63b996b898b6b37698a396a3b781a62186217621a32163212130321032a721a761a5b175b18475a3b493a273))).map Grid.toRows)
private def box27686_29_gram2671_run64 : Option (Grid 12) := box27686_29_gram2671_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2671_run64_eq : (box27686_29_gram2671_run32.bind (run row27686Orientation.signs 22 0x63b996b898b6b37698a396a3b781a62186217621a32163212130321032a721a761a5b175b18475a3b493a273)) = box27686_29_gram2671_run64 := by decide +kernel

private theorem box27686_29_gram2671_run : box27686_29_gram2661_right.bind (run row27686Orientation.signs 86 0x63b996b898b6b37698a396a3b781a62186217621a32163212130321032a721a761a5b175b18475a3b493a273827381a282a1b7815371a621a3212130321084a743a732a721a761a587a375a321a3b193a2738273914381a287a15371a621a321321043a732a721a761a5b794b384b18497a391a321a3a2738273a621a321a940321084a721a721a3a2735341a031403132a043a732a761a5a67587a381a3a27387a175a154a1a471a371a031) = box27686_29_gram2671_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x63b996b898b6b37698a396a3b781a62186217621a32163212130321032a721a761a5b175b18475a3b493a273827381a282a1b7815371a621a3212130321084a743a732a721a761a587a375a321a3b193a2738273914381a287a15371a621a321321043a732a721a761a5b794b384b18497a391a321a3a2738273a621a321a940321084a721a721a3a2735341a031403132a043a732a761a5a67587a381a3a27387a175a154a1a471a371a031 box27686_29_gram2671_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x63b996b898b6b37698a396a3b781a62186217621a32163212130321032a721a761a5b175b18475a3b493a273827381a282a1b7815371a621a3212130321084a743a732a721a761a587a375a321a3b193a2738273914381a287a15371a621a321321043a732a721a761a5b794 box27686_29_gram2671_run32_eq (box27686_29_gram2671_run64_eq))

def box27686_29_gram2671 : Tree 12 := .close 86 0x63b996b898b6b37698a396a3b781a62186217621a32163212130321032a721a761a5b175b18475a3b493a273827381a282a1b7815371a621a3212130321084a743a732a721a761a587a375a321a3b193a2738273914381a287a15371a621a321321043a732a721a761a5b794b384b18497a391a321a3a2738273a621a321a940321084a721a721a3a2735341a031403132a043a732a761a5a67587a381a3a27387a175a154a1a471a371a031
private theorem box27686_29_gram2671_checked : box27686_29_gram2671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2661_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2671_run (by decide +kernel)

def box27686_29_gram2661 : Tree 12 := .split 8 0x32a0a273637232a0a273a072a3717031 1 10 (153078703905422) box27686_29_gram2662 box27686_29_gram2671
theorem box27686_29_gram2661_checked : box27686_29_gram2661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2645_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2661_run box27686_29_gram2661_left_eq box27686_29_gram2661_right_eq box27686_29_gram2662_checked box27686_29_gram2671_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
