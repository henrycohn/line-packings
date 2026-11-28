module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2311_right.bind (run row27686Orientation.signs 8 0x637232a0a27376536372a072a3717031))).map Grid.toRows)
private def box27686_27_gram2327_run0 : Option (Grid 12) := box27686_27_gram2327_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2327_run0_eq : (box27686_27_gram2311_right.bind (run row27686Orientation.signs 8 0x637232a0a27376536372a072a3717031)) = box27686_27_gram2327_run0 := by decide +kernel

private theorem box27686_27_gram2327_run : box27686_27_gram2311_right.bind (run row27686Orientation.signs 8 0x637232a0a27376536372a072a3717031) = box27686_27_gram2327_run0 :=
  box27686_27_gram2327_run0_eq

private def box27686_27_gram2327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2327_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram2327_left : Option (Grid 12) := box27686_27_gram2327_leftRows.map Grid.ofRows
private theorem box27686_27_gram2327_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2327_run0 0 0 1 10 (152481891742644) false = box27686_27_gram2327_left := by decide +kernel

private def box27686_27_gram2327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2327_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram2327_right : Option (Grid 12) := box27686_27_gram2327_rightRows.map Grid.ofRows
private theorem box27686_27_gram2327_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2327_run0 0 0 1 10 (152481891742644) true = box27686_27_gram2327_right := by decide +kernel

private def box27686_27_gram2328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2327_left.bind (run row27686Orientation.signs 14 0x7653635261a5527332a0a2735371534132a043a775a154a1a471a031))).map Grid.toRows)
private def box27686_27_gram2328_run0 : Option (Grid 12) := box27686_27_gram2328_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2328_run0_eq : (box27686_27_gram2327_left.bind (run row27686Orientation.signs 14 0x7653635261a5527332a0a2735371534132a043a775a154a1a471a031)) = box27686_27_gram2328_run0 := by decide +kernel

private theorem box27686_27_gram2328_run : box27686_27_gram2327_left.bind (run row27686Orientation.signs 14 0x7653635261a5527332a0a2735371534132a043a775a154a1a471a031) = box27686_27_gram2328_run0 :=
  box27686_27_gram2328_run0_eq

private def box27686_27_gram2328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2328_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2328_left : Option (Grid 12) := box27686_27_gram2328_leftRows.map Grid.ofRows
private theorem box27686_27_gram2328_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2328_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2328_left := by decide +kernel

private def box27686_27_gram2328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2328_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2328_right : Option (Grid 12) := box27686_27_gram2328_rightRows.map Grid.ofRows
private theorem box27686_27_gram2328_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2328_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2328_right := by decide +kernel

private def box27686_27_gram2329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2328_left.bind (run row27686Orientation.signs 8 0x32a061a5a073a653a07275a1a3717031))).map Grid.toRows)
private def box27686_27_gram2329_run0 : Option (Grid 12) := box27686_27_gram2329_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2329_run0_eq : (box27686_27_gram2328_left.bind (run row27686Orientation.signs 8 0x32a061a5a073a653a07275a1a3717031)) = box27686_27_gram2329_run0 := by decide +kernel

private theorem box27686_27_gram2329_run : box27686_27_gram2328_left.bind (run row27686Orientation.signs 8 0x32a061a5a073a653a07275a1a3717031) = box27686_27_gram2329_run0 :=
  box27686_27_gram2329_run0_eq

private def box27686_27_gram2329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2329_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram2329_left : Option (Grid 12) := box27686_27_gram2329_leftRows.map Grid.ofRows
private theorem box27686_27_gram2329_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2329_run0 0 0 3 7 (61749709646715) false = box27686_27_gram2329_left := by decide +kernel

private def box27686_27_gram2329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2329_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram2329_right : Option (Grid 12) := box27686_27_gram2329_rightRows.map Grid.ofRows
private theorem box27686_27_gram2329_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2329_run0 0 0 3 7 (61749709646715) true = box27686_27_gram2329_right := by decide +kernel

private def box27686_27_gram2330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2329_left.bind (run row27686Orientation.signs 32 0x32a0a94021a787a390a3a273827381732173a37287a1705132a061a587a3a273a0735073a3727051a62132a0a940a2732173a073507332a0957170519731503140319574a273a07350739143a072a371537143717031))).map Grid.toRows)
private def box27686_27_gram2330_run0 : Option (Grid 12) := box27686_27_gram2330_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2330_run0_eq : (box27686_27_gram2329_left.bind (run row27686Orientation.signs 32 0x32a0a94021a787a390a3a273827381732173a37287a1705132a061a587a3a273a0735073a3727051a62132a0a940a2732173a073507332a0957170519731503140319574a273a07350739143a072a371537143717031)) = box27686_27_gram2330_run0 := by decide +kernel

private def box27686_27_gram2330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2330_run0.bind (run row27686Orientation.signs 11 0x32a0a94021a787a390a3a273827381732173a37287a1))).map Grid.toRows)
private def box27686_27_gram2330_run32 : Option (Grid 12) := box27686_27_gram2330_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2330_run32_eq : (box27686_27_gram2330_run0.bind (run row27686Orientation.signs 11 0x32a0a94021a787a390a3a273827381732173a37287a1)) = box27686_27_gram2330_run32 := by decide +kernel

private theorem box27686_27_gram2330_run : box27686_27_gram2329_left.bind (run row27686Orientation.signs 43 0x32a0a94021a787a390a3a273827381732173a37287a1705132a061a587a3a273a0735073a3727051a62132a0a940a2732173a073507332a0957170519731503140319574a273a07350739143a072a371537143717031) = box27686_27_gram2330_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x32a0a94021a787a390a3a273827381732173a37287a1705132a061a587a3a273a0735073a3727051a62132a0a940a2732173a073507332a0957170519731503140319574a273a07350739143a072a371537143717031 box27686_27_gram2330_run0_eq (box27686_27_gram2330_run32_eq)

private def box27686_27_gram2330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2330_run32 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram2330_left : Option (Grid 12) := box27686_27_gram2330_leftRows.map Grid.ofRows
private theorem box27686_27_gram2330_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2330_run32 0 0 1 10 (146834082333351) false = box27686_27_gram2330_left := by decide +kernel

private def box27686_27_gram2330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2330_run32 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram2330_right : Option (Grid 12) := box27686_27_gram2330_rightRows.map Grid.ofRows
private theorem box27686_27_gram2330_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2330_run32 0 0 1 10 (146834082333351) true = box27686_27_gram2330_right := by decide +kernel

private def box27686_27_gram2331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2330_left.bind (run row27686Orientation.signs 25 0x217387a182a1862132a021a761a58573a27382738173217332a087a3a37287a1a051503132a0a07353717051a62175a182a1))).map Grid.toRows)
private def box27686_27_gram2331_run0 : Option (Grid 12) := box27686_27_gram2331_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2331_run0_eq : (box27686_27_gram2330_left.bind (run row27686Orientation.signs 25 0x217387a182a1862132a021a761a58573a27382738173217332a087a3a37287a1a051503132a0a07353717051a62175a182a1)) = box27686_27_gram2331_run0 := by decide +kernel

private theorem box27686_27_gram2331_run : box27686_27_gram2330_left.bind (run row27686Orientation.signs 25 0x217387a182a1862132a021a761a58573a27382738173217332a087a3a37287a1a051503132a0a07353717051a62175a182a1) = box27686_27_gram2331_run0 :=
  box27686_27_gram2331_run0_eq

private def box27686_27_gram2331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2331_run0 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram2331_left : Option (Grid 12) := box27686_27_gram2331_leftRows.map Grid.ofRows
private theorem box27686_27_gram2331_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2331_run0 0 0 1 7 (-45009775797126) false = box27686_27_gram2331_left := by decide +kernel

private def box27686_27_gram2331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2331_run0 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram2331_right : Option (Grid 12) := box27686_27_gram2331_rightRows.map Grid.ofRows
private theorem box27686_27_gram2331_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2331_run0 0 0 1 7 (-45009775797126) true = box27686_27_gram2331_right := by decide +kernel

private def box27686_27_gram2332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2331_left.bind (run row27686Orientation.signs 32 0x409898b690a3987380739671847170519731503140318621762198a082a0a94086b984a781a721a798b69675617587a380a3a2732173a07380739853975395439143a07275a1a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_27_gram2332_run0 : Option (Grid 12) := box27686_27_gram2332_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2332_run0_eq : (box27686_27_gram2331_left.bind (run row27686Orientation.signs 32 0x409898b690a3987380739671847170519731503140318621762198a082a0a94086b984a781a721a798b69675617587a380a3a2732173a07380739853975395439143a07275a1a4715471a371537143717051973170317621)) = box27686_27_gram2332_run0 := by decide +kernel

private def box27686_27_gram2332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2332_run0.bind (run row27686Orientation.signs 12 0x409898b690a3987380739671847170519731503140318621))).map Grid.toRows)
private def box27686_27_gram2332_run32 : Option (Grid 12) := box27686_27_gram2332_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2332_run32_eq : (box27686_27_gram2332_run0.bind (run row27686Orientation.signs 12 0x409898b690a3987380739671847170519731503140318621)) = box27686_27_gram2332_run32 := by decide +kernel

private theorem box27686_27_gram2332_run : box27686_27_gram2331_left.bind (run row27686Orientation.signs 44 0x409898b690a3987380739671847170519731503140318621762198a082a0a94086b984a781a721a798b69675617587a380a3a2732173a07380739853975395439143a07275a1a4715471a371537143717051973170317621) = box27686_27_gram2332_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x409898b690a3987380739671847170519731503140318621762198a082a0a94086b984a781a721a798b69675617587a380a3a2732173a07380739853975395439143a07275a1a4715471a371537143717051973170317621 box27686_27_gram2332_run0_eq (box27686_27_gram2332_run32_eq)

def box27686_27_gram2332 : Tree 12 := .close 44 0x409898b690a3987380739671847170519731503140318621762198a082a0a94086b984a781a721a798b69675617587a380a3a2732173a07380739853975395439143a07275a1a4715471a371537143717051973170317621
private theorem box27686_27_gram2332_checked : box27686_27_gram2332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2331_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2332_run (by decide +kernel)

private def box27686_27_gram2333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2331_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69875867587a38573a372967195718571973132a086b998b696756375617587a39853975395439143a07287a175a15471a3715371437170317621))).map Grid.toRows)
private def box27686_27_gram2333_run0 : Option (Grid 12) := box27686_27_gram2333_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2333_run0_eq : (box27686_27_gram2331_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69875867587a38573a372967195718571973132a086b998b696756375617587a39853975395439143a07287a175a15471a3715371437170317621)) = box27686_27_gram2333_run0 := by decide +kernel

private def box27686_27_gram2333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2333_run0.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_27_gram2333_run32 : Option (Grid 12) := box27686_27_gram2333_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2333_run32_eq : (box27686_27_gram2333_run0.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_27_gram2333_run32 := by decide +kernel

private theorem box27686_27_gram2333_run : box27686_27_gram2331_right.bind (run row27686Orientation.signs 33 0x63b996b8b39898b69875867587a38573a372967195718571973132a086b998b696756375617587a39853975395439143a07287a175a15471a3715371437170317621) = box27686_27_gram2333_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b69875867587a38573a372967195718571973132a086b998b696756375617587a39853975395439143a07287a175a15471a3715371437170317621 box27686_27_gram2333_run0_eq (box27686_27_gram2333_run32_eq)

def box27686_27_gram2333 : Tree 12 := .close 33 0x63b996b8b39898b69875867587a38573a372967195718571973132a086b998b696756375617587a39853975395439143a07287a175a15471a3715371437170317621
private theorem box27686_27_gram2333_checked : box27686_27_gram2333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2331_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2333_run (by decide +kernel)

def box27686_27_gram2331 : Tree 12 := .split 25 0x217387a182a1862132a021a761a58573a27382738173217332a087a3a37287a1a051503132a0a07353717051a62175a182a1 1 7 (-45009775797126) box27686_27_gram2332 box27686_27_gram2333
private theorem box27686_27_gram2331_checked : box27686_27_gram2331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2330_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2331_run box27686_27_gram2331_left_eq box27686_27_gram2331_right_eq box27686_27_gram2332_checked box27686_27_gram2333_checked

private def box27686_27_gram2334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2330_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2a37287a182a1967170514031a6218621762192a032a0a940974043a732a721a761a590a3a2738173a07350739753954387a175a154a182a180a1a471a371a621))).map Grid.toRows)
private def box27686_27_gram2334_run0 : Option (Grid 12) := box27686_27_gram2334_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2334_run0_eq : (box27686_27_gram2330_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2a37287a182a1967170514031a6218621762192a032a0a940974043a732a721a761a590a3a2738173a07350739753954387a175a154a182a180a1a471a371a621)) = box27686_27_gram2334_run0 := by decide +kernel

private def box27686_27_gram2334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2334_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2))).map Grid.toRows)
private def box27686_27_gram2334_run32 : Option (Grid 12) := box27686_27_gram2334_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2334_run32_eq : (box27686_27_gram2334_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2)) = box27686_27_gram2334_run32 := by decide +kernel

private theorem box27686_27_gram2334_run : box27686_27_gram2330_right.bind (run row27686Orientation.signs 59 0x63b996b8b39898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2a37287a182a1967170514031a6218621762192a032a0a940974043a732a721a761a590a3a2738173a07350739753954387a175a154a182a180a1a471a371a621) = box27686_27_gram2334_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2a37287a182a1967170514031a6218621762192a032a0a940974043a732a721a761a590a3a2738173a07350739753954387a175a154a182a180a1a471a371a621 box27686_27_gram2334_run0_eq (box27686_27_gram2334_run32_eq)

def box27686_27_gram2334 : Tree 12 := .close 59 0x63b996b8b39898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2a37287a182a1967170514031a6218621762192a032a0a940974043a732a721a761a590a3a2738173a07350739753954387a175a154a182a180a1a471a371a621
private theorem box27686_27_gram2334_checked : box27686_27_gram2334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2330_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2334_run (by decide +kernel)

def box27686_27_gram2330 : Tree 12 := .split 43 0x32a0a94021a787a390a3a273827381732173a37287a1705132a061a587a3a273a0735073a3727051a62132a0a940a2732173a073507332a0957170519731503140319574a273a07350739143a072a371537143717031 1 10 (146834082333351) box27686_27_gram2331 box27686_27_gram2334
private theorem box27686_27_gram2330_checked : box27686_27_gram2330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2329_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2330_run box27686_27_gram2330_left_eq box27686_27_gram2330_right_eq box27686_27_gram2331_checked box27686_27_gram2334_checked

private def box27686_27_gram2335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2329_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6967186217621984084a761a587a382a390a380a3a2738273817321738073a37287a182a1a62132a0a94021a7617587a3a2732173a073a3727051973150314031762132a032a7a2732173a07350739143a072a371537143717031))).map Grid.toRows)
private def box27686_27_gram2335_run0 : Option (Grid 12) := box27686_27_gram2335_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2335_run0_eq : (box27686_27_gram2329_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6967186217621984084a761a587a382a390a380a3a2738273817321738073a37287a182a1a62132a0a94021a7617587a3a2732173a073a3727051973150314031762132a032a7a2732173a07350739143a072a371537143717031)) = box27686_27_gram2335_run0 := by decide +kernel

private def box27686_27_gram2335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2335_run0.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b6967186217621984084a761a587a382a390a380a3a27382738173))).map Grid.toRows)
private def box27686_27_gram2335_run32 : Option (Grid 12) := box27686_27_gram2335_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2335_run32_eq : (box27686_27_gram2335_run0.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b6967186217621984084a761a587a382a390a380a3a27382738173)) = box27686_27_gram2335_run32 := by decide +kernel

private theorem box27686_27_gram2335_run : box27686_27_gram2329_right.bind (run row27686Orientation.signs 51 0x81628132826186b996b898b6967186217621984084a761a587a382a390a380a3a2738273817321738073a37287a182a1a62132a0a94021a7617587a3a2732173a073a3727051973150314031762132a032a7a2732173a07350739143a072a371537143717031) = box27686_27_gram2335_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81628132826186b996b898b6967186217621984084a761a587a382a390a380a3a2738273817321738073a37287a182a1a62132a0a94021a7617587a3a2732173a073a3727051973150314031762132a032a7a2732173a07350739143a072a371537143717031 box27686_27_gram2335_run0_eq (box27686_27_gram2335_run32_eq)

def box27686_27_gram2335 : Tree 12 := .close 51 0x81628132826186b996b898b6967186217621984084a761a587a382a390a380a3a2738273817321738073a37287a182a1a62132a0a94021a7617587a3a2732173a073a3727051973150314031762132a032a7a2732173a07350739143a072a371537143717031
private theorem box27686_27_gram2335_checked : box27686_27_gram2335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2329_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2335_run (by decide +kernel)

def box27686_27_gram2329 : Tree 12 := .split 8 0x32a061a5a073a653a07275a1a3717031 3 7 (61749709646715) box27686_27_gram2330 box27686_27_gram2335
private theorem box27686_27_gram2329_checked : box27686_27_gram2329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2328_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2329_run box27686_27_gram2329_left_eq box27686_27_gram2329_right_eq box27686_27_gram2330_checked box27686_27_gram2335_checked

private def box27686_27_gram2336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2328_right.bind (run row27686Orientation.signs 32 0xb265b593b283b562b281b371954132a0b1766175b18482a3b193a27382735273817321739143a37287a182a1b781a031762132a084a743a781a721a76175b794b384b18497a387a3b193a27321739143a372762132a0a94084a743a7b38487a3a2732173a372a051503132a084a743a721a787a3a273a3725341a03132a0a2735043a07287a175a1a4715471a3715371437175417031))).map Grid.toRows)
private def box27686_27_gram2336_run0 : Option (Grid 12) := box27686_27_gram2336_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2336_run0_eq : (box27686_27_gram2328_right.bind (run row27686Orientation.signs 32 0xb265b593b283b562b281b371954132a0b1766175b18482a3b193a27382735273817321739143a37287a182a1b781a031762132a084a743a781a721a76175b794b384b18497a387a3b193a27321739143a372762132a0a94084a743a7b38487a3a2732173a372a051503132a084a743a721a787a3a273a3725341a03132a0a2735043a07287a175a1a4715471a3715371437175417031)) = box27686_27_gram2336_run0 := by decide +kernel

private def box27686_27_gram2336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2336_run0.bind (run row27686Orientation.signs 32 0xb265b593b283b562b281b371954132a0b1766175b18482a3b193a27382735273817321739143a37287a182a1b781a031762132a084a743a781a721a76175b794b384b18497a387a3b193a27321739143a372762132a0))).map Grid.toRows)
private def box27686_27_gram2336_run32 : Option (Grid 12) := box27686_27_gram2336_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2336_run32_eq : (box27686_27_gram2336_run0.bind (run row27686Orientation.signs 32 0xb265b593b283b562b281b371954132a0b1766175b18482a3b193a27382735273817321739143a37287a182a1b781a031762132a084a743a781a721a76175b794b384b18497a387a3b193a27321739143a372762132a0)) = box27686_27_gram2336_run32 := by decide +kernel

private def box27686_27_gram2336_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2336_run32.bind (run row27686Orientation.signs 11 0xb265b593b283b562b281b371954132a0b1766175b184))).map Grid.toRows)
private def box27686_27_gram2336_run64 : Option (Grid 12) := box27686_27_gram2336_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2336_run64_eq : (box27686_27_gram2336_run32.bind (run row27686Orientation.signs 11 0xb265b593b283b562b281b371954132a0b1766175b184)) = box27686_27_gram2336_run64 := by decide +kernel

private theorem box27686_27_gram2336_run : box27686_27_gram2328_right.bind (run row27686Orientation.signs 75 0xb265b593b283b562b281b371954132a0b1766175b18482a3b193a27382735273817321739143a37287a182a1b781a031762132a084a743a781a721a76175b794b384b18497a387a3b193a27321739143a372762132a0a94084a743a7b38487a3a2732173a372a051503132a084a743a721a787a3a273a3725341a03132a0a2735043a07287a175a1a4715471a3715371437175417031) = box27686_27_gram2336_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xb265b593b283b562b281b371954132a0b1766175b18482a3b193a27382735273817321739143a37287a182a1b781a031762132a084a743a781a721a76175b794b384b18497a387a3b193a27321739143a372762132a0a94084a743a7b38487a3a2732173a372a051503132a084a743a721a787a3a273a3725341a03132a0a2735043a07287a175a1a4715471a3715371437175417031 box27686_27_gram2336_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xb265b593b283b562b281b371954132a0b1766175b18482a3b193a27382735273817321739143a37287a182a1b781a031762132a084a743a781a721a76175b794b384b18497a387a3b193a27321739143a372762132a0 box27686_27_gram2336_run32_eq (box27686_27_gram2336_run64_eq))

def box27686_27_gram2336 : Tree 12 := .close 75 0xb265b593b283b562b281b371954132a0b1766175b18482a3b193a27382735273817321739143a37287a182a1b781a031762132a084a743a781a721a76175b794b384b18497a387a3b193a27321739143a372762132a0a94084a743a7b38487a3a2732173a372a051503132a084a743a721a787a3a273a3725341a03132a0a2735043a07287a175a1a4715471a3715371437175417031
private theorem box27686_27_gram2336_checked : box27686_27_gram2336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2328_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2336_run (by decide +kernel)

def box27686_27_gram2328 : Tree 12 := .split 14 0x7653635261a5527332a0a2735371534132a043a775a154a1a471a031 1 7 (-39416545444152) box27686_27_gram2329 box27686_27_gram2336
private theorem box27686_27_gram2328_checked : box27686_27_gram2328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2327_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2328_run box27686_27_gram2328_left_eq box27686_27_gram2328_right_eq box27686_27_gram2329_checked box27686_27_gram2336_checked

private def box27686_27_gram2337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2327_right.bind (run row27686Orientation.signs 23 0x21a721a3a273a321321021a721a3a273321021a721a3a273321021a721a3a27332a0a273a03132a0a273a371a031))).map Grid.toRows)
private def box27686_27_gram2337_run0 : Option (Grid 12) := box27686_27_gram2337_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2337_run0_eq : (box27686_27_gram2327_right.bind (run row27686Orientation.signs 23 0x21a721a3a273a321321021a721a3a273321021a721a3a273321021a721a3a27332a0a273a03132a0a273a371a031)) = box27686_27_gram2337_run0 := by decide +kernel

private theorem box27686_27_gram2337_run : box27686_27_gram2327_right.bind (run row27686Orientation.signs 23 0x21a721a3a273a321321021a721a3a273321021a721a3a273321021a721a3a27332a0a273a03132a0a273a371a031) = box27686_27_gram2337_run0 :=
  box27686_27_gram2337_run0_eq

private def box27686_27_gram2337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2337_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2337_left : Option (Grid 12) := box27686_27_gram2337_leftRows.map Grid.ofRows
private theorem box27686_27_gram2337_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2337_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2337_left := by decide +kernel

private def box27686_27_gram2337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2337_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2337_right : Option (Grid 12) := box27686_27_gram2337_rightRows.map Grid.ofRows
private theorem box27686_27_gram2337_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2337_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2337_right := by decide +kernel

private def box27686_27_gram2338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2337_left.bind (run row27686Orientation.signs 19 0x321032a721a7a273a372a32132a02130321032a721a7a2732173a072a371a0317031a3213210))).map Grid.toRows)
private def box27686_27_gram2338_run0 : Option (Grid 12) := box27686_27_gram2338_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2338_run0_eq : (box27686_27_gram2337_left.bind (run row27686Orientation.signs 19 0x321032a721a7a273a372a32132a02130321032a721a7a2732173a072a371a0317031a3213210)) = box27686_27_gram2338_run0 := by decide +kernel

private theorem box27686_27_gram2338_run : box27686_27_gram2337_left.bind (run row27686Orientation.signs 19 0x321032a721a7a273a372a32132a02130321032a721a7a2732173a072a371a0317031a3213210) = box27686_27_gram2338_run0 :=
  box27686_27_gram2338_run0_eq

def box27686_27_gram2338 : Tree 12 := .close 19 0x321032a721a7a273a372a32132a02130321032a721a7a2732173a072a371a0317031a3213210
private theorem box27686_27_gram2338_checked : box27686_27_gram2338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2337_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2338_run (by decide +kernel)

private def box27686_27_gram2339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2337_right.bind (run row27686Orientation.signs 5 0x321032a721a721a3a371))).map Grid.toRows)
private def box27686_27_gram2339_run0 : Option (Grid 12) := box27686_27_gram2339_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2339_run0_eq : (box27686_27_gram2337_right.bind (run row27686Orientation.signs 5 0x321032a721a721a3a371)) = box27686_27_gram2339_run0 := by decide +kernel

private theorem box27686_27_gram2339_run : box27686_27_gram2337_right.bind (run row27686Orientation.signs 5 0x321032a721a721a3a371) = box27686_27_gram2339_run0 :=
  box27686_27_gram2339_run0_eq

def box27686_27_gram2339 : Tree 12 := .close 5 0x321032a721a721a3a371
private theorem box27686_27_gram2339_checked : box27686_27_gram2339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2337_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2339_run (by decide +kernel)

def box27686_27_gram2337 : Tree 12 := .split 23 0x21a721a3a273a321321021a721a3a273321021a721a3a273321021a721a3a27332a0a273a03132a0a273a371a031 1 7 (-39416545444152) box27686_27_gram2338 box27686_27_gram2339
private theorem box27686_27_gram2337_checked : box27686_27_gram2337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2327_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2337_run box27686_27_gram2337_left_eq box27686_27_gram2337_right_eq box27686_27_gram2338_checked box27686_27_gram2339_checked

def box27686_27_gram2327 : Tree 12 := .split 8 0x637232a0a27376536372a072a3717031 1 10 (152481891742644) box27686_27_gram2328 box27686_27_gram2337
theorem box27686_27_gram2327_checked : box27686_27_gram2327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2311_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2327_run box27686_27_gram2327_left_eq box27686_27_gram2327_right_eq box27686_27_gram2328_checked box27686_27_gram2337_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
