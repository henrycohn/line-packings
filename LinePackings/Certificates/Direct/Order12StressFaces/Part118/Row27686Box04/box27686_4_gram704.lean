module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram666_right.bind (run row27686Orientation.signs 9 0x923071a5327070a2a931a03175a3a273a371))).map Grid.toRows)
private def box27686_4_gram704_run0 : Option (Grid 12) := box27686_4_gram704_run0Rows.map Grid.ofRows
private theorem box27686_4_gram704_run0_eq : (box27686_4_gram666_right.bind (run row27686Orientation.signs 9 0x923071a5327070a2a931a03175a3a273a371)) = box27686_4_gram704_run0 := by decide +kernel

private theorem box27686_4_gram704_run : box27686_4_gram666_right.bind (run row27686Orientation.signs 9 0x923071a5327070a2a931a03175a3a273a371) = box27686_4_gram704_run0 :=
  box27686_4_gram704_run0_eq

private def box27686_4_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram704_run0 0 0 3 7 (35262457621391) false).map Grid.toRows)
private def box27686_4_gram704_left : Option (Grid 12) := box27686_4_gram704_leftRows.map Grid.ofRows
private theorem box27686_4_gram704_left_eq : splitChild? row27686Orientation.signs box27686_4_gram704_run0 0 0 3 7 (35262457621391) false = box27686_4_gram704_left := by decide +kernel

private def box27686_4_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram704_run0 0 0 3 7 (35262457621391) true).map Grid.toRows)
private def box27686_4_gram704_right : Option (Grid 12) := box27686_4_gram704_rightRows.map Grid.ofRows
private theorem box27686_4_gram704_right_eq : splitChild? row27686Orientation.signs box27686_4_gram704_run0 0 0 3 7 (35262457621391) true = box27686_4_gram704_right := by decide +kernel

private def box27686_4_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram704_left.bind (run row27686Orientation.signs 32 0x61752173a13254a1a471a031762121303210a2732173213032102173a13276a2a07261524031a6212130321043a761a5a175a27352732173a653635221306320321087a375a3527321736072a471a371537170312130321075a371a32173a37153712130))).map Grid.toRows)
private def box27686_4_gram705_run0 : Option (Grid 12) := box27686_4_gram705_run0Rows.map Grid.ofRows
private theorem box27686_4_gram705_run0_eq : (box27686_4_gram704_left.bind (run row27686Orientation.signs 32 0x61752173a13254a1a471a031762121303210a2732173213032102173a13276a2a07261524031a6212130321043a761a5a175a27352732173a653635221306320321087a375a3527321736072a471a371537170312130321075a371a32173a37153712130)) = box27686_4_gram705_run0 := by decide +kernel

private def box27686_4_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram705_run0.bind (run row27686Orientation.signs 18 0x61752173a13254a1a471a031762121303210a2732173213032102173a13276a2a0726152))).map Grid.toRows)
private def box27686_4_gram705_run32 : Option (Grid 12) := box27686_4_gram705_run32Rows.map Grid.ofRows
private theorem box27686_4_gram705_run32_eq : (box27686_4_gram705_run0.bind (run row27686Orientation.signs 18 0x61752173a13254a1a471a031762121303210a2732173213032102173a13276a2a0726152)) = box27686_4_gram705_run32 := by decide +kernel

private theorem box27686_4_gram705_run : box27686_4_gram704_left.bind (run row27686Orientation.signs 50 0x61752173a13254a1a471a031762121303210a2732173213032102173a13276a2a07261524031a6212130321043a761a5a175a27352732173a653635221306320321087a375a3527321736072a471a371537170312130321075a371a32173a37153712130) = box27686_4_gram705_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x61752173a13254a1a471a031762121303210a2732173213032102173a13276a2a07261524031a6212130321043a761a5a175a27352732173a653635221306320321087a375a3527321736072a471a371537170312130321075a371a32173a37153712130 box27686_4_gram705_run0_eq (box27686_4_gram705_run32_eq)

private def box27686_4_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram705_run32 0 0 1 7 (-46031325009129) false).map Grid.toRows)
private def box27686_4_gram705_left : Option (Grid 12) := box27686_4_gram705_leftRows.map Grid.ofRows
private theorem box27686_4_gram705_left_eq : splitChild? row27686Orientation.signs box27686_4_gram705_run32 0 0 1 7 (-46031325009129) false = box27686_4_gram705_left := by decide +kernel

private def box27686_4_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram705_run32 0 0 1 7 (-46031325009129) true).map Grid.toRows)
private def box27686_4_gram705_right : Option (Grid 12) := box27686_4_gram705_rightRows.map Grid.ofRows
private theorem box27686_4_gram705_right_eq : splitChild? row27686Orientation.signs box27686_4_gram705_run32 0 0 1 7 (-46031325009129) true = box27686_4_gram705_right := by decide +kernel

private def box27686_4_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram705_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a3a65376328621a940984086b963b9b39898b6637590a382618621a9409840964086b984a798b66175609487a375a390a380a382736492605287a182a1967164719741a34150414231a0315031403186217621a940984091402130321084a742a76475617597a387a375a392a390a380a3a27382735273217380739143a072a13287a182a1a4715471a371537143716451a03170317621a94021303210))).map Grid.toRows)
private def box27686_4_gram706_run0 : Option (Grid 12) := box27686_4_gram706_run0Rows.map Grid.ofRows
private theorem box27686_4_gram706_run0_eq : (box27686_4_gram705_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a3a65376328621a940984086b963b9b39898b6637590a382618621a9409840964086b984a798b66175609487a375a390a380a382736492605287a182a1967164719741a34150414231a0315031403186217621a940984091402130321084a742a76475617597a387a375a392a390a380a3a27382735273217380739143a072a13287a182a1a4715471a371537143716451a03170317621a94021303210)) = box27686_4_gram706_run0 := by decide +kernel

private def box27686_4_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram706_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a3a65376328621a940984086b963b9b39898b6637590a382618621a9409840964086b984a798b66175609487a375a390a380a382736492605287a182a1967164719741a34150414231a0315031403186217621a9409840914021303210))).map Grid.toRows)
private def box27686_4_gram706_run32 : Option (Grid 12) := box27686_4_gram706_run32Rows.map Grid.ofRows
private theorem box27686_4_gram706_run32_eq : (box27686_4_gram706_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a3a65376328621a940984086b963b9b39898b6637590a382618621a9409840964086b984a798b66175609487a375a390a380a382736492605287a182a1967164719741a34150414231a0315031403186217621a9409840914021303210)) = box27686_4_gram706_run32 := by decide +kernel

private def box27686_4_gram706_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram706_run32.bind (run row27686Orientation.signs 19 0x63b8b39898b6637596a3a65376328621a940984086b963b9b39898b6637590a382618621a940))).map Grid.toRows)
private def box27686_4_gram706_run64 : Option (Grid 12) := box27686_4_gram706_run64Rows.map Grid.ofRows
private theorem box27686_4_gram706_run64_eq : (box27686_4_gram706_run32.bind (run row27686Orientation.signs 19 0x63b8b39898b6637596a3a65376328621a940984086b963b9b39898b6637590a382618621a940)) = box27686_4_gram706_run64 := by decide +kernel

private theorem box27686_4_gram706_run : box27686_4_gram705_left.bind (run row27686Orientation.signs 83 0x63b8b39898b6637596a3a65376328621a940984086b963b9b39898b6637590a382618621a9409840964086b984a798b66175609487a375a390a380a382736492605287a182a1967164719741a34150414231a0315031403186217621a940984091402130321084a742a76475617597a387a375a392a390a380a3a27382735273217380739143a072a13287a182a1a4715471a371537143716451a03170317621a94021303210) = box27686_4_gram706_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x63b8b39898b6637596a3a65376328621a940984086b963b9b39898b6637590a382618621a9409840964086b984a798b66175609487a375a390a380a382736492605287a182a1967164719741a34150414231a0315031403186217621a940984091402130321084a742a76475617597a387a375a392a390a380a3a27382735273217380739143a072a13287a182a1a4715471a371537143716451a03170317621a94021303210 box27686_4_gram706_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x63b8b39898b6637596a3a65376328621a940984086b963b9b39898b6637590a382618621a9409840964086b984a798b66175609487a375a390a380a382736492605287a182a1967164719741a34150414231a0315031403186217621a9409840914021303210 box27686_4_gram706_run32_eq (box27686_4_gram706_run64_eq))

def box27686_4_gram706 : Tree 12 := .close 83 0x63b8b39898b6637596a3a65376328621a940984086b963b9b39898b6637590a382618621a9409840964086b984a798b66175609487a375a390a380a382736492605287a182a1967164719741a34150414231a0315031403186217621a940984091402130321084a742a76475617597a387a375a392a390a380a3a27382735273217380739143a072a13287a182a1a4715471a371537143716451a03170317621a94021303210
private theorem box27686_4_gram706_checked : box27686_4_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram705_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram706_run (by decide +kernel)

private def box27686_4_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram705_right.bind (run row27686Orientation.signs 13 0x63b8b3756375b79497a375a3b78387a18671a37153717621a940))).map Grid.toRows)
private def box27686_4_gram707_run0 : Option (Grid 12) := box27686_4_gram707_run0Rows.map Grid.ofRows
private theorem box27686_4_gram707_run0_eq : (box27686_4_gram705_right.bind (run row27686Orientation.signs 13 0x63b8b3756375b79497a375a3b78387a18671a37153717621a940)) = box27686_4_gram707_run0 := by decide +kernel

private theorem box27686_4_gram707_run : box27686_4_gram705_right.bind (run row27686Orientation.signs 13 0x63b8b3756375b79497a375a3b78387a18671a37153717621a940) = box27686_4_gram707_run0 :=
  box27686_4_gram707_run0_eq

def box27686_4_gram707 : Tree 12 := .close 13 0x63b8b3756375b79497a375a3b78387a18671a37153717621a940
private theorem box27686_4_gram707_checked : box27686_4_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram705_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram707_run (by decide +kernel)

def box27686_4_gram705 : Tree 12 := .split 50 0x61752173a13254a1a471a031762121303210a2732173213032102173a13276a2a07261524031a6212130321043a761a5a175a27352732173a653635221306320321087a375a3527321736072a471a371537170312130321075a371a32173a37153712130 1 7 (-46031325009129) box27686_4_gram706 box27686_4_gram707
private theorem box27686_4_gram705_checked : box27686_4_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram704_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram705_run box27686_4_gram705_left_eq box27686_4_gram705_right_eq box27686_4_gram706_checked box27686_4_gram707_checked

private def box27686_4_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram704_right.bind (run row27686Orientation.signs 28 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273a03140312130321043a7a1752173a47132a02130a273a072a3717031))).map Grid.toRows)
private def box27686_4_gram708_run0 : Option (Grid 12) := box27686_4_gram708_run0Rows.map Grid.ofRows
private theorem box27686_4_gram708_run0_eq : (box27686_4_gram704_right.bind (run row27686Orientation.signs 28 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273a03140312130321043a7a1752173a47132a02130a273a072a3717031)) = box27686_4_gram708_run0 := by decide +kernel

private theorem box27686_4_gram708_run : box27686_4_gram704_right.bind (run row27686Orientation.signs 28 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273a03140312130321043a7a1752173a47132a02130a273a072a3717031) = box27686_4_gram708_run0 :=
  box27686_4_gram708_run0_eq

private def box27686_4_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram708_run0 0 0 1 7 (-42348952059986) false).map Grid.toRows)
private def box27686_4_gram708_left : Option (Grid 12) := box27686_4_gram708_leftRows.map Grid.ofRows
private theorem box27686_4_gram708_left_eq : splitChild? row27686Orientation.signs box27686_4_gram708_run0 0 0 1 7 (-42348952059986) false = box27686_4_gram708_left := by decide +kernel

private def box27686_4_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram708_run0 0 0 1 7 (-42348952059986) true).map Grid.toRows)
private def box27686_4_gram708_right : Option (Grid 12) := box27686_4_gram708_rightRows.map Grid.ofRows
private theorem box27686_4_gram708_right_eq : splitChild? row27686Orientation.signs box27686_4_gram708_run0 0 0 1 7 (-42348952059986) true = box27686_4_gram708_right := by decide +kernel

private def box27686_4_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram708_left.bind (run row27686Orientation.signs 28 0x21a761a5a273a65363522130321021a7a273527370515041503132a02130321021a7a675a273547175a36372a072a3715371703121303210))).map Grid.toRows)
private def box27686_4_gram709_run0 : Option (Grid 12) := box27686_4_gram709_run0Rows.map Grid.ofRows
private theorem box27686_4_gram709_run0_eq : (box27686_4_gram708_left.bind (run row27686Orientation.signs 28 0x21a761a5a273a65363522130321021a7a273527370515041503132a02130321021a7a675a273547175a36372a072a3715371703121303210)) = box27686_4_gram709_run0 := by decide +kernel

private theorem box27686_4_gram709_run : box27686_4_gram708_left.bind (run row27686Orientation.signs 28 0x21a761a5a273a65363522130321021a7a273527370515041503132a02130321021a7a675a273547175a36372a072a3715371703121303210) = box27686_4_gram709_run0 :=
  box27686_4_gram709_run0_eq

private def box27686_4_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram709_run0 0 0 1 10 (171516634374941) false).map Grid.toRows)
private def box27686_4_gram709_left : Option (Grid 12) := box27686_4_gram709_leftRows.map Grid.ofRows
private theorem box27686_4_gram709_left_eq : splitChild? row27686Orientation.signs box27686_4_gram709_run0 0 0 1 10 (171516634374941) false = box27686_4_gram709_left := by decide +kernel

private def box27686_4_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram709_run0 0 0 1 10 (171516634374941) true).map Grid.toRows)
private def box27686_4_gram709_right : Option (Grid 12) := box27686_4_gram709_rightRows.map Grid.ofRows
private theorem box27686_4_gram709_right_eq : splitChild? row27686Orientation.signs box27686_4_gram709_run0 0 0 1 10 (171516634374941) true = box27686_4_gram709_right := by decide +kernel

private def box27686_4_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram709_left.bind (run row27686Orientation.signs 15 0x32a02130a27332a0a27332a061a5a67576a287a175a1a031a62121303210))).map Grid.toRows)
private def box27686_4_gram710_run0 : Option (Grid 12) := box27686_4_gram710_run0Rows.map Grid.ofRows
private theorem box27686_4_gram710_run0_eq : (box27686_4_gram709_left.bind (run row27686Orientation.signs 15 0x32a02130a27332a0a27332a061a5a67576a287a175a1a031a62121303210)) = box27686_4_gram710_run0 := by decide +kernel

private theorem box27686_4_gram710_run : box27686_4_gram709_left.bind (run row27686Orientation.signs 15 0x32a02130a27332a0a27332a061a5a67576a287a175a1a031a62121303210) = box27686_4_gram710_run0 :=
  box27686_4_gram710_run0_eq

private def box27686_4_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram710_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram710_left : Option (Grid 12) := box27686_4_gram710_leftRows.map Grid.ofRows
private theorem box27686_4_gram710_left_eq : splitChild? row27686Orientation.signs box27686_4_gram710_run0 0 0 3 7 (47365958713137) false = box27686_4_gram710_left := by decide +kernel

private def box27686_4_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram710_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram710_right : Option (Grid 12) := box27686_4_gram710_rightRows.map Grid.ofRows
private theorem box27686_4_gram710_right_eq : splitChild? row27686Orientation.signs box27686_4_gram710_run0 0 0 3 7 (47365958713137) true = box27686_4_gram710_right := by decide +kernel

private def box27686_4_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram710_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a36492a38260529671826186217621a9409840213086b998b661a592a390a3a2738273527382a19671a651974197314231a6218621762192a032a0a94098409140213042a721a7617575a390a380a3a27382739143a03150314031762132a0a9402130321084a743a721a787a3a273a072a371537143717031))).map Grid.toRows)
private def box27686_4_gram711_run0 : Option (Grid 12) := box27686_4_gram711_run0Rows.map Grid.ofRows
private theorem box27686_4_gram711_run0_eq : (box27686_4_gram710_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a36492a38260529671826186217621a9409840213086b998b661a592a390a3a2738273527382a19671a651974197314231a6218621762192a032a0a94098409140213042a721a7617575a390a380a3a27382739143a03150314031762132a0a9402130321084a743a721a787a3a273a072a371537143717031)) = box27686_4_gram711_run0 := by decide +kernel

private def box27686_4_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram711_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a36492a38260529671826186217621a9409840213086b998b661a592a390a3a2738273527382a19671a651974197314231a6218621762192a0))).map Grid.toRows)
private def box27686_4_gram711_run32 : Option (Grid 12) := box27686_4_gram711_run32Rows.map Grid.ofRows
private theorem box27686_4_gram711_run32_eq : (box27686_4_gram711_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a36492a38260529671826186217621a9409840213086b998b661a592a390a3a2738273527382a19671a651974197314231a6218621762192a0)) = box27686_4_gram711_run32 := by decide +kernel

private def box27686_4_gram711_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram711_run32.bind (run row27686Orientation.signs 3 0x6431649063b9))).map Grid.toRows)
private def box27686_4_gram711_run64 : Option (Grid 12) := box27686_4_gram711_run64Rows.map Grid.ofRows
private theorem box27686_4_gram711_run64_eq : (box27686_4_gram711_run32.bind (run row27686Orientation.signs 3 0x6431649063b9)) = box27686_4_gram711_run64 := by decide +kernel

private theorem box27686_4_gram711_run : box27686_4_gram710_left.bind (run row27686Orientation.signs 67 0x6431649063b996b8b39898b690a36492a38260529671826186217621a9409840213086b998b661a592a390a3a2738273527382a19671a651974197314231a6218621762192a032a0a94098409140213042a721a7617575a390a380a3a27382739143a03150314031762132a0a9402130321084a743a721a787a3a273a072a371537143717031) = box27686_4_gram711_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x6431649063b996b8b39898b690a36492a38260529671826186217621a9409840213086b998b661a592a390a3a2738273527382a19671a651974197314231a6218621762192a032a0a94098409140213042a721a7617575a390a380a3a27382739143a03150314031762132a0a9402130321084a743a721a787a3a273a072a371537143717031 box27686_4_gram711_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x6431649063b996b8b39898b690a36492a38260529671826186217621a9409840213086b998b661a592a390a3a2738273527382a19671a651974197314231a6218621762192a0 box27686_4_gram711_run32_eq (box27686_4_gram711_run64_eq))

def box27686_4_gram711 : Tree 12 := .close 67 0x6431649063b996b8b39898b690a36492a38260529671826186217621a9409840213086b998b661a592a390a3a2738273527382a19671a651974197314231a6218621762192a032a0a94098409140213042a721a7617575a390a380a3a27382739143a03150314031762132a0a9402130321084a743a721a787a3a273a072a371537143717031
private theorem box27686_4_gram711_checked : box27686_4_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram710_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram711_run (by decide +kernel)

private def box27686_4_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram710_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a086b996b898b661a587a3a27382732173a3729671a6519731a031a6218621762132a09840914084a761a587a390a380a3a273827321739143a37282a1a651a0314031a62132a0a94043a721a761a587a3a2732173a37280a1a0514031a62132a043a7a27321735073a072a371537143717031))).map Grid.toRows)
private def box27686_4_gram712_run0 : Option (Grid 12) := box27686_4_gram712_run0Rows.map Grid.ofRows
private theorem box27686_4_gram712_run0_eq : (box27686_4_gram710_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a086b996b898b661a587a3a27382732173a3729671a6519731a031a6218621762132a09840914084a761a587a390a380a3a273827321739143a37282a1a651a0314031a62132a0a94043a721a761a587a3a2732173a37280a1a0514031a62132a043a7a27321735073a072a371537143717031)) = box27686_4_gram712_run0 := by decide +kernel

private def box27686_4_gram712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram712_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a086b996b898b661a587a3a27382732173a3729671a6519731a031a6218621762132a09840914084a761a587a390a380a3a273))).map Grid.toRows)
private def box27686_4_gram712_run32 : Option (Grid 12) := box27686_4_gram712_run32Rows.map Grid.ofRows
private theorem box27686_4_gram712_run32_eq : (box27686_4_gram712_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a086b996b898b661a587a3a27382732173a3729671a6519731a031a6218621762132a09840914084a761a587a390a380a3a273)) = box27686_4_gram712_run32 := by decide +kernel

private theorem box27686_4_gram712_run : box27686_4_gram710_right.bind (run row27686Orientation.signs 64 0xa283a2738273a382a372826132a086b996b898b661a587a3a27382732173a3729671a6519731a031a6218621762132a09840914084a761a587a390a380a3a273827321739143a37282a1a651a0314031a62132a0a94043a721a761a587a3a2732173a37280a1a0514031a62132a043a7a27321735073a072a371537143717031) = box27686_4_gram712_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xa283a2738273a382a372826132a086b996b898b661a587a3a27382732173a3729671a6519731a031a6218621762132a09840914084a761a587a390a380a3a273827321739143a37282a1a651a0314031a62132a0a94043a721a761a587a3a2732173a37280a1a0514031a62132a043a7a27321735073a072a371537143717031 box27686_4_gram712_run0_eq (box27686_4_gram712_run32_eq)

def box27686_4_gram712 : Tree 12 := .close 64 0xa283a2738273a382a372826132a086b996b898b661a587a3a27382732173a3729671a6519731a031a6218621762132a09840914084a761a587a390a380a3a273827321739143a37282a1a651a0314031a62132a0a94043a721a761a587a3a2732173a37280a1a0514031a62132a043a7a27321735073a072a371537143717031
private theorem box27686_4_gram712_checked : box27686_4_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram710_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram712_run (by decide +kernel)

def box27686_4_gram710 : Tree 12 := .split 15 0x32a02130a27332a0a27332a061a5a67576a287a175a1a031a62121303210 3 7 (47365958713137) box27686_4_gram711 box27686_4_gram712
private theorem box27686_4_gram710_checked : box27686_4_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram709_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram710_run box27686_4_gram710_left_eq box27686_4_gram710_right_eq box27686_4_gram711_checked box27686_4_gram712_checked

private def box27686_4_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram709_right.bind (run row27686Orientation.signs 10 0x312032a721a7a273a321321021a721a3a273a371))).map Grid.toRows)
private def box27686_4_gram713_run0 : Option (Grid 12) := box27686_4_gram713_run0Rows.map Grid.ofRows
private theorem box27686_4_gram713_run0_eq : (box27686_4_gram709_right.bind (run row27686Orientation.signs 10 0x312032a721a7a273a321321021a721a3a273a371)) = box27686_4_gram713_run0 := by decide +kernel

private theorem box27686_4_gram713_run : box27686_4_gram709_right.bind (run row27686Orientation.signs 10 0x312032a721a7a273a321321021a721a3a273a371) = box27686_4_gram713_run0 :=
  box27686_4_gram713_run0_eq

def box27686_4_gram713 : Tree 12 := .close 10 0x312032a721a7a273a321321021a721a3a273a371
private theorem box27686_4_gram713_checked : box27686_4_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram709_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram713_run (by decide +kernel)

def box27686_4_gram709 : Tree 12 := .split 28 0x21a761a5a273a65363522130321021a7a273527370515041503132a02130321021a7a675a273547175a36372a072a3715371703121303210 1 10 (171516634374941) box27686_4_gram710 box27686_4_gram713
private theorem box27686_4_gram709_checked : box27686_4_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram708_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram709_run box27686_4_gram709_left_eq box27686_4_gram709_right_eq box27686_4_gram710_checked box27686_4_gram713_checked

private def box27686_4_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram708_right.bind (run row27686Orientation.signs 32 0x217661a576959675976597a395a375a371a3a69396a2a372956296325371a6217621a321632192a0a9402130321021a771a561a5a67575a352a390a3a2735273a372a072a4715371a03170314031a621a321a9402130321043a721a771a561a5a675a17575a3a2736372a072a471a3715371703121303210))).map Grid.toRows)
private def box27686_4_gram714_run0 : Option (Grid 12) := box27686_4_gram714_run0Rows.map Grid.ofRows
private theorem box27686_4_gram714_run0_eq : (box27686_4_gram708_right.bind (run row27686Orientation.signs 32 0x217661a576959675976597a395a375a371a3a69396a2a372956296325371a6217621a321632192a0a9402130321021a771a561a5a67575a352a390a3a2735273a372a072a4715371a03170314031a621a321a9402130321043a721a771a561a5a675a17575a3a2736372a072a471a3715371703121303210)) = box27686_4_gram714_run0 := by decide +kernel

private def box27686_4_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram714_run0.bind (run row27686Orientation.signs 28 0x217661a576959675976597a395a375a371a3a69396a2a372956296325371a6217621a321632192a0a9402130321021a771a561a5a67575a3))).map Grid.toRows)
private def box27686_4_gram714_run32 : Option (Grid 12) := box27686_4_gram714_run32Rows.map Grid.ofRows
private theorem box27686_4_gram714_run32_eq : (box27686_4_gram714_run0.bind (run row27686Orientation.signs 28 0x217661a576959675976597a395a375a371a3a69396a2a372956296325371a6217621a321632192a0a9402130321021a771a561a5a67575a3)) = box27686_4_gram714_run32 := by decide +kernel

private theorem box27686_4_gram714_run : box27686_4_gram708_right.bind (run row27686Orientation.signs 60 0x217661a576959675976597a395a375a371a3a69396a2a372956296325371a6217621a321632192a0a9402130321021a771a561a5a67575a352a390a3a2735273a372a072a4715371a03170314031a621a321a9402130321043a721a771a561a5a675a17575a3a2736372a072a471a3715371703121303210) = box27686_4_gram714_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x217661a576959675976597a395a375a371a3a69396a2a372956296325371a6217621a321632192a0a9402130321021a771a561a5a67575a352a390a3a2735273a372a072a4715371a03170314031a621a321a9402130321043a721a771a561a5a675a17575a3a2736372a072a471a3715371703121303210 box27686_4_gram714_run0_eq (box27686_4_gram714_run32_eq)

def box27686_4_gram714 : Tree 12 := .close 60 0x217661a576959675976597a395a375a371a3a69396a2a372956296325371a6217621a321632192a0a9402130321021a771a561a5a67575a352a390a3a2735273a372a072a4715371a03170314031a621a321a9402130321043a721a771a561a5a675a17575a3a2736372a072a471a3715371703121303210
private theorem box27686_4_gram714_checked : box27686_4_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram708_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram714_run (by decide +kernel)

def box27686_4_gram708 : Tree 12 := .split 28 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273a03140312130321043a7a1752173a47132a02130a273a072a3717031 1 7 (-42348952059986) box27686_4_gram709 box27686_4_gram714
private theorem box27686_4_gram708_checked : box27686_4_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram704_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram708_run box27686_4_gram708_left_eq box27686_4_gram708_right_eq box27686_4_gram709_checked box27686_4_gram714_checked

def box27686_4_gram704 : Tree 12 := .split 9 0x923071a5327070a2a931a03175a3a273a371 3 7 (35262457621391) box27686_4_gram705 box27686_4_gram708
theorem box27686_4_gram704_checked : box27686_4_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram666_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram704_run box27686_4_gram704_left_eq box27686_4_gram704_right_eq box27686_4_gram705_checked box27686_4_gram708_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
