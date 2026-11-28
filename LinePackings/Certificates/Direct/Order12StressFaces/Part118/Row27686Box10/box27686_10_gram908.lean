module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram848_right.bind (run row27686Orientation.signs 3 0x9230a471a931))).map Grid.toRows)
private def box27686_10_gram908_run0 : Option (Grid 12) := box27686_10_gram908_run0Rows.map Grid.ofRows
private theorem box27686_10_gram908_run0_eq : (box27686_10_gram848_right.bind (run row27686Orientation.signs 3 0x9230a471a931)) = box27686_10_gram908_run0 := by decide +kernel

private theorem box27686_10_gram908_run : box27686_10_gram848_right.bind (run row27686Orientation.signs 3 0x9230a471a931) = box27686_10_gram908_run0 :=
  box27686_10_gram908_run0_eq

private def box27686_10_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram908_run0 0 0 3 7 (37516303597493) false).map Grid.toRows)
private def box27686_10_gram908_left : Option (Grid 12) := box27686_10_gram908_leftRows.map Grid.ofRows
private theorem box27686_10_gram908_left_eq : splitChild? row27686Orientation.signs box27686_10_gram908_run0 0 0 3 7 (37516303597493) false = box27686_10_gram908_left := by decide +kernel

private def box27686_10_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram908_run0 0 0 3 7 (37516303597493) true).map Grid.toRows)
private def box27686_10_gram908_right : Option (Grid 12) := box27686_10_gram908_rightRows.map Grid.ofRows
private theorem box27686_10_gram908_right_eq : splitChild? row27686Orientation.signs box27686_10_gram908_run0 0 0 3 7 (37516303597493) true = box27686_10_gram908_right := by decide +kernel

private def box27686_10_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram908_left.bind (run row27686Orientation.signs 32 0x61a52173a65376a2635221303210a27352732173a6536352321052732173213032102173213032102173a9402130321021306320321084a7a67587a375a3a173217387a1a471a3715371a031403132a075a371a3a273a173a072a3714371a0317031213043a771a36072a3717031))).map Grid.toRows)
private def box27686_10_gram909_run0 : Option (Grid 12) := box27686_10_gram909_run0Rows.map Grid.ofRows
private theorem box27686_10_gram909_run0_eq : (box27686_10_gram908_left.bind (run row27686Orientation.signs 32 0x61a52173a65376a2635221303210a27352732173a6536352321052732173213032102173213032102173a9402130321021306320321084a7a67587a375a3a173217387a1a471a3715371a031403132a075a371a3a273a173a072a3714371a0317031213043a771a36072a3717031)) = box27686_10_gram909_run0 := by decide +kernel

private def box27686_10_gram909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram909_run0.bind (run row27686Orientation.signs 23 0x61a52173a65376a2635221303210a27352732173a6536352321052732173213032102173213032102173a9402130))).map Grid.toRows)
private def box27686_10_gram909_run32 : Option (Grid 12) := box27686_10_gram909_run32Rows.map Grid.ofRows
private theorem box27686_10_gram909_run32_eq : (box27686_10_gram909_run0.bind (run row27686Orientation.signs 23 0x61a52173a65376a2635221303210a27352732173a6536352321052732173213032102173213032102173a9402130)) = box27686_10_gram909_run32 := by decide +kernel

private theorem box27686_10_gram909_run : box27686_10_gram908_left.bind (run row27686Orientation.signs 55 0x61a52173a65376a2635221303210a27352732173a6536352321052732173213032102173213032102173a9402130321021306320321084a7a67587a375a3a173217387a1a471a3715371a031403132a075a371a3a273a173a072a3714371a0317031213043a771a36072a3717031) = box27686_10_gram909_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x61a52173a65376a2635221303210a27352732173a6536352321052732173213032102173213032102173a9402130321021306320321084a7a67587a375a3a173217387a1a471a3715371a031403132a075a371a3a273a173a072a3714371a0317031213043a771a36072a3717031 box27686_10_gram909_run0_eq (box27686_10_gram909_run32_eq)

private def box27686_10_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram909_run32 0 0 1 7 (-52187225496137) false).map Grid.toRows)
private def box27686_10_gram909_left : Option (Grid 12) := box27686_10_gram909_leftRows.map Grid.ofRows
private theorem box27686_10_gram909_left_eq : splitChild? row27686Orientation.signs box27686_10_gram909_run32 0 0 1 7 (-52187225496137) false = box27686_10_gram909_left := by decide +kernel

private def box27686_10_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram909_run32 0 0 1 7 (-52187225496137) true).map Grid.toRows)
private def box27686_10_gram909_right : Option (Grid 12) := box27686_10_gram909_rightRows.map Grid.ofRows
private theorem box27686_10_gram909_right_eq : splitChild? row27686Orientation.signs box27686_10_gram909_run32 0 0 1 7 (-52187225496137) true = box27686_10_gram909_right := by decide +kernel

private def box27686_10_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram909_left.bind (run row27686Orientation.signs 32 0x906560949574605490a364935493968397536492a382607295627681647154719861826150414231762192a0a940213086b963b996b898b6b3756375617575a392a390a3b783a2738273527387a19671547153719741a341a0318621762132a0a94098409140213086b981a7b3756175b79497a387a375a390a380a3b783a273827321738073914387a19671a4718471537164519741a341a03150314031762132a0a940984091402130321043a781a7617597a387a375a390a380a3a273a173217380739143a072a47184715471a371537143717031762121303210))).map Grid.toRows)
private def box27686_10_gram910_run0 : Option (Grid 12) := box27686_10_gram910_run0Rows.map Grid.ofRows
private theorem box27686_10_gram910_run0_eq : (box27686_10_gram909_left.bind (run row27686Orientation.signs 32 0x906560949574605490a364935493968397536492a382607295627681647154719861826150414231762192a0a940213086b963b996b898b6b3756375617575a392a390a3b783a2738273527387a19671547153719741a341a0318621762132a0a94098409140213086b981a7b3756175b79497a387a375a390a380a3b783a273827321738073914387a19671a4718471537164519741a341a03150314031762132a0a940984091402130321043a781a7617597a387a375a390a380a3a273a173217380739143a072a47184715471a371537143717031762121303210)) = box27686_10_gram910_run0 := by decide +kernel

private def box27686_10_gram910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram910_run0.bind (run row27686Orientation.signs 32 0x906560949574605490a364935493968397536492a382607295627681647154719861826150414231762192a0a940213086b963b996b898b6b3756375617575a392a390a3b783a2738273527387a19671547153719741a341a0318621762132a0a94098409140213086b981a7b3756175b79497a387a375a390a380a3b783a273827321738073914387a19671a4718471537164519741a341a0315031))).map Grid.toRows)
private def box27686_10_gram910_run32 : Option (Grid 12) := box27686_10_gram910_run32Rows.map Grid.ofRows
private theorem box27686_10_gram910_run32_eq : (box27686_10_gram910_run0.bind (run row27686Orientation.signs 32 0x906560949574605490a364935493968397536492a382607295627681647154719861826150414231762192a0a940213086b963b996b898b6b3756375617575a392a390a3b783a2738273527387a19671547153719741a341a0318621762132a0a94098409140213086b981a7b3756175b79497a387a375a390a380a3b783a273827321738073914387a19671a4718471537164519741a341a0315031)) = box27686_10_gram910_run32 := by decide +kernel

private def box27686_10_gram910_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram910_run32.bind (run row27686Orientation.signs 32 0x906560949574605490a364935493968397536492a382607295627681647154719861826150414231762192a0a940213086b963b996b898b6b3756375617575a392a390a3b783a2738273527387a19671547153719741a341a0318621))).map Grid.toRows)
private def box27686_10_gram910_run64 : Option (Grid 12) := box27686_10_gram910_run64Rows.map Grid.ofRows
private theorem box27686_10_gram910_run64_eq : (box27686_10_gram910_run32.bind (run row27686Orientation.signs 32 0x906560949574605490a364935493968397536492a382607295627681647154719861826150414231762192a0a940213086b963b996b898b6b3756375617575a392a390a3b783a2738273527387a19671547153719741a341a0318621)) = box27686_10_gram910_run64 := by decide +kernel

private def box27686_10_gram910_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram910_run64.bind (run row27686Orientation.signs 14 0x906560949574605490a364935493968397536492a382607295627681))).map Grid.toRows)
private def box27686_10_gram910_run96 : Option (Grid 12) := box27686_10_gram910_run96Rows.map Grid.ofRows
private theorem box27686_10_gram910_run96_eq : (box27686_10_gram910_run64.bind (run row27686Orientation.signs 14 0x906560949574605490a364935493968397536492a382607295627681)) = box27686_10_gram910_run96 := by decide +kernel

private theorem box27686_10_gram910_run : box27686_10_gram909_left.bind (run row27686Orientation.signs 110 0x906560949574605490a364935493968397536492a382607295627681647154719861826150414231762192a0a940213086b963b996b898b6b3756375617575a392a390a3b783a2738273527387a19671547153719741a341a0318621762132a0a94098409140213086b981a7b3756175b79497a387a375a390a380a3b783a273827321738073914387a19671a4718471537164519741a341a03150314031762132a0a940984091402130321043a781a7617597a387a375a390a380a3a273a173217380739143a072a47184715471a371537143717031762121303210) = box27686_10_gram910_run96 :=
  run_from_eq row27686Orientation.signs 32 78 0x906560949574605490a364935493968397536492a382607295627681647154719861826150414231762192a0a940213086b963b996b898b6b3756375617575a392a390a3b783a2738273527387a19671547153719741a341a0318621762132a0a94098409140213086b981a7b3756175b79497a387a375a390a380a3b783a273827321738073914387a19671a4718471537164519741a341a03150314031762132a0a940984091402130321043a781a7617597a387a375a390a380a3a273a173217380739143a072a47184715471a371537143717031762121303210 box27686_10_gram910_run0_eq (run_from_eq row27686Orientation.signs 32 46 0x906560949574605490a364935493968397536492a382607295627681647154719861826150414231762192a0a940213086b963b996b898b6b3756375617575a392a390a3b783a2738273527387a19671547153719741a341a0318621762132a0a94098409140213086b981a7b3756175b79497a387a375a390a380a3b783a273827321738073914387a19671a4718471537164519741a341a0315031 box27686_10_gram910_run32_eq (run_from_eq row27686Orientation.signs 32 14 0x906560949574605490a364935493968397536492a382607295627681647154719861826150414231762192a0a940213086b963b996b898b6b3756375617575a392a390a3b783a2738273527387a19671547153719741a341a0318621 box27686_10_gram910_run64_eq (box27686_10_gram910_run96_eq)))

def box27686_10_gram910 : Tree 12 := .close 110 0x906560949574605490a364935493968397536492a382607295627681647154719861826150414231762192a0a940213086b963b996b898b6b3756375617575a392a390a3b783a2738273527387a19671547153719741a341a0318621762132a0a94098409140213086b981a7b3756175b79497a387a375a390a380a3b783a273827321738073914387a19671a4718471537164519741a341a03150314031762132a0a940984091402130321043a781a7617597a387a375a390a380a3a273a173217380739143a072a47184715471a371537143717031762121303210
private theorem box27686_10_gram910_checked : box27686_10_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram909_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram910_run (by decide +kernel)

private def box27686_10_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram909_right.bind (run row27686Orientation.signs 32 0x21b6b176b175b765b265b79497a3b593b193b783b283b57382739562b16287a1762192a032a0a9409540914021309610321021a7b3756175b794957497a387a375a352a381a390a350a3b783a2739143a072605287a173a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_10_gram911_run0 : Option (Grid 12) := box27686_10_gram911_run0Rows.map Grid.ofRows
private theorem box27686_10_gram911_run0_eq : (box27686_10_gram909_right.bind (run row27686Orientation.signs 32 0x21b6b176b175b765b265b79497a3b593b193b783b283b57382739562b16287a1762192a032a0a9409540914021309610321021a7b3756175b794957497a387a375a352a381a390a350a3b783a2739143a072605287a173a1a4715471a3715371437170317621)) = box27686_10_gram911_run0 := by decide +kernel

private def box27686_10_gram911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram911_run0.bind (run row27686Orientation.signs 19 0x21b6b176b175b765b265b79497a3b593b193b783b283b57382739562b16287a1762192a032a0))).map Grid.toRows)
private def box27686_10_gram911_run32 : Option (Grid 12) := box27686_10_gram911_run32Rows.map Grid.ofRows
private theorem box27686_10_gram911_run32_eq : (box27686_10_gram911_run0.bind (run row27686Orientation.signs 19 0x21b6b176b175b765b265b79497a3b593b193b783b283b57382739562b16287a1762192a032a0)) = box27686_10_gram911_run32 := by decide +kernel

private theorem box27686_10_gram911_run : box27686_10_gram909_right.bind (run row27686Orientation.signs 51 0x21b6b176b175b765b265b79497a3b593b193b783b283b57382739562b16287a1762192a032a0a9409540914021309610321021a7b3756175b794957497a387a375a352a381a390a350a3b783a2739143a072605287a173a1a4715471a3715371437170317621) = box27686_10_gram911_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x21b6b176b175b765b265b79497a3b593b193b783b283b57382739562b16287a1762192a032a0a9409540914021309610321021a7b3756175b794957497a387a375a352a381a390a350a3b783a2739143a072605287a173a1a4715471a3715371437170317621 box27686_10_gram911_run0_eq (box27686_10_gram911_run32_eq)

def box27686_10_gram911 : Tree 12 := .close 51 0x21b6b176b175b765b265b79497a3b593b193b783b283b57382739562b16287a1762192a032a0a9409540914021309610321021a7b3756175b794957497a387a375a352a381a390a350a3b783a2739143a072605287a173a1a4715471a3715371437170317621
private theorem box27686_10_gram911_checked : box27686_10_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram909_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram911_run (by decide +kernel)

def box27686_10_gram909 : Tree 12 := .split 55 0x61a52173a65376a2635221303210a27352732173a6536352321052732173213032102173213032102173a9402130321021306320321084a7a67587a375a3a173217387a1a471a3715371a031403132a075a371a3a273a173a072a3714371a0317031213043a771a36072a3717031 1 7 (-52187225496137) box27686_10_gram910 box27686_10_gram911
private theorem box27686_10_gram909_checked : box27686_10_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram908_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram909_run box27686_10_gram909_left_eq box27686_10_gram909_right_eq box27686_10_gram910_checked box27686_10_gram911_checked

private def box27686_10_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram908_right.bind (run row27686Orientation.signs 17 0xa27332a0a27332a0a27332a0a072a371a0317031403143a771a5a17575a3a273a371))).map Grid.toRows)
private def box27686_10_gram912_run0 : Option (Grid 12) := box27686_10_gram912_run0Rows.map Grid.ofRows
private theorem box27686_10_gram912_run0_eq : (box27686_10_gram908_right.bind (run row27686Orientation.signs 17 0xa27332a0a27332a0a27332a0a072a371a0317031403143a771a5a17575a3a273a371)) = box27686_10_gram912_run0 := by decide +kernel

private theorem box27686_10_gram912_run : box27686_10_gram908_right.bind (run row27686Orientation.signs 17 0xa27332a0a27332a0a27332a0a072a371a0317031403143a771a5a17575a3a273a371) = box27686_10_gram912_run0 :=
  box27686_10_gram912_run0_eq

private def box27686_10_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram912_run0 0 0 1 7 (-44850011929603) false).map Grid.toRows)
private def box27686_10_gram912_left : Option (Grid 12) := box27686_10_gram912_leftRows.map Grid.ofRows
private theorem box27686_10_gram912_left_eq : splitChild? row27686Orientation.signs box27686_10_gram912_run0 0 0 1 7 (-44850011929603) false = box27686_10_gram912_left := by decide +kernel

private def box27686_10_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram912_run0 0 0 1 7 (-44850011929603) true).map Grid.toRows)
private def box27686_10_gram912_right : Option (Grid 12) := box27686_10_gram912_rightRows.map Grid.ofRows
private theorem box27686_10_gram912_right_eq : splitChild? row27686Orientation.signs box27686_10_gram912_run0 0 0 1 7 (-44850011929603) true = box27686_10_gram912_right := by decide +kernel

private def box27686_10_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram912_left.bind (run row27686Orientation.signs 7 0x32a0a2736372a072a371703132a0))).map Grid.toRows)
private def box27686_10_gram913_run0 : Option (Grid 12) := box27686_10_gram913_run0Rows.map Grid.ofRows
private theorem box27686_10_gram913_run0_eq : (box27686_10_gram912_left.bind (run row27686Orientation.signs 7 0x32a0a2736372a072a371703132a0)) = box27686_10_gram913_run0 := by decide +kernel

private theorem box27686_10_gram913_run : box27686_10_gram912_left.bind (run row27686Orientation.signs 7 0x32a0a2736372a072a371703132a0) = box27686_10_gram913_run0 :=
  box27686_10_gram913_run0_eq

private def box27686_10_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram913_run0 0 0 1 10 (173249373575409) false).map Grid.toRows)
private def box27686_10_gram913_left : Option (Grid 12) := box27686_10_gram913_leftRows.map Grid.ofRows
private theorem box27686_10_gram913_left_eq : splitChild? row27686Orientation.signs box27686_10_gram913_run0 0 0 1 10 (173249373575409) false = box27686_10_gram913_left := by decide +kernel

private def box27686_10_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram913_run0 0 0 1 10 (173249373575409) true).map Grid.toRows)
private def box27686_10_gram913_right : Option (Grid 12) := box27686_10_gram913_rightRows.map Grid.ofRows
private theorem box27686_10_gram913_right_eq : splitChild? row27686Orientation.signs box27686_10_gram913_run0 0 0 1 10 (173249373575409) true = box27686_10_gram913_right := by decide +kernel

private theorem box27686_10_gram914_run : box27686_10_gram913_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram913_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram913_left

private def box27686_10_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram913_left 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram914_left : Option (Grid 12) := box27686_10_gram914_leftRows.map Grid.ofRows
private theorem box27686_10_gram914_left_eq : splitChild? row27686Orientation.signs box27686_10_gram913_left 0 0 3 7 (49537980528146) false = box27686_10_gram914_left := by decide +kernel

private def box27686_10_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram913_left 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram914_right : Option (Grid 12) := box27686_10_gram914_rightRows.map Grid.ofRows
private theorem box27686_10_gram914_right_eq : splitChild? row27686Orientation.signs box27686_10_gram913_left 0 0 3 7 (49537980528146) true = box27686_10_gram914_right := by decide +kernel

private def box27686_10_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram914_left.bind (run row27686Orientation.signs 32 0x86b998b686b998b696716451862186b998b661a59671a6518621984086b984a798b661a590a387a19671a65197419731a62186217621a9409840914086b984a798b661a590a3a27382732173807381a287a19671a65197419731a6218621762132a0a9409840914084a721a761a590a3a27382732173807381a287a182a1a651a62132a021a761a5a27382735471a62132a0a94061a590a3a2732173a62132a0a94021a761a5a67580a3a2732173914376a2a031403132a043a787a375a3a273a072a371537143717031))).map Grid.toRows)
private def box27686_10_gram915_run0 : Option (Grid 12) := box27686_10_gram915_run0Rows.map Grid.ofRows
private theorem box27686_10_gram915_run0_eq : (box27686_10_gram914_left.bind (run row27686Orientation.signs 32 0x86b998b686b998b696716451862186b998b661a59671a6518621984086b984a798b661a590a387a19671a65197419731a62186217621a9409840914086b984a798b661a590a3a27382732173807381a287a19671a65197419731a6218621762132a0a9409840914084a721a761a590a3a27382732173807381a287a182a1a651a62132a021a761a5a27382735471a62132a0a94061a590a3a2732173a62132a0a94021a761a5a67580a3a2732173914376a2a031403132a043a787a375a3a273a072a371537143717031)) = box27686_10_gram915_run0 := by decide +kernel

private def box27686_10_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram915_run0.bind (run row27686Orientation.signs 32 0x86b998b686b998b696716451862186b998b661a59671a6518621984086b984a798b661a590a387a19671a65197419731a62186217621a9409840914086b984a798b661a590a3a27382732173807381a287a19671a65197419731a6218621762132a0a9409840914084a721a761a590a3a27382732173807381a287a182a1a651a62132a021a761a5a273))).map Grid.toRows)
private def box27686_10_gram915_run32 : Option (Grid 12) := box27686_10_gram915_run32Rows.map Grid.ofRows
private theorem box27686_10_gram915_run32_eq : (box27686_10_gram915_run0.bind (run row27686Orientation.signs 32 0x86b998b686b998b696716451862186b998b661a59671a6518621984086b984a798b661a590a387a19671a65197419731a62186217621a9409840914086b984a798b661a590a3a27382732173807381a287a19671a65197419731a6218621762132a0a9409840914084a721a761a590a3a27382732173807381a287a182a1a651a62132a021a761a5a273)) = box27686_10_gram915_run32 := by decide +kernel

private def box27686_10_gram915_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram915_run32.bind (run row27686Orientation.signs 32 0x86b998b686b998b696716451862186b998b661a59671a6518621984086b984a798b661a590a387a19671a65197419731a62186217621a9409840914086b984a798b661a590a3a2738273))).map Grid.toRows)
private def box27686_10_gram915_run64 : Option (Grid 12) := box27686_10_gram915_run64Rows.map Grid.ofRows
private theorem box27686_10_gram915_run64_eq : (box27686_10_gram915_run32.bind (run row27686Orientation.signs 32 0x86b998b686b998b696716451862186b998b661a59671a6518621984086b984a798b661a590a387a19671a65197419731a62186217621a9409840914086b984a798b661a590a3a2738273)) = box27686_10_gram915_run64 := by decide +kernel

private def box27686_10_gram915_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram915_run64.bind (run row27686Orientation.signs 5 0x86b998b686b998b69671))).map Grid.toRows)
private def box27686_10_gram915_run96 : Option (Grid 12) := box27686_10_gram915_run96Rows.map Grid.ofRows
private theorem box27686_10_gram915_run96_eq : (box27686_10_gram915_run64.bind (run row27686Orientation.signs 5 0x86b998b686b998b69671)) = box27686_10_gram915_run96 := by decide +kernel

private theorem box27686_10_gram915_run : box27686_10_gram914_left.bind (run row27686Orientation.signs 101 0x86b998b686b998b696716451862186b998b661a59671a6518621984086b984a798b661a590a387a19671a65197419731a62186217621a9409840914086b984a798b661a590a3a27382732173807381a287a19671a65197419731a6218621762132a0a9409840914084a721a761a590a3a27382732173807381a287a182a1a651a62132a021a761a5a27382735471a62132a0a94061a590a3a2732173a62132a0a94021a761a5a67580a3a2732173914376a2a031403132a043a787a375a3a273a072a371537143717031) = box27686_10_gram915_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0x86b998b686b998b696716451862186b998b661a59671a6518621984086b984a798b661a590a387a19671a65197419731a62186217621a9409840914086b984a798b661a590a3a27382732173807381a287a19671a65197419731a6218621762132a0a9409840914084a721a761a590a3a27382732173807381a287a182a1a651a62132a021a761a5a27382735471a62132a0a94061a590a3a2732173a62132a0a94021a761a5a67580a3a2732173914376a2a031403132a043a787a375a3a273a072a371537143717031 box27686_10_gram915_run0_eq (run_from_eq row27686Orientation.signs 32 37 0x86b998b686b998b696716451862186b998b661a59671a6518621984086b984a798b661a590a387a19671a65197419731a62186217621a9409840914086b984a798b661a590a3a27382732173807381a287a19671a65197419731a6218621762132a0a9409840914084a721a761a590a3a27382732173807381a287a182a1a651a62132a021a761a5a273 box27686_10_gram915_run32_eq (run_from_eq row27686Orientation.signs 32 5 0x86b998b686b998b696716451862186b998b661a59671a6518621984086b984a798b661a590a387a19671a65197419731a62186217621a9409840914086b984a798b661a590a3a2738273 box27686_10_gram915_run64_eq (box27686_10_gram915_run96_eq)))

private def box27686_10_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram915_run96 0 0 1 7 (-55271311382265) false).map Grid.toRows)
private def box27686_10_gram915_left : Option (Grid 12) := box27686_10_gram915_leftRows.map Grid.ofRows
private theorem box27686_10_gram915_left_eq : splitChild? row27686Orientation.signs box27686_10_gram915_run96 0 0 1 7 (-55271311382265) false = box27686_10_gram915_left := by decide +kernel

private def box27686_10_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram915_run96 0 0 1 7 (-55271311382265) true).map Grid.toRows)
private def box27686_10_gram915_right : Option (Grid 12) := box27686_10_gram915_rightRows.map Grid.ofRows
private theorem box27686_10_gram915_right_eq : splitChild? row27686Orientation.signs box27686_10_gram915_run96 0 0 1 7 (-55271311382265) true = box27686_10_gram915_right := by decide +kernel

private def box27686_10_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram915_left.bind (run row27686Orientation.signs 32 0x6094605490a364936492a3826471547182615031403176216321602192a032a0a94086b963b996b8b39843a742a721a798b66375617575a390a3a27321735073a0729671a471a371537143719741973170317621))).map Grid.toRows)
private def box27686_10_gram916_run0 : Option (Grid 12) := box27686_10_gram916_run0Rows.map Grid.ofRows
private theorem box27686_10_gram916_run0_eq : (box27686_10_gram915_left.bind (run row27686Orientation.signs 32 0x6094605490a364936492a3826471547182615031403176216321602192a032a0a94086b963b996b8b39843a742a721a798b66375617575a390a3a27321735073a0729671a471a371537143719741973170317621)) = box27686_10_gram916_run0 := by decide +kernel

private def box27686_10_gram916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram916_run0.bind (run row27686Orientation.signs 10 0x6094605490a364936492a3826471547182615031))).map Grid.toRows)
private def box27686_10_gram916_run32 : Option (Grid 12) := box27686_10_gram916_run32Rows.map Grid.ofRows
private theorem box27686_10_gram916_run32_eq : (box27686_10_gram916_run0.bind (run row27686Orientation.signs 10 0x6094605490a364936492a3826471547182615031)) = box27686_10_gram916_run32 := by decide +kernel

private theorem box27686_10_gram916_run : box27686_10_gram915_left.bind (run row27686Orientation.signs 42 0x6094605490a364936492a3826471547182615031403176216321602192a032a0a94086b963b996b8b39843a742a721a798b66375617575a390a3a27321735073a0729671a471a371537143719741973170317621) = box27686_10_gram916_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x6094605490a364936492a3826471547182615031403176216321602192a032a0a94086b963b996b8b39843a742a721a798b66375617575a390a3a27321735073a0729671a471a371537143719741973170317621 box27686_10_gram916_run0_eq (box27686_10_gram916_run32_eq)

def box27686_10_gram916 : Tree 12 := .close 42 0x6094605490a364936492a3826471547182615031403176216321602192a032a0a94086b963b996b8b39843a742a721a798b66375617575a390a3a27321735073a0729671a471a371537143719741973170317621
private theorem box27686_10_gram916_checked : box27686_10_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram915_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram916_run (by decide +kernel)

private def box27686_10_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram915_right.bind (run row27686Orientation.signs 32 0x9064605460a36493507364715471503140317621632132a063b996b821a798b6b37563756175b79475a390a3b783a273a07287a19671a371537143719741973170317621))).map Grid.toRows)
private def box27686_10_gram917_run0 : Option (Grid 12) := box27686_10_gram917_run0Rows.map Grid.ofRows
private theorem box27686_10_gram917_run0_eq : (box27686_10_gram915_right.bind (run row27686Orientation.signs 32 0x9064605460a36493507364715471503140317621632132a063b996b821a798b6b37563756175b79475a390a3b783a273a07287a19671a371537143719741973170317621)) = box27686_10_gram917_run0 := by decide +kernel

private def box27686_10_gram917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram917_run0.bind (run row27686Orientation.signs 2 0x90646054))).map Grid.toRows)
private def box27686_10_gram917_run32 : Option (Grid 12) := box27686_10_gram917_run32Rows.map Grid.ofRows
private theorem box27686_10_gram917_run32_eq : (box27686_10_gram917_run0.bind (run row27686Orientation.signs 2 0x90646054)) = box27686_10_gram917_run32 := by decide +kernel

private theorem box27686_10_gram917_run : box27686_10_gram915_right.bind (run row27686Orientation.signs 34 0x9064605460a36493507364715471503140317621632132a063b996b821a798b6b37563756175b79475a390a3b783a273a07287a19671a371537143719741973170317621) = box27686_10_gram917_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x9064605460a36493507364715471503140317621632132a063b996b821a798b6b37563756175b79475a390a3b783a273a07287a19671a371537143719741973170317621 box27686_10_gram917_run0_eq (box27686_10_gram917_run32_eq)

def box27686_10_gram917 : Tree 12 := .close 34 0x9064605460a36493507364715471503140317621632132a063b996b821a798b6b37563756175b79475a390a3b783a273a07287a19671a371537143719741973170317621
private theorem box27686_10_gram917_checked : box27686_10_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram915_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram917_run (by decide +kernel)

def box27686_10_gram915 : Tree 12 := .split 101 0x86b998b686b998b696716451862186b998b661a59671a6518621984086b984a798b661a590a387a19671a65197419731a62186217621a9409840914086b984a798b661a590a3a27382732173807381a287a19671a65197419731a6218621762132a0a9409840914084a721a761a590a3a27382732173807381a287a182a1a651a62132a021a761a5a27382735471a62132a0a94061a590a3a2732173a62132a0a94021a761a5a67580a3a2732173914376a2a031403132a043a787a375a3a273a072a371537143717031 1 7 (-55271311382265) box27686_10_gram916 box27686_10_gram917
private theorem box27686_10_gram915_checked : box27686_10_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram914_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram915_run box27686_10_gram915_left_eq box27686_10_gram915_right_eq box27686_10_gram916_checked box27686_10_gram917_checked

private def box27686_10_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram914_right.bind (run row27686Orientation.signs 26 0x61a5a62161a582732173a62132a021a761a5a273217332a076a282a180a1a0314031a94043a721a787a3a273a072a37143717031))).map Grid.toRows)
private def box27686_10_gram918_run0 : Option (Grid 12) := box27686_10_gram918_run0Rows.map Grid.ofRows
private theorem box27686_10_gram918_run0_eq : (box27686_10_gram914_right.bind (run row27686Orientation.signs 26 0x61a5a62161a582732173a62132a021a761a5a273217332a076a282a180a1a0314031a94043a721a787a3a273a072a37143717031)) = box27686_10_gram918_run0 := by decide +kernel

private theorem box27686_10_gram918_run : box27686_10_gram914_right.bind (run row27686Orientation.signs 26 0x61a5a62161a582732173a62132a021a761a5a273217332a076a282a180a1a0314031a94043a721a787a3a273a072a37143717031) = box27686_10_gram918_run0 :=
  box27686_10_gram918_run0_eq

private def box27686_10_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram918_run0 0 0 1 7 (-55271311382265) false).map Grid.toRows)
private def box27686_10_gram918_left : Option (Grid 12) := box27686_10_gram918_leftRows.map Grid.ofRows
private theorem box27686_10_gram918_left_eq : splitChild? row27686Orientation.signs box27686_10_gram918_run0 0 0 1 7 (-55271311382265) false = box27686_10_gram918_left := by decide +kernel

private def box27686_10_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram918_run0 0 0 1 7 (-55271311382265) true).map Grid.toRows)
private def box27686_10_gram918_right : Option (Grid 12) := box27686_10_gram918_rightRows.map Grid.ofRows
private theorem box27686_10_gram918_right_eq : splitChild? row27686Orientation.signs box27686_10_gram918_run0 0 0 1 7 (-55271311382265) true = box27686_10_gram918_right := by decide +kernel

private def box27686_10_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram918_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967153719741973186217621984091402130321084a732a721a7617587a390a380a3a2732173a0739143a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_10_gram919_run0 : Option (Grid 12) := box27686_10_gram919_run0Rows.map Grid.ofRows
private theorem box27686_10_gram919_run0_eq : (box27686_10_gram918_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967153719741973186217621984091402130321084a732a721a7617587a390a380a3a2732173a0739143a07275a1a471a371437170317621)) = box27686_10_gram919_run0 := by decide +kernel

private def box27686_10_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram919_run0.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_10_gram919_run32 : Option (Grid 12) := box27686_10_gram919_run32Rows.map Grid.ofRows
private theorem box27686_10_gram919_run32_eq : (box27686_10_gram919_run0.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_10_gram919_run32 := by decide +kernel

private theorem box27686_10_gram919_run : box27686_10_gram918_left.bind (run row27686Orientation.signs 33 0x63b996b8b39898b66375967153719741973186217621984091402130321084a732a721a7617587a390a380a3a2732173a0739143a07275a1a471a371437170317621) = box27686_10_gram919_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b66375967153719741973186217621984091402130321084a732a721a7617587a390a380a3a2732173a0739143a07275a1a471a371437170317621 box27686_10_gram919_run0_eq (box27686_10_gram919_run32_eq)

def box27686_10_gram919 : Tree 12 := .close 33 0x63b996b8b39898b66375967153719741973186217621984091402130321084a732a721a7617587a390a380a3a2732173a0739143a07275a1a471a371437170317621
private theorem box27686_10_gram919_checked : box27686_10_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram918_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram919_run (by decide +kernel)

private def box27686_10_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram918_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_10_gram920_run0 : Option (Grid 12) := box27686_10_gram920_run0Rows.map Grid.ofRows
private theorem box27686_10_gram920_run0_eq : (box27686_10_gram918_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_10_gram920_run0 := by decide +kernel

private theorem box27686_10_gram920_run : box27686_10_gram918_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_10_gram920_run0 :=
  box27686_10_gram920_run0_eq

def box27686_10_gram920 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_10_gram920_checked : box27686_10_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram918_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram920_run (by decide +kernel)

def box27686_10_gram918 : Tree 12 := .split 26 0x61a5a62161a582732173a62132a021a761a5a273217332a076a282a180a1a0314031a94043a721a787a3a273a072a37143717031 1 7 (-55271311382265) box27686_10_gram919 box27686_10_gram920
private theorem box27686_10_gram918_checked : box27686_10_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram914_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram918_run box27686_10_gram918_left_eq box27686_10_gram918_right_eq box27686_10_gram919_checked box27686_10_gram920_checked

def box27686_10_gram914 : Tree 12 := .split 0 0x0 3 7 (49537980528146) box27686_10_gram915 box27686_10_gram918
private theorem box27686_10_gram914_checked : box27686_10_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram913_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram914_run box27686_10_gram914_left_eq box27686_10_gram914_right_eq box27686_10_gram915_checked box27686_10_gram918_checked

private def box27686_10_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram913_right.bind (run row27686Orientation.signs 7 0x321032a721a721a3a27373a1a371))).map Grid.toRows)
private def box27686_10_gram921_run0 : Option (Grid 12) := box27686_10_gram921_run0Rows.map Grid.ofRows
private theorem box27686_10_gram921_run0_eq : (box27686_10_gram913_right.bind (run row27686Orientation.signs 7 0x321032a721a721a3a27373a1a371)) = box27686_10_gram921_run0 := by decide +kernel

private theorem box27686_10_gram921_run : box27686_10_gram913_right.bind (run row27686Orientation.signs 7 0x321032a721a721a3a27373a1a371) = box27686_10_gram921_run0 :=
  box27686_10_gram921_run0_eq

def box27686_10_gram921 : Tree 12 := .close 7 0x321032a721a721a3a27373a1a371
private theorem box27686_10_gram921_checked : box27686_10_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram913_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram921_run (by decide +kernel)

def box27686_10_gram913 : Tree 12 := .split 7 0x32a0a2736372a072a371703132a0 1 10 (173249373575409) box27686_10_gram914 box27686_10_gram921
private theorem box27686_10_gram913_checked : box27686_10_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram912_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram913_run box27686_10_gram913_left_eq box27686_10_gram913_right_eq box27686_10_gram914_checked box27686_10_gram921_checked

private def box27686_10_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram912_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5957452a321a390a380a3a27352735073a653635287a154a180a1a4715471a3715371a031403132a0a9406320321043a721a771a5a675a17587a375a352a3a2735273a0726072a471a3715371703132a0))).map Grid.toRows)
private def box27686_10_gram922_run0 : Option (Grid 12) := box27686_10_gram922_run0Rows.map Grid.ofRows
private theorem box27686_10_gram922_run0_eq : (box27686_10_gram912_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5957452a321a390a380a3a27352735073a653635287a154a180a1a4715471a3715371a031403132a0a9406320321043a721a771a5a675a17587a375a352a3a2735273a0726072a471a3715371703132a0)) = box27686_10_gram922_run0 := by decide +kernel

private def box27686_10_gram922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram922_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5957452a321a390a380a3a27352735073))).map Grid.toRows)
private def box27686_10_gram922_run32 : Option (Grid 12) := box27686_10_gram922_run32Rows.map Grid.ofRows
private theorem box27686_10_gram922_run32_eq : (box27686_10_gram922_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5957452a321a390a380a3a27352735073)) = box27686_10_gram922_run32 := by decide +kernel

private def box27686_10_gram922_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram922_run32.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_10_gram922_run64 : Option (Grid 12) := box27686_10_gram922_run64Rows.map Grid.ofRows
private theorem box27686_10_gram922_run64_eq : (box27686_10_gram922_run32.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_10_gram922_run64 := by decide +kernel

private theorem box27686_10_gram922_run : box27686_10_gram912_right.bind (run row27686Orientation.signs 67 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5957452a321a390a380a3a27352735073a653635287a154a180a1a4715471a3715371a031403132a0a9406320321043a721a771a5a675a17587a375a352a3a2735273a0726072a471a3715371703132a0) = box27686_10_gram922_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5957452a321a390a380a3a27352735073a653635287a154a180a1a4715471a3715371a031403132a0a9406320321043a721a771a5a675a17587a375a352a3a2735273a0726072a471a3715371703132a0 box27686_10_gram922_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5957452a321a390a380a3a27352735073 box27686_10_gram922_run32_eq (box27686_10_gram922_run64_eq))

def box27686_10_gram922 : Tree 12 := .close 67 0x63b996b8b39898b69675637597a395a375a3a372956286217621a32196a092a0a9409840954021308210321084a782a781a721a761a5957452a321a390a380a3a27352735073a653635287a154a180a1a4715471a3715371a031403132a0a9406320321043a721a771a5a675a17587a375a352a3a2735273a0726072a471a3715371703132a0
private theorem box27686_10_gram922_checked : box27686_10_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram912_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram922_run (by decide +kernel)

def box27686_10_gram912 : Tree 12 := .split 17 0xa27332a0a27332a0a27332a0a072a371a0317031403143a771a5a17575a3a273a371 1 7 (-44850011929603) box27686_10_gram913 box27686_10_gram922
private theorem box27686_10_gram912_checked : box27686_10_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram908_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram912_run box27686_10_gram912_left_eq box27686_10_gram912_right_eq box27686_10_gram913_checked box27686_10_gram922_checked

def box27686_10_gram908 : Tree 12 := .split 3 0x9230a471a931 3 7 (37516303597493) box27686_10_gram909 box27686_10_gram912
theorem box27686_10_gram908_checked : box27686_10_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram848_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram908_run box27686_10_gram908_left_eq box27686_10_gram908_right_eq box27686_10_gram909_checked box27686_10_gram912_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
