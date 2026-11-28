module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram3033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3032_left.bind (run row27686Orientation.signs 2 0x507375a1))).map Grid.toRows)
private def box27686_30_gram3033_run0 : Option (Grid 12) := box27686_30_gram3033_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3033_run0_eq : (box27686_30_gram3032_left.bind (run row27686Orientation.signs 2 0x507375a1)) = box27686_30_gram3033_run0 := by decide +kernel

private theorem box27686_30_gram3033_run : box27686_30_gram3032_left.bind (run row27686Orientation.signs 2 0x507375a1) = box27686_30_gram3033_run0 :=
  box27686_30_gram3033_run0_eq

private def box27686_30_gram3033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3033_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram3033_left : Option (Grid 12) := box27686_30_gram3033_leftRows.map Grid.ofRows
private theorem box27686_30_gram3033_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3033_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram3033_left := by decide +kernel

private def box27686_30_gram3033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3033_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram3033_right : Option (Grid 12) := box27686_30_gram3033_rightRows.map Grid.ofRows
private theorem box27686_30_gram3033_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3033_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram3033_right := by decide +kernel

private def box27686_30_gram3034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3033_left.bind (run row27686Orientation.signs 14 0x765332a7a2736372a351537170515031327075a1a471537197317031))).map Grid.toRows)
private def box27686_30_gram3034_run0 : Option (Grid 12) := box27686_30_gram3034_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3034_run0_eq : (box27686_30_gram3033_left.bind (run row27686Orientation.signs 14 0x765332a7a2736372a351537170515031327075a1a471537197317031)) = box27686_30_gram3034_run0 := by decide +kernel

private theorem box27686_30_gram3034_run : box27686_30_gram3033_left.bind (run row27686Orientation.signs 14 0x765332a7a2736372a351537170515031327075a1a471537197317031) = box27686_30_gram3034_run0 :=
  box27686_30_gram3034_run0_eq

private def box27686_30_gram3034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3034_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram3034_left : Option (Grid 12) := box27686_30_gram3034_leftRows.map Grid.ofRows
private theorem box27686_30_gram3034_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3034_run0 0 0 3 7 (86332350202833) false = box27686_30_gram3034_left := by decide +kernel

private def box27686_30_gram3034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3034_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram3034_right : Option (Grid 12) := box27686_30_gram3034_rightRows.map Grid.ofRows
private theorem box27686_30_gram3034_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3034_run0 0 0 3 7 (86332350202833) true = box27686_30_gram3034_right := by decide +kernel

private def box27686_30_gram3035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3034_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a67161a5a671762161a5a671762161a5a6216175762161a5a6219740213061a5a2738073a65376539143904363524031327043a732a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_30_gram3035_run0 : Option (Grid 12) := box27686_30_gram3035_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3035_run0_eq : (box27686_30_gram3034_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a67161a5a671762161a5a671762161a5a6216175762161a5a6219740213061a5a2738073a65376539143904363524031327043a732a787a352736372a371537170313270)) = box27686_30_gram3035_run0 := by decide +kernel

private def box27686_30_gram3035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3035_run0.bind (run row27686Orientation.signs 12 0x61a5a671762161a5a671762161a5a671762161a5a67161a5))).map Grid.toRows)
private def box27686_30_gram3035_run32 : Option (Grid 12) := box27686_30_gram3035_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3035_run32_eq : (box27686_30_gram3035_run0.bind (run row27686Orientation.signs 12 0x61a5a671762161a5a671762161a5a671762161a5a67161a5)) = box27686_30_gram3035_run32 := by decide +kernel

private theorem box27686_30_gram3035_run : box27686_30_gram3034_left.bind (run row27686Orientation.signs 44 0x61a5a671762161a5a671762161a5a671762161a5a67161a5a671762161a5a671762161a5a6216175762161a5a6219740213061a5a2738073a65376539143904363524031327043a732a787a352736372a371537170313270) = box27686_30_gram3035_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a5a671762161a5a671762161a5a671762161a5a67161a5a671762161a5a671762161a5a6216175762161a5a6219740213061a5a2738073a65376539143904363524031327043a732a787a352736372a371537170313270 box27686_30_gram3035_run0_eq (box27686_30_gram3035_run32_eq)

private def box27686_30_gram3035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3035_run32 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram3035_left : Option (Grid 12) := box27686_30_gram3035_leftRows.map Grid.ofRows
private theorem box27686_30_gram3035_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3035_run32 0 0 1 10 (147763657034532) false = box27686_30_gram3035_left := by decide +kernel

private def box27686_30_gram3035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3035_run32 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram3035_right : Option (Grid 12) := box27686_30_gram3035_rightRows.map Grid.ofRows
private theorem box27686_30_gram3035_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3035_run32 0 0 1 10 (147763657034532) true = box27686_30_gram3035_right := by decide +kernel

private def box27686_30_gram3036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3035_left.bind (run row27686Orientation.signs 32 0x987398636372763276819761762186b963b996b8b39898b661a563758193a671967186217621984086b996b884a798b661a5819380738732a67196718261862176219840213086b984a798b661a581938273807387a1a67196718621762132709840974086b961a581938273807391439043a6719671705140317621984084a743a761a587a375a1a671a471a3717621))).map Grid.toRows)
private def box27686_30_gram3036_run0 : Option (Grid 12) := box27686_30_gram3036_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3036_run0_eq : (box27686_30_gram3035_left.bind (run row27686Orientation.signs 32 0x987398636372763276819761762186b963b996b8b39898b661a563758193a671967186217621984086b996b884a798b661a5819380738732a67196718261862176219840213086b984a798b661a581938273807387a1a67196718621762132709840974086b961a581938273807391439043a6719671705140317621984084a743a761a587a375a1a671a471a3717621)) = box27686_30_gram3036_run0 := by decide +kernel

private def box27686_30_gram3036_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3036_run0.bind (run row27686Orientation.signs 32 0x987398636372763276819761762186b963b996b8b39898b661a563758193a671967186217621984086b996b884a798b661a5819380738732a67196718261862176219840213086b984a798b661a58193))).map Grid.toRows)
private def box27686_30_gram3036_run32 : Option (Grid 12) := box27686_30_gram3036_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3036_run32_eq : (box27686_30_gram3036_run0.bind (run row27686Orientation.signs 32 0x987398636372763276819761762186b963b996b8b39898b661a563758193a671967186217621984086b996b884a798b661a5819380738732a67196718261862176219840213086b984a798b661a58193)) = box27686_30_gram3036_run32 := by decide +kernel

private def box27686_30_gram3036_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3036_run32.bind (run row27686Orientation.signs 8 0x987398636372763276819761762186b9))).map Grid.toRows)
private def box27686_30_gram3036_run64 : Option (Grid 12) := box27686_30_gram3036_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3036_run64_eq : (box27686_30_gram3036_run32.bind (run row27686Orientation.signs 8 0x987398636372763276819761762186b9)) = box27686_30_gram3036_run64 := by decide +kernel

private theorem box27686_30_gram3036_run : box27686_30_gram3035_left.bind (run row27686Orientation.signs 72 0x987398636372763276819761762186b963b996b8b39898b661a563758193a671967186217621984086b996b884a798b661a5819380738732a67196718261862176219840213086b984a798b661a581938273807387a1a67196718621762132709840974086b961a581938273807391439043a6719671705140317621984084a743a761a587a375a1a671a471a3717621) = box27686_30_gram3036_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x987398636372763276819761762186b963b996b8b39898b661a563758193a671967186217621984086b996b884a798b661a5819380738732a67196718261862176219840213086b984a798b661a581938273807387a1a67196718621762132709840974086b961a581938273807391439043a6719671705140317621984084a743a761a587a375a1a671a471a3717621 box27686_30_gram3036_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x987398636372763276819761762186b963b996b8b39898b661a563758193a671967186217621984086b996b884a798b661a5819380738732a67196718261862176219840213086b984a798b661a58193 box27686_30_gram3036_run32_eq (box27686_30_gram3036_run64_eq))

def box27686_30_gram3036 : Tree 12 := .close 72 0x987398636372763276819761762186b963b996b8b39898b661a563758193a671967186217621984086b996b884a798b661a5819380738732a67196718261862176219840213086b984a798b661a581938273807387a1a67196718621762132709840974086b961a581938273807391439043a6719671705140317621984084a743a761a587a375a1a671a471a3717621
private theorem box27686_30_gram3036_checked : box27686_30_gram3036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3035_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3036_run (by decide +kernel)

private def box27686_30_gram3037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3035_right.bind (run row27686Orientation.signs 32 0x409884a798b680a2967187618261862186b996b898b661a581938273a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a0518621762132709840974086b961a581938273807391439043a671967153717051403176219840213084a743a732a761a587a3807387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram3037_run0 : Option (Grid 12) := box27686_30_gram3037_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3037_run0_eq : (box27686_30_gram3035_right.bind (run row27686Orientation.signs 32 0x409884a798b680a2967187618261862186b996b898b661a581938273a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a0518621762132709840974086b961a581938273807391439043a671967153717051403176219840213084a743a732a761a587a3807387a175a1a471a371)) = box27686_30_gram3037_run0 := by decide +kernel

private def box27686_30_gram3037_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3037_run0.bind (run row27686Orientation.signs 32 0x409884a798b680a2967187618261862186b996b898b661a581938273a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671))).map Grid.toRows)
private def box27686_30_gram3037_run32 : Option (Grid 12) := box27686_30_gram3037_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3037_run32_eq : (box27686_30_gram3037_run0.bind (run row27686Orientation.signs 32 0x409884a798b680a2967187618261862186b996b898b661a581938273a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671)) = box27686_30_gram3037_run32 := by decide +kernel

private def box27686_30_gram3037_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3037_run32.bind (run row27686Orientation.signs 2 0x409884a7))).map Grid.toRows)
private def box27686_30_gram3037_run64 : Option (Grid 12) := box27686_30_gram3037_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3037_run64_eq : (box27686_30_gram3037_run32.bind (run row27686Orientation.signs 2 0x409884a7)) = box27686_30_gram3037_run64 := by decide +kernel

private theorem box27686_30_gram3037_run : box27686_30_gram3035_right.bind (run row27686Orientation.signs 66 0x409884a798b680a2967187618261862186b996b898b661a581938273a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a0518621762132709840974086b961a581938273807391439043a671967153717051403176219840213084a743a732a761a587a3807387a175a1a471a371) = box27686_30_gram3037_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x409884a798b680a2967187618261862186b996b898b661a581938273a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a0518621762132709840974086b961a581938273807391439043a671967153717051403176219840213084a743a732a761a587a3807387a175a1a471a371 box27686_30_gram3037_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x409884a798b680a2967187618261862186b996b898b661a581938273a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671 box27686_30_gram3037_run32_eq (box27686_30_gram3037_run64_eq))

def box27686_30_gram3037 : Tree 12 := .close 66 0x409884a798b680a2967187618261862186b996b898b661a581938273a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a0518621762132709840974086b961a581938273807391439043a671967153717051403176219840213084a743a732a761a587a3807387a175a1a471a371
private theorem box27686_30_gram3037_checked : box27686_30_gram3037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3035_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3037_run (by decide +kernel)

def box27686_30_gram3035 : Tree 12 := .split 44 0x61a5a671762161a5a671762161a5a671762161a5a67161a5a671762161a5a671762161a5a6216175762161a5a6219740213061a5a2738073a65376539143904363524031327043a732a787a352736372a371537170313270 1 10 (147763657034532) box27686_30_gram3036 box27686_30_gram3037
private theorem box27686_30_gram3035_checked : box27686_30_gram3035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3034_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3035_run box27686_30_gram3035_left_eq box27686_30_gram3035_right_eq box27686_30_gram3036_checked box27686_30_gram3037_checked

private def box27686_30_gram3038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3034_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a621a9409740213032a761a5a2738073a65391436352a451a351a051543150314031327043a732a752736372a371537132717051753170313270))).map Grid.toRows)
private def box27686_30_gram3038_run0 : Option (Grid 12) := box27686_30_gram3038_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3038_run0_eq : (box27686_30_gram3034_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a621a9409740213032a761a5a2738073a65391436352a451a351a051543150314031327043a732a752736372a371537132717051753170313270)) = box27686_30_gram3038_run0 := by decide +kernel

private def box27686_30_gram3038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3038_run0.bind (run row27686Orientation.signs 7 0x61a5a671762161a5a671762161a5))).map Grid.toRows)
private def box27686_30_gram3038_run32 : Option (Grid 12) := box27686_30_gram3038_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3038_run32_eq : (box27686_30_gram3038_run0.bind (run row27686Orientation.signs 7 0x61a5a671762161a5a671762161a5)) = box27686_30_gram3038_run32 := by decide +kernel

private theorem box27686_30_gram3038_run : box27686_30_gram3034_right.bind (run row27686Orientation.signs 39 0x61a5a671762161a5a671762161a5a671762161a5a621a9409740213032a761a5a2738073a65391436352a451a351a051543150314031327043a732a752736372a371537132717051753170313270) = box27686_30_gram3038_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x61a5a671762161a5a671762161a5a671762161a5a621a9409740213032a761a5a2738073a65391436352a451a351a051543150314031327043a732a752736372a371537132717051753170313270 box27686_30_gram3038_run0_eq (box27686_30_gram3038_run32_eq)

private def box27686_30_gram3038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3038_run32 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram3038_left : Option (Grid 12) := box27686_30_gram3038_leftRows.map Grid.ofRows
private theorem box27686_30_gram3038_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3038_run32 0 0 1 10 (147763657034532) false = box27686_30_gram3038_left := by decide +kernel

private def box27686_30_gram3038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3038_run32 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram3038_right : Option (Grid 12) := box27686_30_gram3038_rightRows.map Grid.ofRows
private theorem box27686_30_gram3038_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3038_run32 0 0 1 10 (147763657034532) true = box27686_30_gram3038_right := by decide +kernel

private def box27686_30_gram3039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3038_left.bind (run row27686Orientation.signs 32 0xb3a8ba98b39898b6a9839843ba9296718621762182a08490a94098409740213086b996b884a743a732a798b6b29661a587a392a38193a27391439043a6719671a351a051503140318621762198a082a03270a9409740213086b943a761a58193a273807391439043a67196715371a451705154314031762132a09840213084a743a732a761a587a3a27375a1a671a471a371a351a051))).map Grid.toRows)
private def box27686_30_gram3039_run0 : Option (Grid 12) := box27686_30_gram3039_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3039_run0_eq : (box27686_30_gram3038_left.bind (run row27686Orientation.signs 32 0xb3a8ba98b39898b6a9839843ba9296718621762182a08490a94098409740213086b996b884a743a732a798b6b29661a587a392a38193a27391439043a6719671a351a051503140318621762198a082a03270a9409740213086b943a761a58193a273807391439043a67196715371a451705154314031762132a09840213084a743a732a761a587a3a27375a1a671a471a371a351a051)) = box27686_30_gram3039_run0 := by decide +kernel

private def box27686_30_gram3039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3039_run0.bind (run row27686Orientation.signs 32 0xb3a8ba98b39898b6a9839843ba9296718621762182a08490a94098409740213086b996b884a743a732a798b6b29661a587a392a38193a27391439043a6719671a351a051503140318621762198a082a03270a9409740))).map Grid.toRows)
private def box27686_30_gram3039_run32 : Option (Grid 12) := box27686_30_gram3039_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3039_run32_eq : (box27686_30_gram3039_run0.bind (run row27686Orientation.signs 32 0xb3a8ba98b39898b6a9839843ba9296718621762182a08490a94098409740213086b996b884a743a732a798b6b29661a587a392a38193a27391439043a6719671a351a051503140318621762198a082a03270a9409740)) = box27686_30_gram3039_run32 := by decide +kernel

private def box27686_30_gram3039_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3039_run32.bind (run row27686Orientation.signs 11 0xb3a8ba98b39898b6a9839843ba9296718621762182a0))).map Grid.toRows)
private def box27686_30_gram3039_run64 : Option (Grid 12) := box27686_30_gram3039_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3039_run64_eq : (box27686_30_gram3039_run32.bind (run row27686Orientation.signs 11 0xb3a8ba98b39898b6a9839843ba9296718621762182a0)) = box27686_30_gram3039_run64 := by decide +kernel

private theorem box27686_30_gram3039_run : box27686_30_gram3038_left.bind (run row27686Orientation.signs 75 0xb3a8ba98b39898b6a9839843ba9296718621762182a08490a94098409740213086b996b884a743a732a798b6b29661a587a392a38193a27391439043a6719671a351a051503140318621762198a082a03270a9409740213086b943a761a58193a273807391439043a67196715371a451705154314031762132a09840213084a743a732a761a587a3a27375a1a671a471a371a351a051) = box27686_30_gram3039_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xb3a8ba98b39898b6a9839843ba9296718621762182a08490a94098409740213086b996b884a743a732a798b6b29661a587a392a38193a27391439043a6719671a351a051503140318621762198a082a03270a9409740213086b943a761a58193a273807391439043a67196715371a451705154314031762132a09840213084a743a732a761a587a3a27375a1a671a471a371a351a051 box27686_30_gram3039_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xb3a8ba98b39898b6a9839843ba9296718621762182a08490a94098409740213086b996b884a743a732a798b6b29661a587a392a38193a27391439043a6719671a351a051503140318621762198a082a03270a9409740 box27686_30_gram3039_run32_eq (box27686_30_gram3039_run64_eq))

def box27686_30_gram3039 : Tree 12 := .close 75 0xb3a8ba98b39898b6a9839843ba9296718621762182a08490a94098409740213086b996b884a743a732a798b6b29661a587a392a38193a27391439043a6719671a351a051503140318621762198a082a03270a9409740213086b943a761a58193a273807391439043a67196715371a451705154314031762132a09840213084a743a732a761a587a3a27375a1a671a471a371a351a051
private theorem box27686_30_gram3039_checked : box27686_30_gram3039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3038_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3039_run (by decide +kernel)

private def box27686_30_gram3040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3038_right.bind (run row27686Orientation.signs 32 0xa283a2738273a37282b1b26132a0213032a7b1a661a587a3ba93b1938193a2739143a372a671a351a0515031a621762132a09840213084a743a732a7b3a661a56375a273827380739043ba92a6715371a271a4517051543192314031a6217621632132a0a940213043a732a7b29661a587a392a3a27375a1a6719671a471a451a351a0517621))).map Grid.toRows)
private def box27686_30_gram3040_run0 : Option (Grid 12) := box27686_30_gram3040_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3040_run0_eq : (box27686_30_gram3038_right.bind (run row27686Orientation.signs 32 0xa283a2738273a37282b1b26132a0213032a7b1a661a587a3ba93b1938193a2739143a372a671a351a0515031a621762132a09840213084a743a732a7b3a661a56375a273827380739043ba92a6715371a271a4517051543192314031a6217621632132a0a940213043a732a7b29661a587a392a3a27375a1a6719671a471a451a351a0517621)) = box27686_30_gram3040_run0 := by decide +kernel

private def box27686_30_gram3040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3040_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a37282b1b26132a0213032a7b1a661a587a3ba93b1938193a2739143a372a671a351a0515031a621762132a09840213084a743a732a7b3a661a56375a2738273))).map Grid.toRows)
private def box27686_30_gram3040_run32 : Option (Grid 12) := box27686_30_gram3040_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3040_run32_eq : (box27686_30_gram3040_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a37282b1b26132a0213032a7b1a661a587a3ba93b1938193a2739143a372a671a351a0515031a621762132a09840213084a743a732a7b3a661a56375a2738273)) = box27686_30_gram3040_run32 := by decide +kernel

private def box27686_30_gram3040_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3040_run32.bind (run row27686Orientation.signs 3 0xa283a2738273))).map Grid.toRows)
private def box27686_30_gram3040_run64 : Option (Grid 12) := box27686_30_gram3040_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3040_run64_eq : (box27686_30_gram3040_run32.bind (run row27686Orientation.signs 3 0xa283a2738273)) = box27686_30_gram3040_run64 := by decide +kernel

private theorem box27686_30_gram3040_run : box27686_30_gram3038_right.bind (run row27686Orientation.signs 67 0xa283a2738273a37282b1b26132a0213032a7b1a661a587a3ba93b1938193a2739143a372a671a351a0515031a621762132a09840213084a743a732a7b3a661a56375a273827380739043ba92a6715371a271a4517051543192314031a6217621632132a0a940213043a732a7b29661a587a392a3a27375a1a6719671a471a451a351a0517621) = box27686_30_gram3040_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xa283a2738273a37282b1b26132a0213032a7b1a661a587a3ba93b1938193a2739143a372a671a351a0515031a621762132a09840213084a743a732a7b3a661a56375a273827380739043ba92a6715371a271a4517051543192314031a6217621632132a0a940213043a732a7b29661a587a392a3a27375a1a6719671a471a451a351a0517621 box27686_30_gram3040_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xa283a2738273a37282b1b26132a0213032a7b1a661a587a3ba93b1938193a2739143a372a671a351a0515031a621762132a09840213084a743a732a7b3a661a56375a2738273 box27686_30_gram3040_run32_eq (box27686_30_gram3040_run64_eq))

def box27686_30_gram3040 : Tree 12 := .close 67 0xa283a2738273a37282b1b26132a0213032a7b1a661a587a3ba93b1938193a2739143a372a671a351a0515031a621762132a09840213084a743a732a7b3a661a56375a273827380739043ba92a6715371a271a4517051543192314031a6217621632132a0a940213043a732a7b29661a587a392a3a27375a1a6719671a471a451a351a0517621
private theorem box27686_30_gram3040_checked : box27686_30_gram3040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3038_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3040_run (by decide +kernel)

def box27686_30_gram3038 : Tree 12 := .split 39 0x61a5a671762161a5a671762161a5a671762161a5a621a9409740213032a761a5a2738073a65391436352a451a351a051543150314031327043a732a752736372a371537132717051753170313270 1 10 (147763657034532) box27686_30_gram3039 box27686_30_gram3040
private theorem box27686_30_gram3038_checked : box27686_30_gram3038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3034_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3038_run box27686_30_gram3038_left_eq box27686_30_gram3038_right_eq box27686_30_gram3039_checked box27686_30_gram3040_checked

def box27686_30_gram3034 : Tree 12 := .split 14 0x765332a7a2736372a351537170515031327075a1a471537197317031 3 7 (86332350202833) box27686_30_gram3035 box27686_30_gram3038
private theorem box27686_30_gram3034_checked : box27686_30_gram3034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3033_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3034_run box27686_30_gram3034_left_eq box27686_30_gram3034_right_eq box27686_30_gram3035_checked box27686_30_gram3038_checked

private def box27686_30_gram3041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3033_right.bind (run row27686Orientation.signs 2 0x75a17031))).map Grid.toRows)
private def box27686_30_gram3041_run0 : Option (Grid 12) := box27686_30_gram3041_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3041_run0_eq : (box27686_30_gram3033_right.bind (run row27686Orientation.signs 2 0x75a17031)) = box27686_30_gram3041_run0 := by decide +kernel

private theorem box27686_30_gram3041_run : box27686_30_gram3033_right.bind (run row27686Orientation.signs 2 0x75a17031) = box27686_30_gram3041_run0 :=
  box27686_30_gram3041_run0_eq

private def box27686_30_gram3041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3041_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram3041_left : Option (Grid 12) := box27686_30_gram3041_leftRows.map Grid.ofRows
private theorem box27686_30_gram3041_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3041_run0 0 0 3 7 (86332350202833) false = box27686_30_gram3041_left := by decide +kernel

private def box27686_30_gram3041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3041_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram3041_right : Option (Grid 12) := box27686_30_gram3041_rightRows.map Grid.ofRows
private theorem box27686_30_gram3041_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3041_run0 0 0 3 7 (86332350202833) true = box27686_30_gram3041_right := by decide +kernel

private def box27686_30_gram3042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3041_left.bind (run row27686Orientation.signs 8 0x2130327032a7a2736372a37170313270))).map Grid.toRows)
private def box27686_30_gram3042_run0 : Option (Grid 12) := box27686_30_gram3042_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3042_run0_eq : (box27686_30_gram3041_left.bind (run row27686Orientation.signs 8 0x2130327032a7a2736372a37170313270)) = box27686_30_gram3042_run0 := by decide +kernel

private theorem box27686_30_gram3042_run : box27686_30_gram3041_left.bind (run row27686Orientation.signs 8 0x2130327032a7a2736372a37170313270) = box27686_30_gram3042_run0 :=
  box27686_30_gram3042_run0_eq

private def box27686_30_gram3042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3042_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram3042_left : Option (Grid 12) := box27686_30_gram3042_leftRows.map Grid.ofRows
private theorem box27686_30_gram3042_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3042_run0 0 0 1 10 (147763657034532) false = box27686_30_gram3042_left := by decide +kernel

private def box27686_30_gram3042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3042_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram3042_right : Option (Grid 12) := box27686_30_gram3042_rightRows.map Grid.ofRows
private theorem box27686_30_gram3042_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3042_run0 0 0 1 10 (147763657034532) true = box27686_30_gram3042_right := by decide +kernel

private def box27686_30_gram3043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3042_left.bind (run row27686Orientation.signs 25 0x61a5a67161a5a671762161a5a62161a5a621984061a58273807391434031a62184a743a721a761a587a3a27387a1a471a371))).map Grid.toRows)
private def box27686_30_gram3043_run0 : Option (Grid 12) := box27686_30_gram3043_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3043_run0_eq : (box27686_30_gram3042_left.bind (run row27686Orientation.signs 25 0x61a5a67161a5a671762161a5a62161a5a621984061a58273807391434031a62184a743a721a761a587a3a27387a1a471a371)) = box27686_30_gram3043_run0 := by decide +kernel

private theorem box27686_30_gram3043_run : box27686_30_gram3042_left.bind (run row27686Orientation.signs 25 0x61a5a67161a5a671762161a5a62161a5a621984061a58273807391434031a62184a743a721a761a587a3a27387a1a471a371) = box27686_30_gram3043_run0 :=
  box27686_30_gram3043_run0_eq

private def box27686_30_gram3043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3043_run0 0 0 1 7 (-57257907411744) false).map Grid.toRows)
private def box27686_30_gram3043_left : Option (Grid 12) := box27686_30_gram3043_leftRows.map Grid.ofRows
private theorem box27686_30_gram3043_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3043_run0 0 0 1 7 (-57257907411744) false = box27686_30_gram3043_left := by decide +kernel

private def box27686_30_gram3043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3043_run0 0 0 1 7 (-57257907411744) true).map Grid.toRows)
private def box27686_30_gram3043_right : Option (Grid 12) := box27686_30_gram3043_rightRows.map Grid.ofRows
private theorem box27686_30_gram3043_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3043_run0 0 0 1 7 (-57257907411744) true = box27686_30_gram3043_right := by decide +kernel

private def box27686_30_gram3044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3043_left.bind (run row27686Orientation.signs 30 0x21b661a5b193b28382739143a671826176213270213086b943a732a721a798b6b3a661a587a3a273a6719671a471a371637197317031a62186217621))).map Grid.toRows)
private def box27686_30_gram3044_run0 : Option (Grid 12) := box27686_30_gram3044_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3044_run0_eq : (box27686_30_gram3043_left.bind (run row27686Orientation.signs 30 0x21b661a5b193b28382739143a671826176213270213086b943a732a721a798b6b3a661a587a3a273a6719671a471a371637197317031a62186217621)) = box27686_30_gram3044_run0 := by decide +kernel

private theorem box27686_30_gram3044_run : box27686_30_gram3043_left.bind (run row27686Orientation.signs 30 0x21b661a5b193b28382739143a671826176213270213086b943a732a721a798b6b3a661a587a3a273a6719671a471a371637197317031a62186217621) = box27686_30_gram3044_run0 :=
  box27686_30_gram3044_run0_eq

def box27686_30_gram3044 : Tree 12 := .close 30 0x21b661a5b193b28382739143a671826176213270213086b943a732a721a798b6b3a661a587a3a273a6719671a471a371637197317031a62186217621
private theorem box27686_30_gram3044_checked : box27686_30_gram3044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3043_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3044_run (by decide +kernel)

private def box27686_30_gram3045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3043_right.bind (run row27686Orientation.signs 32 0xb084b06484a380a3b493b083a073a4726472a3726072b062703260326371a27142713271423140317621a3212130321084a742a732a721a7b3a661a587a3a27387a1a671a471a371637143713271a6217621))).map Grid.toRows)
private def box27686_30_gram3045_run0 : Option (Grid 12) := box27686_30_gram3045_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3045_run0_eq : (box27686_30_gram3043_right.bind (run row27686Orientation.signs 32 0xb084b06484a380a3b493b083a073a4726472a3726072b062703260326371a27142713271423140317621a3212130321084a742a732a721a7b3a661a587a3a27387a1a671a471a371637143713271a6217621)) = box27686_30_gram3045_run0 := by decide +kernel

private def box27686_30_gram3045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3045_run0.bind (run row27686Orientation.signs 9 0xb084b06484a380a3b493b083a073a4726472))).map Grid.toRows)
private def box27686_30_gram3045_run32 : Option (Grid 12) := box27686_30_gram3045_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3045_run32_eq : (box27686_30_gram3045_run0.bind (run row27686Orientation.signs 9 0xb084b06484a380a3b493b083a073a4726472)) = box27686_30_gram3045_run32 := by decide +kernel

private theorem box27686_30_gram3045_run : box27686_30_gram3043_right.bind (run row27686Orientation.signs 41 0xb084b06484a380a3b493b083a073a4726472a3726072b062703260326371a27142713271423140317621a3212130321084a742a732a721a7b3a661a587a3a27387a1a671a471a371637143713271a6217621) = box27686_30_gram3045_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb084b06484a380a3b493b083a073a4726472a3726072b062703260326371a27142713271423140317621a3212130321084a742a732a721a7b3a661a587a3a27387a1a671a471a371637143713271a6217621 box27686_30_gram3045_run0_eq (box27686_30_gram3045_run32_eq)

def box27686_30_gram3045 : Tree 12 := .close 41 0xb084b06484a380a3b493b083a073a4726472a3726072b062703260326371a27142713271423140317621a3212130321084a742a732a721a7b3a661a587a3a27387a1a671a471a371637143713271a6217621
private theorem box27686_30_gram3045_checked : box27686_30_gram3045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3043_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3045_run (by decide +kernel)

def box27686_30_gram3043 : Tree 12 := .split 25 0x61a5a67161a5a671762161a5a62161a5a621984061a58273807391434031a62184a743a721a761a587a3a27387a1a471a371 1 7 (-57257907411744) box27686_30_gram3044 box27686_30_gram3045
private theorem box27686_30_gram3043_checked : box27686_30_gram3043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3042_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3043_run box27686_30_gram3043_left_eq box27686_30_gram3043_right_eq box27686_30_gram3044_checked box27686_30_gram3045_checked

private def box27686_30_gram3046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3042_right.bind (run row27686Orientation.signs 14 0x10a3a372321021a7a273a372a27132712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_30_gram3046_run0 : Option (Grid 12) := box27686_30_gram3046_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3046_run0_eq : (box27686_30_gram3042_right.bind (run row27686Orientation.signs 14 0x10a3a372321021a7a273a372a27132712130321032a721a7a273a371)) = box27686_30_gram3046_run0 := by decide +kernel

private theorem box27686_30_gram3046_run : box27686_30_gram3042_right.bind (run row27686Orientation.signs 14 0x10a3a372321021a7a273a372a27132712130321032a721a7a273a371) = box27686_30_gram3046_run0 :=
  box27686_30_gram3046_run0_eq

def box27686_30_gram3046 : Tree 12 := .close 14 0x10a3a372321021a7a273a372a27132712130321032a721a7a273a371
private theorem box27686_30_gram3046_checked : box27686_30_gram3046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3042_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3046_run (by decide +kernel)

def box27686_30_gram3042 : Tree 12 := .split 8 0x2130327032a7a2736372a37170313270 1 10 (147763657034532) box27686_30_gram3043 box27686_30_gram3046
private theorem box27686_30_gram3042_checked : box27686_30_gram3042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3041_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3042_run box27686_30_gram3042_left_eq box27686_30_gram3042_right_eq box27686_30_gram3043_checked box27686_30_gram3046_checked

private def box27686_30_gram3047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3041_right.bind (run row27686Orientation.signs 32 0x61a5a6717621632161a5a671762161a5a671762161a5a62161a5a621213021a7a2736472a3726152a271527142714231503140313270213032a7a2736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram3047_run0 : Option (Grid 12) := box27686_30_gram3047_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3047_run0_eq : (box27686_30_gram3041_right.bind (run row27686Orientation.signs 32 0x61a5a6717621632161a5a671762161a5a671762161a5a62161a5a621213021a7a2736472a3726152a271527142714231503140313270213032a7a2736372a072a3715371437170313270)) = box27686_30_gram3047_run0 := by decide +kernel

private def box27686_30_gram3047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3047_run0.bind (run row27686Orientation.signs 5 0x61a5a6717621632161a5))).map Grid.toRows)
private def box27686_30_gram3047_run32 : Option (Grid 12) := box27686_30_gram3047_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3047_run32_eq : (box27686_30_gram3047_run0.bind (run row27686Orientation.signs 5 0x61a5a6717621632161a5)) = box27686_30_gram3047_run32 := by decide +kernel

private theorem box27686_30_gram3047_run : box27686_30_gram3041_right.bind (run row27686Orientation.signs 37 0x61a5a6717621632161a5a671762161a5a671762161a5a62161a5a621213021a7a2736472a3726152a271527142714231503140313270213032a7a2736372a072a3715371437170313270) = box27686_30_gram3047_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a6717621632161a5a671762161a5a671762161a5a62161a5a621213021a7a2736472a3726152a271527142714231503140313270213032a7a2736372a072a3715371437170313270 box27686_30_gram3047_run0_eq (box27686_30_gram3047_run32_eq)

private def box27686_30_gram3047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3047_run32 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram3047_left : Option (Grid 12) := box27686_30_gram3047_leftRows.map Grid.ofRows
private theorem box27686_30_gram3047_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3047_run32 0 0 1 10 (147763657034532) false = box27686_30_gram3047_left := by decide +kernel

private def box27686_30_gram3047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3047_run32 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram3047_right : Option (Grid 12) := box27686_30_gram3047_rightRows.map Grid.ofRows
private theorem box27686_30_gram3047_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3047_run32 0 0 1 10 (147763657034532) true = box27686_30_gram3047_right := by decide +kernel

private def box27686_30_gram3048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3047_left.bind (run row27686Orientation.signs 32 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b17661a5b364b493b193b783ba73a2738273a67164716371b76176213270b7a861a5b764b364ba93b493b193914370a2a67164716371a62176216321a94043a721a7b3a661a5637587a3a27387a175a1a671a471a371a051a6217621))).map Grid.toRows)
private def box27686_30_gram3048_run0 : Option (Grid 12) := box27686_30_gram3048_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3048_run0_eq : (box27686_30_gram3047_left.bind (run row27686Orientation.signs 32 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b17661a5b364b493b193b783ba73a2738273a67164716371b76176213270b7a861a5b764b364ba93b493b193914370a2a67164716371a62176216321a94043a721a7b3a661a5637587a3a27387a175a1a671a471a371a051a6217621)) = box27686_30_gram3048_run0 := by decide +kernel

private def box27686_30_gram3048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3048_run0.bind (run row27686Orientation.signs 27 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b17661a5b364b493b193b783ba73a2738273a67164716371b7617621))).map Grid.toRows)
private def box27686_30_gram3048_run32 : Option (Grid 12) := box27686_30_gram3048_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3048_run32_eq : (box27686_30_gram3048_run0.bind (run row27686Orientation.signs 27 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b17661a5b364b493b193b783ba73a2738273a67164716371b7617621)) = box27686_30_gram3048_run32 := by decide +kernel

private theorem box27686_30_gram3048_run : box27686_30_gram3047_left.bind (run row27686Orientation.signs 59 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b17661a5b364b493b193b783ba73a2738273a67164716371b76176213270b7a861a5b764b364ba93b493b193914370a2a67164716371a62176216321a94043a721a7b3a661a5637587a3a27387a175a1a671a471a371a051a6217621) = box27686_30_gram3048_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b17661a5b364b493b193b783ba73a2738273a67164716371b76176213270b7a861a5b764b364ba93b493b193914370a2a67164716371a62176216321a94043a721a7b3a661a5637587a3a27387a175a1a671a471a371a051a6217621 box27686_30_gram3048_run0_eq (box27686_30_gram3048_run32_eq)

def box27686_30_gram3048 : Tree 12 := .close 59 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b17661a5b364b493b193b783ba73a2738273a67164716371b76176213270b7a861a5b764b364ba93b493b193914370a2a67164716371a62176216321a94043a721a7b3a661a5637587a3a27387a175a1a671a471a371a051a6217621
private theorem box27686_30_gram3048_checked : box27686_30_gram3048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3047_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3048_run (by decide +kernel)

private def box27686_30_gram3049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3047_right.bind (run row27686Orientation.signs 32 0x81b6b1a661a5867587a3ba93b193ba83a67385739143a372a27132717621a321632153214321a9402130321042a732a721a7b3a6637587a3a273527385a175a1a471a371a051a621))).map Grid.toRows)
private def box27686_30_gram3049_run0 : Option (Grid 12) := box27686_30_gram3049_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3049_run0_eq : (box27686_30_gram3047_right.bind (run row27686Orientation.signs 32 0x81b6b1a661a5867587a3ba93b193ba83a67385739143a372a27132717621a321632153214321a9402130321042a732a721a7b3a6637587a3a273527385a175a1a471a371a051a621)) = box27686_30_gram3049_run0 := by decide +kernel

private def box27686_30_gram3049_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3049_run0.bind (run row27686Orientation.signs 4 0x81b6b1a661a58675))).map Grid.toRows)
private def box27686_30_gram3049_run32 : Option (Grid 12) := box27686_30_gram3049_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3049_run32_eq : (box27686_30_gram3049_run0.bind (run row27686Orientation.signs 4 0x81b6b1a661a58675)) = box27686_30_gram3049_run32 := by decide +kernel

private theorem box27686_30_gram3049_run : box27686_30_gram3047_right.bind (run row27686Orientation.signs 36 0x81b6b1a661a5867587a3ba93b193ba83a67385739143a372a27132717621a321632153214321a9402130321042a732a721a7b3a6637587a3a273527385a175a1a471a371a051a621) = box27686_30_gram3049_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x81b6b1a661a5867587a3ba93b193ba83a67385739143a372a27132717621a321632153214321a9402130321042a732a721a7b3a6637587a3a273527385a175a1a471a371a051a621 box27686_30_gram3049_run0_eq (box27686_30_gram3049_run32_eq)

def box27686_30_gram3049 : Tree 12 := .close 36 0x81b6b1a661a5867587a3ba93b193ba83a67385739143a372a27132717621a321632153214321a9402130321042a732a721a7b3a6637587a3a273527385a175a1a471a371a051a621
private theorem box27686_30_gram3049_checked : box27686_30_gram3049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3047_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3049_run (by decide +kernel)

def box27686_30_gram3047 : Tree 12 := .split 37 0x61a5a6717621632161a5a671762161a5a671762161a5a62161a5a621213021a7a2736472a3726152a271527142714231503140313270213032a7a2736372a072a3715371437170313270 1 10 (147763657034532) box27686_30_gram3048 box27686_30_gram3049
private theorem box27686_30_gram3047_checked : box27686_30_gram3047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3041_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3047_run box27686_30_gram3047_left_eq box27686_30_gram3047_right_eq box27686_30_gram3048_checked box27686_30_gram3049_checked

def box27686_30_gram3041 : Tree 12 := .split 2 0x75a17031 3 7 (86332350202833) box27686_30_gram3042 box27686_30_gram3047
private theorem box27686_30_gram3041_checked : box27686_30_gram3041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3033_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3041_run box27686_30_gram3041_left_eq box27686_30_gram3041_right_eq box27686_30_gram3042_checked box27686_30_gram3047_checked

def box27686_30_gram3033 : Tree 12 := .split 2 0x507375a1 1 7 (-62734214503372) box27686_30_gram3034 box27686_30_gram3041
theorem box27686_30_gram3033_checked : box27686_30_gram3033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3032_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3033_run box27686_30_gram3033_left_eq box27686_30_gram3033_right_eq box27686_30_gram3034_checked box27686_30_gram3041_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
