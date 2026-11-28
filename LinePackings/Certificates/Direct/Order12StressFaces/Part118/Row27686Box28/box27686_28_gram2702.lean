module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram2702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2678_right.bind (run row27686Orientation.signs 4 0x92303270a3717031))).map Grid.toRows)
private def box27686_28_gram2702_run0 : Option (Grid 12) := box27686_28_gram2702_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2702_run0_eq : (box27686_28_gram2678_right.bind (run row27686Orientation.signs 4 0x92303270a3717031)) = box27686_28_gram2702_run0 := by decide +kernel

private theorem box27686_28_gram2702_run : box27686_28_gram2678_right.bind (run row27686Orientation.signs 4 0x92303270a3717031) = box27686_28_gram2702_run0 :=
  box27686_28_gram2702_run0_eq

private def box27686_28_gram2702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2702_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram2702_left : Option (Grid 12) := box27686_28_gram2702_leftRows.map Grid.ofRows
private theorem box27686_28_gram2702_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2702_run0 0 0 1 10 (152780222060810) false = box27686_28_gram2702_left := by decide +kernel

private def box27686_28_gram2702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2702_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram2702_right : Option (Grid 12) := box27686_28_gram2702_rightRows.map Grid.ofRows
private theorem box27686_28_gram2702_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2702_run0 0 0 1 10 (152780222060810) true = box27686_28_gram2702_right := by decide +kernel

private def box27686_28_gram2703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2702_left.bind (run row27686Orientation.signs 2 0x43a7a471))).map Grid.toRows)
private def box27686_28_gram2703_run0 : Option (Grid 12) := box27686_28_gram2703_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2703_run0_eq : (box27686_28_gram2702_left.bind (run row27686Orientation.signs 2 0x43a7a471)) = box27686_28_gram2703_run0 := by decide +kernel

private theorem box27686_28_gram2703_run : box27686_28_gram2702_left.bind (run row27686Orientation.signs 2 0x43a7a471) = box27686_28_gram2703_run0 :=
  box27686_28_gram2703_run0_eq

private def box27686_28_gram2703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2703_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2703_left : Option (Grid 12) := box27686_28_gram2703_leftRows.map Grid.ofRows
private theorem box27686_28_gram2703_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2703_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2703_left := by decide +kernel

private def box27686_28_gram2703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2703_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2703_right : Option (Grid 12) := box27686_28_gram2703_rightRows.map Grid.ofRows
private theorem box27686_28_gram2703_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2703_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2703_right := by decide +kernel

private def box27686_28_gram2704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2703_left.bind (run row27686Orientation.signs 7 0x7051507375a1a471327197317031))).map Grid.toRows)
private def box27686_28_gram2704_run0 : Option (Grid 12) := box27686_28_gram2704_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2704_run0_eq : (box27686_28_gram2703_left.bind (run row27686Orientation.signs 7 0x7051507375a1a471327197317031)) = box27686_28_gram2704_run0 := by decide +kernel

private theorem box27686_28_gram2704_run : box27686_28_gram2703_left.bind (run row27686Orientation.signs 7 0x7051507375a1a471327197317031) = box27686_28_gram2704_run0 :=
  box27686_28_gram2704_run0_eq

private def box27686_28_gram2704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2704_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram2704_left : Option (Grid 12) := box27686_28_gram2704_leftRows.map Grid.ofRows
private theorem box27686_28_gram2704_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2704_run0 0 0 3 7 (85645644171039) false = box27686_28_gram2704_left := by decide +kernel

private def box27686_28_gram2704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2704_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram2704_right : Option (Grid 12) := box27686_28_gram2704_rightRows.map Grid.ofRows
private theorem box27686_28_gram2704_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2704_run0 0 0 3 7 (85645644171039) true = box27686_28_gram2704_right := by decide +kernel

private def box27686_28_gram2705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2704_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a67161a5a621762161a5a62161a5a62161a5a62197402130a273765391439043615240313270213043a732a787a3a27352736372a371537170313270))).map Grid.toRows)
private def box27686_28_gram2705_run0 : Option (Grid 12) := box27686_28_gram2705_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2705_run0_eq : (box27686_28_gram2704_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a67161a5a621762161a5a62161a5a62161a5a62197402130a273765391439043615240313270213043a732a787a3a27352736372a371537170313270)) = box27686_28_gram2705_run0 := by decide +kernel

private def box27686_28_gram2705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2705_run0.bind (run row27686Orientation.signs 5 0x61a5a671762161a5a671))).map Grid.toRows)
private def box27686_28_gram2705_run32 : Option (Grid 12) := box27686_28_gram2705_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2705_run32_eq : (box27686_28_gram2705_run0.bind (run row27686Orientation.signs 5 0x61a5a671762161a5a671)) = box27686_28_gram2705_run32 := by decide +kernel

private theorem box27686_28_gram2705_run : box27686_28_gram2704_left.bind (run row27686Orientation.signs 37 0x61a5a671762161a5a671762161a5a67161a5a621762161a5a62161a5a62161a5a62197402130a273765391439043615240313270213043a732a787a3a27352736372a371537170313270) = box27686_28_gram2705_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a671762161a5a671762161a5a67161a5a621762161a5a62161a5a62161a5a62197402130a273765391439043615240313270213043a732a787a3a27352736372a371537170313270 box27686_28_gram2705_run0_eq (box27686_28_gram2705_run32_eq)

private def box27686_28_gram2705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2705_run32 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2705_left : Option (Grid 12) := box27686_28_gram2705_leftRows.map Grid.ofRows
private theorem box27686_28_gram2705_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2705_run32 0 0 1 10 (147143773887987) false = box27686_28_gram2705_left := by decide +kernel

private def box27686_28_gram2705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2705_run32 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2705_right : Option (Grid 12) := box27686_28_gram2705_rightRows.map Grid.ofRows
private theorem box27686_28_gram2705_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2705_run32 0 0 1 10 (147143773887987) true = box27686_28_gram2705_right := by decide +kernel

private def box27686_28_gram2706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2705_left.bind (run row27686Orientation.signs 32 0x21a7a283a273a382826121a086b996b898b661a58193a6719671a051974150318621762132709840974086b961a581938273807391439043a67196715371705140317621984084a743a761a587a3a273807375a1a671a471a3717621))).map Grid.toRows)
private def box27686_28_gram2706_run0 : Option (Grid 12) := box27686_28_gram2706_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2706_run0_eq : (box27686_28_gram2705_left.bind (run row27686Orientation.signs 32 0x21a7a283a273a382826121a086b996b898b661a58193a6719671a051974150318621762132709840974086b961a581938273807391439043a67196715371705140317621984084a743a761a587a3a273807375a1a671a471a3717621)) = box27686_28_gram2706_run0 := by decide +kernel

private def box27686_28_gram2706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2706_run0.bind (run row27686Orientation.signs 14 0x21a7a283a273a382826121a086b996b898b661a58193a6719671a051))).map Grid.toRows)
private def box27686_28_gram2706_run32 : Option (Grid 12) := box27686_28_gram2706_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2706_run32_eq : (box27686_28_gram2706_run0.bind (run row27686Orientation.signs 14 0x21a7a283a273a382826121a086b996b898b661a58193a6719671a051)) = box27686_28_gram2706_run32 := by decide +kernel

private theorem box27686_28_gram2706_run : box27686_28_gram2705_left.bind (run row27686Orientation.signs 46 0x21a7a283a273a382826121a086b996b898b661a58193a6719671a051974150318621762132709840974086b961a581938273807391439043a67196715371705140317621984084a743a761a587a3a273807375a1a671a471a3717621) = box27686_28_gram2706_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x21a7a283a273a382826121a086b996b898b661a58193a6719671a051974150318621762132709840974086b961a581938273807391439043a67196715371705140317621984084a743a761a587a3a273807375a1a671a471a3717621 box27686_28_gram2706_run0_eq (box27686_28_gram2706_run32_eq)

def box27686_28_gram2706 : Tree 12 := .close 46 0x21a7a283a273a382826121a086b996b898b661a58193a6719671a051974150318621762132709840974086b961a581938273807391439043a67196715371705140317621984084a743a761a587a3a273807375a1a671a471a3717621
private theorem box27686_28_gram2706_checked : box27686_28_gram2706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2705_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2706_run (by decide +kernel)

private def box27686_28_gram2707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2705_right.bind (run row27686Orientation.signs 32 0x409884a798b6807396718761862176219840213086b996b884a732a798b661a587a38193827387a1a6719671a3518621762132709840974086b961a581938273807391439043a671967153717051403176219840213084a743a732a761a587a3807387a175a1a671a471a371))).map Grid.toRows)
private def box27686_28_gram2707_run0 : Option (Grid 12) := box27686_28_gram2707_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2707_run0_eq : (box27686_28_gram2705_right.bind (run row27686Orientation.signs 32 0x409884a798b6807396718761862176219840213086b996b884a732a798b661a587a38193827387a1a6719671a3518621762132709840974086b961a581938273807391439043a671967153717051403176219840213084a743a732a761a587a3807387a175a1a671a471a371)) = box27686_28_gram2707_run0 := by decide +kernel

private def box27686_28_gram2707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2707_run0.bind (run row27686Orientation.signs 22 0x409884a798b6807396718761862176219840213086b996b884a732a798b661a587a38193827387a1a6719671))).map Grid.toRows)
private def box27686_28_gram2707_run32 : Option (Grid 12) := box27686_28_gram2707_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2707_run32_eq : (box27686_28_gram2707_run0.bind (run row27686Orientation.signs 22 0x409884a798b6807396718761862176219840213086b996b884a732a798b661a587a38193827387a1a6719671)) = box27686_28_gram2707_run32 := by decide +kernel

private theorem box27686_28_gram2707_run : box27686_28_gram2705_right.bind (run row27686Orientation.signs 54 0x409884a798b6807396718761862176219840213086b996b884a732a798b661a587a38193827387a1a6719671a3518621762132709840974086b961a581938273807391439043a671967153717051403176219840213084a743a732a761a587a3807387a175a1a671a471a371) = box27686_28_gram2707_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409884a798b6807396718761862176219840213086b996b884a732a798b661a587a38193827387a1a6719671a3518621762132709840974086b961a581938273807391439043a671967153717051403176219840213084a743a732a761a587a3807387a175a1a671a471a371 box27686_28_gram2707_run0_eq (box27686_28_gram2707_run32_eq)

def box27686_28_gram2707 : Tree 12 := .close 54 0x409884a798b6807396718761862176219840213086b996b884a732a798b661a587a38193827387a1a6719671a3518621762132709840974086b961a581938273807391439043a671967153717051403176219840213084a743a732a761a587a3807387a175a1a671a471a371
private theorem box27686_28_gram2707_checked : box27686_28_gram2707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2705_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2707_run (by decide +kernel)

def box27686_28_gram2705 : Tree 12 := .split 37 0x61a5a671762161a5a671762161a5a67161a5a621762161a5a62161a5a62161a5a62197402130a273765391439043615240313270213043a732a787a3a27352736372a371537170313270 1 10 (147143773887987) box27686_28_gram2706 box27686_28_gram2707
private theorem box27686_28_gram2705_checked : box27686_28_gram2705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2704_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2705_run box27686_28_gram2705_left_eq box27686_28_gram2705_right_eq box27686_28_gram2706_checked box27686_28_gram2707_checked

private def box27686_28_gram2708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2704_right.bind (run row27686Orientation.signs 32 0x86b998b681939671862186b998b661a58193862186b998b68193a67196718621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a58193a6719671762161a5a671762161a5a621a940984097406175a27382738073914340317621213084a743a732a761a587a3a65376536352a451a351a05154315031327043a732a7a27352736372a371537132717051753170313270))).map Grid.toRows)
private def box27686_28_gram2708_run0 : Option (Grid 12) := box27686_28_gram2708_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2708_run0_eq : (box27686_28_gram2704_right.bind (run row27686Orientation.signs 32 0x86b998b681939671862186b998b661a58193862186b998b68193a67196718621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a58193a6719671762161a5a671762161a5a621a940984097406175a27382738073914340317621213084a743a732a761a587a3a65376536352a451a351a05154315031327043a732a7a27352736372a371537132717051753170313270)) = box27686_28_gram2708_run0 := by decide +kernel

private def box27686_28_gram2708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2708_run0.bind (run row27686Orientation.signs 32 0x86b998b681939671862186b998b661a58193862186b998b68193a67196718621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a58193a6719671762161a5a671762161a5a621a940984097406175a273))).map Grid.toRows)
private def box27686_28_gram2708_run32 : Option (Grid 12) := box27686_28_gram2708_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2708_run32_eq : (box27686_28_gram2708_run0.bind (run row27686Orientation.signs 32 0x86b998b681939671862186b998b661a58193862186b998b68193a67196718621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a58193a6719671762161a5a671762161a5a621a940984097406175a273)) = box27686_28_gram2708_run32 := by decide +kernel

private def box27686_28_gram2708_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2708_run32.bind (run row27686Orientation.signs 16 0x86b998b681939671862186b998b661a58193862186b998b68193a67196718621))).map Grid.toRows)
private def box27686_28_gram2708_run64 : Option (Grid 12) := box27686_28_gram2708_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2708_run64_eq : (box27686_28_gram2708_run32.bind (run row27686Orientation.signs 16 0x86b998b681939671862186b998b661a58193862186b998b68193a67196718621)) = box27686_28_gram2708_run64 := by decide +kernel

private theorem box27686_28_gram2708_run : box27686_28_gram2704_right.bind (run row27686Orientation.signs 80 0x86b998b681939671862186b998b661a58193862186b998b68193a67196718621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a58193a6719671762161a5a671762161a5a621a940984097406175a27382738073914340317621213084a743a732a761a587a3a65376536352a451a351a05154315031327043a732a7a27352736372a371537132717051753170313270) = box27686_28_gram2708_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x86b998b681939671862186b998b661a58193862186b998b68193a67196718621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a58193a6719671762161a5a671762161a5a621a940984097406175a27382738073914340317621213084a743a732a761a587a3a65376536352a451a351a05154315031327043a732a7a27352736372a371537132717051753170313270 box27686_28_gram2708_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x86b998b681939671862186b998b661a58193862186b998b68193a67196718621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a58193a6719671762161a5a671762161a5a621a940984097406175a273 box27686_28_gram2708_run32_eq (box27686_28_gram2708_run64_eq))

private def box27686_28_gram2708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2708_run64 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2708_left : Option (Grid 12) := box27686_28_gram2708_leftRows.map Grid.ofRows
private theorem box27686_28_gram2708_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2708_run64 0 0 1 10 (147143773887987) false = box27686_28_gram2708_left := by decide +kernel

private def box27686_28_gram2708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2708_run64 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2708_right : Option (Grid 12) := box27686_28_gram2708_rightRows.map Grid.ofRows
private theorem box27686_28_gram2708_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2708_run64 0 0 1 10 (147143773887987) true = box27686_28_gram2708_right := by decide +kernel

private def box27686_28_gram2709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2708_left.bind (run row27686Orientation.signs 32 0x409884a798b687a39843904380a2967187618261a35140318621762184a082a098409740213086b996b884a743a798b661a58193a273807391439043a671967153718761a4517051543140318621762182a032a09840213086b984a743a732a798b661a587a384938193a273807375a1a671a471a3718761a351a0518621))).map Grid.toRows)
private def box27686_28_gram2709_run0 : Option (Grid 12) := box27686_28_gram2709_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2709_run0_eq : (box27686_28_gram2708_left.bind (run row27686Orientation.signs 32 0x409884a798b687a39843904380a2967187618261a35140318621762184a082a098409740213086b996b884a743a798b661a58193a273807391439043a671967153718761a4517051543140318621762182a032a09840213086b984a743a732a798b661a587a384938193a273807375a1a671a471a3718761a351a0518621)) = box27686_28_gram2709_run0 := by decide +kernel

private def box27686_28_gram2709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2709_run0.bind (run row27686Orientation.signs 31 0x409884a798b687a39843904380a2967187618261a35140318621762184a082a098409740213086b996b884a743a798b661a58193a273807391439043a671))).map Grid.toRows)
private def box27686_28_gram2709_run32 : Option (Grid 12) := box27686_28_gram2709_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2709_run32_eq : (box27686_28_gram2709_run0.bind (run row27686Orientation.signs 31 0x409884a798b687a39843904380a2967187618261a35140318621762184a082a098409740213086b996b884a743a798b661a58193a273807391439043a671)) = box27686_28_gram2709_run32 := by decide +kernel

private theorem box27686_28_gram2709_run : box27686_28_gram2708_left.bind (run row27686Orientation.signs 63 0x409884a798b687a39843904380a2967187618261a35140318621762184a082a098409740213086b996b884a743a798b661a58193a273807391439043a671967153718761a4517051543140318621762182a032a09840213086b984a743a732a798b661a587a384938193a273807375a1a671a471a3718761a351a0518621) = box27686_28_gram2709_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x409884a798b687a39843904380a2967187618261a35140318621762184a082a098409740213086b996b884a743a798b661a58193a273807391439043a671967153718761a4517051543140318621762182a032a09840213086b984a743a732a798b661a587a384938193a273807375a1a671a471a3718761a351a0518621 box27686_28_gram2709_run0_eq (box27686_28_gram2709_run32_eq)

def box27686_28_gram2709 : Tree 12 := .close 63 0x409884a798b687a39843904380a2967187618261a35140318621762184a082a098409740213086b996b884a743a798b661a58193a273807391439043a671967153718761a4517051543140318621762182a032a09840213086b984a743a732a798b661a587a384938193a273807375a1a671a471a3718761a351a0518621
private theorem box27686_28_gram2709_checked : box27686_28_gram2709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2708_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2709_run (by decide +kernel)

private def box27686_28_gram2710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2708_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b765b593b19381939143b792b162a67195718621762198409740213086b9b7a884a798b6b3a6b29661a56375827380739043ba92a6719671a27192314031a62186217621632132a0a940213043a732a7b29661a587a392a390a3a273a451a351a051))).map Grid.toRows)
private def box27686_28_gram2710_run0 : Option (Grid 12) := box27686_28_gram2710_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2710_run0_eq : (box27686_28_gram2708_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b765b593b19381939143b792b162a67195718621762198409740213086b9b7a884a798b6b3a6b29661a56375827380739043ba92a6719671a27192314031a62186217621632132a0a940213043a732a7b29661a587a392a390a3a273a451a351a051)) = box27686_28_gram2710_run0 := by decide +kernel

private def box27686_28_gram2710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2710_run0.bind (run row27686Orientation.signs 20 0x81b6b17661a5b765b593b19381939143b792b162a67195718621762198409740213086b9b7a884a7))).map Grid.toRows)
private def box27686_28_gram2710_run32 : Option (Grid 12) := box27686_28_gram2710_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2710_run32_eq : (box27686_28_gram2710_run0.bind (run row27686Orientation.signs 20 0x81b6b17661a5b765b593b19381939143b792b162a67195718621762198409740213086b9b7a884a7)) = box27686_28_gram2710_run32 := by decide +kernel

private theorem box27686_28_gram2710_run : box27686_28_gram2708_right.bind (run row27686Orientation.signs 52 0x81b6b17661a5b765b593b19381939143b792b162a67195718621762198409740213086b9b7a884a798b6b3a6b29661a56375827380739043ba92a6719671a27192314031a62186217621632132a0a940213043a732a7b29661a587a392a390a3a273a451a351a051) = box27686_28_gram2710_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x81b6b17661a5b765b593b19381939143b792b162a67195718621762198409740213086b9b7a884a798b6b3a6b29661a56375827380739043ba92a6719671a27192314031a62186217621632132a0a940213043a732a7b29661a587a392a390a3a273a451a351a051 box27686_28_gram2710_run0_eq (box27686_28_gram2710_run32_eq)

def box27686_28_gram2710 : Tree 12 := .close 52 0x81b6b17661a5b765b593b19381939143b792b162a67195718621762198409740213086b9b7a884a798b6b3a6b29661a56375827380739043ba92a6719671a27192314031a62186217621632132a0a940213043a732a7b29661a587a392a390a3a273a451a351a051
private theorem box27686_28_gram2710_checked : box27686_28_gram2710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2708_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2710_run (by decide +kernel)

def box27686_28_gram2708 : Tree 12 := .split 80 0x86b998b681939671862186b998b661a58193862186b998b68193a67196718621762186b998b661a58193a67196718621762186b998b661a5a67196718621762186b961a58193a6719671762161a5a671762161a5a621a940984097406175a27382738073914340317621213084a743a732a761a587a3a65376536352a451a351a05154315031327043a732a7a27352736372a371537132717051753170313270 1 10 (147143773887987) box27686_28_gram2709 box27686_28_gram2710
private theorem box27686_28_gram2708_checked : box27686_28_gram2708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2704_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2708_run box27686_28_gram2708_left_eq box27686_28_gram2708_right_eq box27686_28_gram2709_checked box27686_28_gram2710_checked

def box27686_28_gram2704 : Tree 12 := .split 7 0x7051507375a1a471327197317031 3 7 (85645644171039) box27686_28_gram2705 box27686_28_gram2708
private theorem box27686_28_gram2704_checked : box27686_28_gram2704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2703_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2704_run box27686_28_gram2704_left_eq box27686_28_gram2704_right_eq box27686_28_gram2705_checked box27686_28_gram2708_checked

private theorem box27686_28_gram2711_run : box27686_28_gram2703_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2703_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2703_right

private def box27686_28_gram2711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2703_right 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram2711_left : Option (Grid 12) := box27686_28_gram2711_leftRows.map Grid.ofRows
private theorem box27686_28_gram2711_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2703_right 0 0 3 7 (85645644171039) false = box27686_28_gram2711_left := by decide +kernel

private def box27686_28_gram2711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2703_right 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram2711_right : Option (Grid 12) := box27686_28_gram2711_rightRows.map Grid.ofRows
private theorem box27686_28_gram2711_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2703_right 0 0 3 7 (85645644171039) true = box27686_28_gram2711_right := by decide +kernel

private def box27686_28_gram2712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2711_left.bind (run row27686Orientation.signs 30 0x61a5a671762161a5a67161a5a671762161a5a62161a5a62161a5a6219740213021a761a5a27397314031327032a787a3a27391436372a37143717031))).map Grid.toRows)
private def box27686_28_gram2712_run0 : Option (Grid 12) := box27686_28_gram2712_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2712_run0_eq : (box27686_28_gram2711_left.bind (run row27686Orientation.signs 30 0x61a5a671762161a5a67161a5a671762161a5a62161a5a62161a5a6219740213021a761a5a27397314031327032a787a3a27391436372a37143717031)) = box27686_28_gram2712_run0 := by decide +kernel

private theorem box27686_28_gram2712_run : box27686_28_gram2711_left.bind (run row27686Orientation.signs 30 0x61a5a671762161a5a67161a5a671762161a5a62161a5a62161a5a6219740213021a761a5a27397314031327032a787a3a27391436372a37143717031) = box27686_28_gram2712_run0 :=
  box27686_28_gram2712_run0_eq

private def box27686_28_gram2712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2712_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2712_left : Option (Grid 12) := box27686_28_gram2712_leftRows.map Grid.ofRows
private theorem box27686_28_gram2712_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2712_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2712_left := by decide +kernel

private def box27686_28_gram2712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2712_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2712_right : Option (Grid 12) := box27686_28_gram2712_rightRows.map Grid.ofRows
private theorem box27686_28_gram2712_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2712_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2712_right := by decide +kernel

private def box27686_28_gram2713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2712_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a6719671973186219840974086b998b661a58673827380739143904382a1a6719671637140317621984084a743a721a761a587a3a273807387a1a671a471a371))).map Grid.toRows)
private def box27686_28_gram2713_run0 : Option (Grid 12) := box27686_28_gram2713_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2713_run0_eq : (box27686_28_gram2712_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a6719671973186219840974086b998b661a58673827380739143904382a1a6719671637140317621984084a743a721a761a587a3a273807387a1a671a471a371)) = box27686_28_gram2713_run0 := by decide +kernel

private def box27686_28_gram2713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2713_run0.bind (run row27686Orientation.signs 9 0xa283a273a382826186b996b898b661a58193))).map Grid.toRows)
private def box27686_28_gram2713_run32 : Option (Grid 12) := box27686_28_gram2713_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2713_run32_eq : (box27686_28_gram2713_run0.bind (run row27686Orientation.signs 9 0xa283a273a382826186b996b898b661a58193)) = box27686_28_gram2713_run32 := by decide +kernel

private theorem box27686_28_gram2713_run : box27686_28_gram2712_left.bind (run row27686Orientation.signs 41 0xa283a273a382826186b996b898b661a58193a6719671973186219840974086b998b661a58673827380739143904382a1a6719671637140317621984084a743a721a761a587a3a273807387a1a671a471a371) = box27686_28_gram2713_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa283a273a382826186b996b898b661a58193a6719671973186219840974086b998b661a58673827380739143904382a1a6719671637140317621984084a743a721a761a587a3a273807387a1a671a471a371 box27686_28_gram2713_run0_eq (box27686_28_gram2713_run32_eq)

def box27686_28_gram2713 : Tree 12 := .close 41 0xa283a273a382826186b996b898b661a58193a6719671973186219840974086b998b661a58673827380739143904382a1a6719671637140317621984084a743a721a761a587a3a273807387a1a671a471a371
private theorem box27686_28_gram2713_checked : box27686_28_gram2713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2712_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2713_run (by decide +kernel)

private def box27686_28_gram2714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2712_right.bind (run row27686Orientation.signs 14 0xa372a3212130321021a7a273a37232712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_28_gram2714_run0 : Option (Grid 12) := box27686_28_gram2714_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2714_run0_eq : (box27686_28_gram2712_right.bind (run row27686Orientation.signs 14 0xa372a3212130321021a7a273a37232712130321032a721a7a273a371)) = box27686_28_gram2714_run0 := by decide +kernel

private theorem box27686_28_gram2714_run : box27686_28_gram2712_right.bind (run row27686Orientation.signs 14 0xa372a3212130321021a7a273a37232712130321032a721a7a273a371) = box27686_28_gram2714_run0 :=
  box27686_28_gram2714_run0_eq

def box27686_28_gram2714 : Tree 12 := .close 14 0xa372a3212130321021a7a273a37232712130321032a721a7a273a371
private theorem box27686_28_gram2714_checked : box27686_28_gram2714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2712_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2714_run (by decide +kernel)

def box27686_28_gram2712 : Tree 12 := .split 30 0x61a5a671762161a5a67161a5a671762161a5a62161a5a62161a5a6219740213021a761a5a27397314031327032a787a3a27391436372a37143717031 1 10 (147143773887987) box27686_28_gram2713 box27686_28_gram2714
private theorem box27686_28_gram2712_checked : box27686_28_gram2712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2711_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2712_run box27686_28_gram2712_left_eq box27686_28_gram2712_right_eq box27686_28_gram2713_checked box27686_28_gram2714_checked

private def box27686_28_gram2715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2711_right.bind (run row27686Orientation.signs 32 0x21a761a5a273a372a67132717621213021a761a5a273a372a67132717621213061a5a273a372a671762161a53271a62161a5a621213021a761a5a273a37242313270213032a7a2736372a371437197317031))).map Grid.toRows)
private def box27686_28_gram2715_run0 : Option (Grid 12) := box27686_28_gram2715_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2715_run0_eq : (box27686_28_gram2711_right.bind (run row27686Orientation.signs 32 0x21a761a5a273a372a67132717621213021a761a5a273a372a67132717621213061a5a273a372a671762161a53271a62161a5a621213021a761a5a273a37242313270213032a7a2736372a371437197317031)) = box27686_28_gram2715_run0 := by decide +kernel

private def box27686_28_gram2715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2715_run0.bind (run row27686Orientation.signs 9 0x21a761a5a273a372a67132717621213021a7))).map Grid.toRows)
private def box27686_28_gram2715_run32 : Option (Grid 12) := box27686_28_gram2715_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2715_run32_eq : (box27686_28_gram2715_run0.bind (run row27686Orientation.signs 9 0x21a761a5a273a372a67132717621213021a7)) = box27686_28_gram2715_run32 := by decide +kernel

private theorem box27686_28_gram2715_run : box27686_28_gram2711_right.bind (run row27686Orientation.signs 41 0x21a761a5a273a372a67132717621213021a761a5a273a372a67132717621213061a5a273a372a671762161a53271a62161a5a621213021a761a5a273a37242313270213032a7a2736372a371437197317031) = box27686_28_gram2715_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x21a761a5a273a372a67132717621213021a761a5a273a372a67132717621213061a5a273a372a671762161a53271a62161a5a621213021a761a5a273a37242313270213032a7a2736372a371437197317031 box27686_28_gram2715_run0_eq (box27686_28_gram2715_run32_eq)

private def box27686_28_gram2715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2715_run32 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2715_left : Option (Grid 12) := box27686_28_gram2715_leftRows.map Grid.ofRows
private theorem box27686_28_gram2715_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2715_run32 0 0 1 10 (147143773887987) false = box27686_28_gram2715_left := by decide +kernel

private def box27686_28_gram2715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2715_run32 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2715_right : Option (Grid 12) := box27686_28_gram2715_rightRows.map Grid.ofRows
private theorem box27686_28_gram2715_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2715_run32 0 0 1 10 (147143773887987) true = box27686_28_gram2715_right := by decide +kernel

private def box27686_28_gram2716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2715_left.bind (run row27686Orientation.signs 15 0x81b6b176b193b78386739143b162b3a661a587a3a671a3716371a6216321))).map Grid.toRows)
private def box27686_28_gram2716_run0 : Option (Grid 12) := box27686_28_gram2716_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2716_run0_eq : (box27686_28_gram2715_left.bind (run row27686Orientation.signs 15 0x81b6b176b193b78386739143b162b3a661a587a3a671a3716371a6216321)) = box27686_28_gram2716_run0 := by decide +kernel

private theorem box27686_28_gram2716_run : box27686_28_gram2715_left.bind (run row27686Orientation.signs 15 0x81b6b176b193b78386739143b162b3a661a587a3a671a3716371a6216321) = box27686_28_gram2716_run0 :=
  box27686_28_gram2716_run0_eq

def box27686_28_gram2716 : Tree 12 := .close 15 0x81b6b176b193b78386739143b162b3a661a587a3a671a3716371a6216321
private theorem box27686_28_gram2716_checked : box27686_28_gram2716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2715_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2716_run (by decide +kernel)

private def box27686_28_gram2717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2715_right.bind (run row27686Orientation.signs 32 0xba86ba6586a3b593a67386739543a37243725471a27154314231a6217621a3216321532143212130321042a732a721a7b3a6957661a56375a2735273a37275a1a6719671a471a37142713271a621762163212130))).map Grid.toRows)
private def box27686_28_gram2717_run0 : Option (Grid 12) := box27686_28_gram2717_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2717_run0_eq : (box27686_28_gram2715_right.bind (run row27686Orientation.signs 32 0xba86ba6586a3b593a67386739543a37243725471a27154314231a6217621a3216321532143212130321042a732a721a7b3a6957661a56375a2735273a37275a1a6719671a471a37142713271a621762163212130)) = box27686_28_gram2717_run0 := by decide +kernel

private def box27686_28_gram2717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2717_run0.bind (run row27686Orientation.signs 10 0xba86ba6586a3b593a67386739543a37243725471))).map Grid.toRows)
private def box27686_28_gram2717_run32 : Option (Grid 12) := box27686_28_gram2717_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2717_run32_eq : (box27686_28_gram2717_run0.bind (run row27686Orientation.signs 10 0xba86ba6586a3b593a67386739543a37243725471)) = box27686_28_gram2717_run32 := by decide +kernel

private theorem box27686_28_gram2717_run : box27686_28_gram2715_right.bind (run row27686Orientation.signs 42 0xba86ba6586a3b593a67386739543a37243725471a27154314231a6217621a3216321532143212130321042a732a721a7b3a6957661a56375a2735273a37275a1a6719671a471a37142713271a621762163212130) = box27686_28_gram2717_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xba86ba6586a3b593a67386739543a37243725471a27154314231a6217621a3216321532143212130321042a732a721a7b3a6957661a56375a2735273a37275a1a6719671a471a37142713271a621762163212130 box27686_28_gram2717_run0_eq (box27686_28_gram2717_run32_eq)

def box27686_28_gram2717 : Tree 12 := .close 42 0xba86ba6586a3b593a67386739543a37243725471a27154314231a6217621a3216321532143212130321042a732a721a7b3a6957661a56375a2735273a37275a1a6719671a471a37142713271a621762163212130
private theorem box27686_28_gram2717_checked : box27686_28_gram2717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2715_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2717_run (by decide +kernel)

def box27686_28_gram2715 : Tree 12 := .split 41 0x21a761a5a273a372a67132717621213021a761a5a273a372a67132717621213061a5a273a372a671762161a53271a62161a5a621213021a761a5a273a37242313270213032a7a2736372a371437197317031 1 10 (147143773887987) box27686_28_gram2716 box27686_28_gram2717
private theorem box27686_28_gram2715_checked : box27686_28_gram2715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2711_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2715_run box27686_28_gram2715_left_eq box27686_28_gram2715_right_eq box27686_28_gram2716_checked box27686_28_gram2717_checked

def box27686_28_gram2711 : Tree 12 := .split 0 0x0 3 7 (85645644171039) box27686_28_gram2712 box27686_28_gram2715
private theorem box27686_28_gram2711_checked : box27686_28_gram2711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2703_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2711_run box27686_28_gram2711_left_eq box27686_28_gram2711_right_eq box27686_28_gram2712_checked box27686_28_gram2715_checked

def box27686_28_gram2703 : Tree 12 := .split 2 0x43a7a471 1 7 (-62104447762052) box27686_28_gram2704 box27686_28_gram2711
private theorem box27686_28_gram2703_checked : box27686_28_gram2703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2702_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2703_run box27686_28_gram2703_left_eq box27686_28_gram2703_right_eq box27686_28_gram2704_checked box27686_28_gram2711_checked

private def box27686_28_gram2718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2702_right.bind (run row27686Orientation.signs 10 0xa273327032a7a273a351a05153717051507375a1))).map Grid.toRows)
private def box27686_28_gram2718_run0 : Option (Grid 12) := box27686_28_gram2718_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2718_run0_eq : (box27686_28_gram2702_right.bind (run row27686Orientation.signs 10 0xa273327032a7a273a351a05153717051507375a1)) = box27686_28_gram2718_run0 := by decide +kernel

private theorem box27686_28_gram2718_run : box27686_28_gram2702_right.bind (run row27686Orientation.signs 10 0xa273327032a7a273a351a05153717051507375a1) = box27686_28_gram2718_run0 :=
  box27686_28_gram2718_run0_eq

private def box27686_28_gram2718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2718_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2718_left : Option (Grid 12) := box27686_28_gram2718_leftRows.map Grid.ofRows
private theorem box27686_28_gram2718_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2718_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2718_left := by decide +kernel

private def box27686_28_gram2718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2718_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2718_right : Option (Grid 12) := box27686_28_gram2718_rightRows.map Grid.ofRows
private theorem box27686_28_gram2718_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2718_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2718_right := by decide +kernel

private def box27686_28_gram2719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2718_left.bind (run row27686Orientation.signs 32 0x61a5a671762132a0213061a5a27370a2a671762132a0213061a5a273a67161a5a621762132a06175a2737621213032a761a5a65376536352a351a05150313270527363725371705150314031327032a7a67575a1a471a371437170517031))).map Grid.toRows)
private def box27686_28_gram2719_run0 : Option (Grid 12) := box27686_28_gram2719_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2719_run0_eq : (box27686_28_gram2718_left.bind (run row27686Orientation.signs 32 0x61a5a671762132a0213061a5a27370a2a671762132a0213061a5a273a67161a5a621762132a06175a2737621213032a761a5a65376536352a351a05150313270527363725371705150314031327032a7a67575a1a471a371437170517031)) = box27686_28_gram2719_run0 := by decide +kernel

private def box27686_28_gram2719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2719_run0.bind (run row27686Orientation.signs 15 0x61a5a671762132a0213061a5a27370a2a671762132a0213061a5a273a671))).map Grid.toRows)
private def box27686_28_gram2719_run32 : Option (Grid 12) := box27686_28_gram2719_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2719_run32_eq : (box27686_28_gram2719_run0.bind (run row27686Orientation.signs 15 0x61a5a671762132a0213061a5a27370a2a671762132a0213061a5a273a671)) = box27686_28_gram2719_run32 := by decide +kernel

private theorem box27686_28_gram2719_run : box27686_28_gram2718_left.bind (run row27686Orientation.signs 47 0x61a5a671762132a0213061a5a27370a2a671762132a0213061a5a273a67161a5a621762132a06175a2737621213032a761a5a65376536352a351a05150313270527363725371705150314031327032a7a67575a1a471a371437170517031) = box27686_28_gram2719_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a5a671762132a0213061a5a27370a2a671762132a0213061a5a273a67161a5a621762132a06175a2737621213032a761a5a65376536352a351a05150313270527363725371705150314031327032a7a67575a1a471a371437170517031 box27686_28_gram2719_run0_eq (box27686_28_gram2719_run32_eq)

private def box27686_28_gram2719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2719_run32 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram2719_left : Option (Grid 12) := box27686_28_gram2719_leftRows.map Grid.ofRows
private theorem box27686_28_gram2719_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2719_run32 0 0 3 7 (85645644171039) false = box27686_28_gram2719_left := by decide +kernel

private def box27686_28_gram2719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2719_run32 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram2719_right : Option (Grid 12) := box27686_28_gram2719_rightRows.map Grid.ofRows
private theorem box27686_28_gram2719_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2719_run32 0 0 3 7 (85645644171039) true = box27686_28_gram2719_right := by decide +kernel

private def box27686_28_gram2720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2719_left.bind (run row27686Orientation.signs 32 0x81b6b176b193b3a2b761b2618621b7a8ba93b193a2738273a940b3a661a5637587a39143a671a3514031a62176216321213043a761a5b162a671537176213270))).map Grid.toRows)
private def box27686_28_gram2720_run0 : Option (Grid 12) := box27686_28_gram2720_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2720_run0_eq : (box27686_28_gram2719_left.bind (run row27686Orientation.signs 32 0x81b6b176b193b3a2b761b2618621b7a8ba93b193a2738273a940b3a661a5637587a39143a671a3514031a62176216321213043a761a5b162a671537176213270)) = box27686_28_gram2720_run0 := by decide +kernel

private theorem box27686_28_gram2720_run : box27686_28_gram2719_left.bind (run row27686Orientation.signs 32 0x81b6b176b193b3a2b761b2618621b7a8ba93b193a2738273a940b3a661a5637587a39143a671a3514031a62176216321213043a761a5b162a671537176213270) = box27686_28_gram2720_run0 :=
  box27686_28_gram2720_run0_eq

def box27686_28_gram2720 : Tree 12 := .close 32 0x81b6b176b193b3a2b761b2618621b7a8ba93b193a2738273a940b3a661a5637587a39143a671a3514031a62176216321213043a761a5b162a671537176213270
private theorem box27686_28_gram2720_checked : box27686_28_gram2720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2719_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2720_run (by decide +kernel)

private def box27686_28_gram2721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2719_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a67386739143a372b1627621632132a02130b7a843a732a7b3a6b296637587a392a3ba93a273a653a3519631762163213270a940213032a7b3a663759143a6716371537175317031a62176212130))).map Grid.toRows)
private def box27686_28_gram2721_run0 : Option (Grid 12) := box27686_28_gram2721_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2721_run0_eq : (box27686_28_gram2719_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a67386739143a372b1627621632132a02130b7a843a732a7b3a6b296637587a392a3ba93a273a653a3519631762163213270a940213032a7b3a663759143a6716371537175317031a62176212130)) = box27686_28_gram2721_run0 := by decide +kernel

private def box27686_28_gram2721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2721_run0.bind (run row27686Orientation.signs 11 0x81b6b17661a5b193a67386739143a372b16276216321))).map Grid.toRows)
private def box27686_28_gram2721_run32 : Option (Grid 12) := box27686_28_gram2721_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2721_run32_eq : (box27686_28_gram2721_run0.bind (run row27686Orientation.signs 11 0x81b6b17661a5b193a67386739143a372b16276216321)) = box27686_28_gram2721_run32 := by decide +kernel

private theorem box27686_28_gram2721_run : box27686_28_gram2719_right.bind (run row27686Orientation.signs 43 0x81b6b17661a5b193a67386739143a372b1627621632132a02130b7a843a732a7b3a6b296637587a392a3ba93a273a653a3519631762163213270a940213032a7b3a663759143a6716371537175317031a62176212130) = box27686_28_gram2721_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x81b6b17661a5b193a67386739143a372b1627621632132a02130b7a843a732a7b3a6b296637587a392a3ba93a273a653a3519631762163213270a940213032a7b3a663759143a6716371537175317031a62176212130 box27686_28_gram2721_run0_eq (box27686_28_gram2721_run32_eq)

def box27686_28_gram2721 : Tree 12 := .close 43 0x81b6b17661a5b193a67386739143a372b1627621632132a02130b7a843a732a7b3a6b296637587a392a3ba93a273a653a3519631762163213270a940213032a7b3a663759143a6716371537175317031a62176212130
private theorem box27686_28_gram2721_checked : box27686_28_gram2721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2719_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2721_run (by decide +kernel)

def box27686_28_gram2719 : Tree 12 := .split 47 0x61a5a671762132a0213061a5a27370a2a671762132a0213061a5a273a67161a5a621762132a06175a2737621213032a761a5a65376536352a351a05150313270527363725371705150314031327032a7a67575a1a471a371437170517031 3 7 (85645644171039) box27686_28_gram2720 box27686_28_gram2721
private theorem box27686_28_gram2719_checked : box27686_28_gram2719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2718_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2719_run box27686_28_gram2719_left_eq box27686_28_gram2719_right_eq box27686_28_gram2720_checked box27686_28_gram2721_checked

private def box27686_28_gram2722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2718_right.bind (run row27686Orientation.signs 18 0x21a7a273a372a3212130321021a7a27332702130321032a721a7a273a371703132a02130))).map Grid.toRows)
private def box27686_28_gram2722_run0 : Option (Grid 12) := box27686_28_gram2722_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2722_run0_eq : (box27686_28_gram2718_right.bind (run row27686Orientation.signs 18 0x21a7a273a372a3212130321021a7a27332702130321032a721a7a273a371703132a02130)) = box27686_28_gram2722_run0 := by decide +kernel

private theorem box27686_28_gram2722_run : box27686_28_gram2718_right.bind (run row27686Orientation.signs 18 0x21a7a273a372a3212130321021a7a27332702130321032a721a7a273a371703132a02130) = box27686_28_gram2722_run0 :=
  box27686_28_gram2722_run0_eq

def box27686_28_gram2722 : Tree 12 := .close 18 0x21a7a273a372a3212130321021a7a27332702130321032a721a7a273a371703132a02130
private theorem box27686_28_gram2722_checked : box27686_28_gram2722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2718_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2722_run (by decide +kernel)

def box27686_28_gram2718 : Tree 12 := .split 10 0xa273327032a7a273a351a05153717051507375a1 1 7 (-62104447762052) box27686_28_gram2719 box27686_28_gram2722
private theorem box27686_28_gram2718_checked : box27686_28_gram2718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2702_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2718_run box27686_28_gram2718_left_eq box27686_28_gram2718_right_eq box27686_28_gram2719_checked box27686_28_gram2722_checked

def box27686_28_gram2702 : Tree 12 := .split 4 0x92303270a3717031 1 10 (152780222060810) box27686_28_gram2703 box27686_28_gram2718
theorem box27686_28_gram2702_checked : box27686_28_gram2702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2678_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2702_run box27686_28_gram2702_left_eq box27686_28_gram2702_right_eq box27686_28_gram2703_checked box27686_28_gram2718_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
