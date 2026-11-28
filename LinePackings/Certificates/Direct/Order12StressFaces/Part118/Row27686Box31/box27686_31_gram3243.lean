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
private def box27686_31_gram3243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3242_left.bind (run row27686Orientation.signs 2 0x507375a1))).map Grid.toRows)
private def box27686_31_gram3243_run0 : Option (Grid 12) := box27686_31_gram3243_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3243_run0_eq : (box27686_31_gram3242_left.bind (run row27686Orientation.signs 2 0x507375a1)) = box27686_31_gram3243_run0 := by decide +kernel

private theorem box27686_31_gram3243_run : box27686_31_gram3242_left.bind (run row27686Orientation.signs 2 0x507375a1) = box27686_31_gram3243_run0 :=
  box27686_31_gram3243_run0_eq

private def box27686_31_gram3243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3243_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram3243_left : Option (Grid 12) := box27686_31_gram3243_leftRows.map Grid.ofRows
private theorem box27686_31_gram3243_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3243_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram3243_left := by decide +kernel

private def box27686_31_gram3243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3243_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram3243_right : Option (Grid 12) := box27686_31_gram3243_rightRows.map Grid.ofRows
private theorem box27686_31_gram3243_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3243_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram3243_right := by decide +kernel

private def box27686_31_gram3244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3243_left.bind (run row27686Orientation.signs 11 0x705132a7a2737653637275a1a471a371537197317031))).map Grid.toRows)
private def box27686_31_gram3244_run0 : Option (Grid 12) := box27686_31_gram3244_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3244_run0_eq : (box27686_31_gram3243_left.bind (run row27686Orientation.signs 11 0x705132a7a2737653637275a1a471a371537197317031)) = box27686_31_gram3244_run0 := by decide +kernel

private theorem box27686_31_gram3244_run : box27686_31_gram3243_left.bind (run row27686Orientation.signs 11 0x705132a7a2737653637275a1a471a371537197317031) = box27686_31_gram3244_run0 :=
  box27686_31_gram3244_run0_eq

private def box27686_31_gram3244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3244_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram3244_left : Option (Grid 12) := box27686_31_gram3244_leftRows.map Grid.ofRows
private theorem box27686_31_gram3244_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3244_run0 0 0 3 7 (86676767153146) false = box27686_31_gram3244_left := by decide +kernel

private def box27686_31_gram3244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3244_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram3244_right : Option (Grid 12) := box27686_31_gram3244_rightRows.map Grid.ofRows
private theorem box27686_31_gram3244_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3244_run0 0 0 3 7 (86676767153146) true = box27686_31_gram3244_right := by decide +kernel

private def box27686_31_gram3245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3244_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a67161a5a671762161a5a62161a5a62161a5a62161a58193a62198409740213061a5a2738073a65391439043635250314031327084a743a732a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_31_gram3245_run0 : Option (Grid 12) := box27686_31_gram3245_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3245_run0_eq : (box27686_31_gram3244_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a67161a5a671762161a5a62161a5a62161a5a62161a58193a62198409740213061a5a2738073a65391439043635250314031327084a743a732a787a352736372a371537170313270)) = box27686_31_gram3245_run0 := by decide +kernel

private def box27686_31_gram3245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3245_run0.bind (run row27686Orientation.signs 8 0x61a5a671762161a5a67161a5a6717621))).map Grid.toRows)
private def box27686_31_gram3245_run32 : Option (Grid 12) := box27686_31_gram3245_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3245_run32_eq : (box27686_31_gram3245_run0.bind (run row27686Orientation.signs 8 0x61a5a671762161a5a67161a5a6717621)) = box27686_31_gram3245_run32 := by decide +kernel

private theorem box27686_31_gram3245_run : box27686_31_gram3244_left.bind (run row27686Orientation.signs 40 0x61a5a671762161a5a67161a5a671762161a5a62161a5a62161a5a62161a58193a62198409740213061a5a2738073a65391439043635250314031327084a743a732a787a352736372a371537170313270) = box27686_31_gram3245_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a5a671762161a5a67161a5a671762161a5a62161a5a62161a5a62161a58193a62198409740213061a5a2738073a65391439043635250314031327084a743a732a787a352736372a371537170313270 box27686_31_gram3245_run0_eq (box27686_31_gram3245_run32_eq)

private def box27686_31_gram3245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3245_run32 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram3245_left : Option (Grid 12) := box27686_31_gram3245_leftRows.map Grid.ofRows
private theorem box27686_31_gram3245_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3245_run32 0 0 1 10 (148073848626440) false = box27686_31_gram3245_left := by decide +kernel

private def box27686_31_gram3245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3245_run32 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram3245_right : Option (Grid 12) := box27686_31_gram3245_rightRows.map Grid.ofRows
private theorem box27686_31_gram3245_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3245_run32 0 0 1 10 (148073848626440) true = box27686_31_gram3245_right := by decide +kernel

private def box27686_31_gram3246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3245_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b68193984396718621984086b996b884a798b661a5849381938732a6719671826186217621984086b984a798b661a5819387a1a671967186217621984086b984a798b661a58193807387a1a6719671862176219840213086b984a761a58193a2738273807387a1a671967132709840974061a58193807391439043a671705140317621984084a743a761a587a375a1a671a471a371))).map Grid.toRows)
private def box27686_31_gram3246_run0 : Option (Grid 12) := box27686_31_gram3246_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3246_run0_eq : (box27686_31_gram3245_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b68193984396718621984086b996b884a798b661a5849381938732a6719671826186217621984086b984a798b661a5819387a1a671967186217621984086b984a798b661a58193807387a1a6719671862176219840213086b984a761a58193a2738273807387a1a671967132709840974061a58193807391439043a671705140317621984084a743a761a587a375a1a671a471a371)) = box27686_31_gram3246_run0 := by decide +kernel

private def box27686_31_gram3246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3246_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b68193984396718621984086b996b884a798b661a5849381938732a6719671826186217621984086b984a798b661a5819387a1a671967186217621984086b984a798b661a58193807387a1a6719671862176219840))).map Grid.toRows)
private def box27686_31_gram3246_run32 : Option (Grid 12) := box27686_31_gram3246_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3246_run32_eq : (box27686_31_gram3246_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b68193984396718621984086b996b884a798b661a5849381938732a6719671826186217621984086b984a798b661a5819387a1a671967186217621984086b984a798b661a58193807387a1a6719671862176219840)) = box27686_31_gram3246_run32 := by decide +kernel

private def box27686_31_gram3246_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3246_run32.bind (run row27686Orientation.signs 17 0xa283a273a382826186b996b898b68193984396718621984086b996b884a798b661a5))).map Grid.toRows)
private def box27686_31_gram3246_run64 : Option (Grid 12) := box27686_31_gram3246_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3246_run64_eq : (box27686_31_gram3246_run32.bind (run row27686Orientation.signs 17 0xa283a273a382826186b996b898b68193984396718621984086b996b884a798b661a5)) = box27686_31_gram3246_run64 := by decide +kernel

private theorem box27686_31_gram3246_run : box27686_31_gram3245_left.bind (run row27686Orientation.signs 81 0xa283a273a382826186b996b898b68193984396718621984086b996b884a798b661a5849381938732a6719671826186217621984086b984a798b661a5819387a1a671967186217621984086b984a798b661a58193807387a1a6719671862176219840213086b984a761a58193a2738273807387a1a671967132709840974061a58193807391439043a671705140317621984084a743a761a587a375a1a671a471a371) = box27686_31_gram3246_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xa283a273a382826186b996b898b68193984396718621984086b996b884a798b661a5849381938732a6719671826186217621984086b984a798b661a5819387a1a671967186217621984086b984a798b661a58193807387a1a6719671862176219840213086b984a761a58193a2738273807387a1a671967132709840974061a58193807391439043a671705140317621984084a743a761a587a375a1a671a471a371 box27686_31_gram3246_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xa283a273a382826186b996b898b68193984396718621984086b996b884a798b661a5849381938732a6719671826186217621984086b984a798b661a5819387a1a671967186217621984086b984a798b661a58193807387a1a6719671862176219840 box27686_31_gram3246_run32_eq (box27686_31_gram3246_run64_eq))

def box27686_31_gram3246 : Tree 12 := .close 81 0xa283a273a382826186b996b898b68193984396718621984086b996b884a798b661a5849381938732a6719671826186217621984086b984a798b661a5819387a1a671967186217621984086b984a798b661a58193807387a1a6719671862176219840213086b984a761a58193a2738273807387a1a671967132709840974061a58193807391439043a671705140317621984084a743a761a587a375a1a671a471a371
private theorem box27686_31_gram3246_checked : box27686_31_gram3246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3245_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3246_run (by decide +kernel)

private def box27686_31_gram3247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3245_right.bind (run row27686Orientation.signs 32 0x976376539671976163b996b8b39898b661a56375a6719671862176219840213086b996b898b661a5819382738073a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a051503186217621327098409740213086b961a581938273807391439043a6719671537170514031762132a09840213084a743a732a761a587a3a273807387a175a1a671a471a371a0517621))).map Grid.toRows)
private def box27686_31_gram3247_run0 : Option (Grid 12) := box27686_31_gram3247_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3247_run0_eq : (box27686_31_gram3245_right.bind (run row27686Orientation.signs 32 0x976376539671976163b996b8b39898b661a56375a6719671862176219840213086b996b898b661a5819382738073a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a051503186217621327098409740213086b961a581938273807391439043a6719671537170514031762132a09840213084a743a732a761a587a3a273807387a175a1a671a471a371a0517621)) = box27686_31_gram3247_run0 := by decide +kernel

private def box27686_31_gram3247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3247_run0.bind (run row27686Orientation.signs 32 0x976376539671976163b996b8b39898b661a56375a6719671862176219840213086b996b898b661a5819382738073a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a05150318621762132709840))).map Grid.toRows)
private def box27686_31_gram3247_run32 : Option (Grid 12) := box27686_31_gram3247_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3247_run32_eq : (box27686_31_gram3247_run0.bind (run row27686Orientation.signs 32 0x976376539671976163b996b8b39898b661a56375a6719671862176219840213086b996b898b661a5819382738073a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a05150318621762132709840)) = box27686_31_gram3247_run32 := by decide +kernel

private def box27686_31_gram3247_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3247_run32.bind (run row27686Orientation.signs 18 0x976376539671976163b996b8b39898b661a56375a6719671862176219840213086b996b8))).map Grid.toRows)
private def box27686_31_gram3247_run64 : Option (Grid 12) := box27686_31_gram3247_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3247_run64_eq : (box27686_31_gram3247_run32.bind (run row27686Orientation.signs 18 0x976376539671976163b996b8b39898b661a56375a6719671862176219840213086b996b8)) = box27686_31_gram3247_run64 := by decide +kernel

private theorem box27686_31_gram3247_run : box27686_31_gram3245_right.bind (run row27686Orientation.signs 82 0x976376539671976163b996b8b39898b661a56375a6719671862176219840213086b996b898b661a5819382738073a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a051503186217621327098409740213086b961a581938273807391439043a6719671537170514031762132a09840213084a743a732a761a587a3a273807387a175a1a671a471a371a0517621) = box27686_31_gram3247_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x976376539671976163b996b8b39898b661a56375a6719671862176219840213086b996b898b661a5819382738073a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a051503186217621327098409740213086b961a581938273807391439043a6719671537170514031762132a09840213084a743a732a761a587a3a273807387a175a1a671a471a371a0517621 box27686_31_gram3247_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x976376539671976163b996b8b39898b661a56375a6719671862176219840213086b996b898b661a5819382738073a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a05150318621762132709840 box27686_31_gram3247_run32_eq (box27686_31_gram3247_run64_eq))

def box27686_31_gram3247 : Tree 12 := .close 82 0x976376539671976163b996b8b39898b661a56375a6719671862176219840213086b996b898b661a5819382738073a67196718621762132a09840213086b984a732a798b661a587a38193a2738273807387a1a6719671a351a051503186217621327098409740213086b961a581938273807391439043a6719671537170514031762132a09840213084a743a732a761a587a3a273807387a175a1a671a471a371a0517621
private theorem box27686_31_gram3247_checked : box27686_31_gram3247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3245_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3247_run (by decide +kernel)

def box27686_31_gram3245 : Tree 12 := .split 40 0x61a5a671762161a5a67161a5a671762161a5a62161a5a62161a5a62161a58193a62198409740213061a5a2738073a65391439043635250314031327084a743a732a787a352736372a371537170313270 1 10 (148073848626440) box27686_31_gram3246 box27686_31_gram3247
private theorem box27686_31_gram3245_checked : box27686_31_gram3245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3244_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3245_run box27686_31_gram3245_left_eq box27686_31_gram3245_right_eq box27686_31_gram3246_checked box27686_31_gram3247_checked

private def box27686_31_gram3248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3244_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a62161a54031a6219740213043a732a7a273807391436152a451a3515431503140313270213043a732a75273a37153717051753170313270))).map Grid.toRows)
private def box27686_31_gram3248_run0 : Option (Grid 12) := box27686_31_gram3248_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3248_run0_eq : (box27686_31_gram3244_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a62161a54031a6219740213043a732a7a273807391436152a451a3515431503140313270213043a732a75273a37153717051753170313270)) = box27686_31_gram3248_run0 := by decide +kernel

private theorem box27686_31_gram3248_run : box27686_31_gram3244_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a62161a54031a6219740213043a732a7a273807391436152a451a3515431503140313270213043a732a75273a37153717051753170313270) = box27686_31_gram3248_run0 :=
  box27686_31_gram3248_run0_eq

private def box27686_31_gram3248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3248_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram3248_left : Option (Grid 12) := box27686_31_gram3248_leftRows.map Grid.ofRows
private theorem box27686_31_gram3248_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3248_run0 0 0 1 10 (148073848626440) false = box27686_31_gram3248_left := by decide +kernel

private def box27686_31_gram3248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3248_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram3248_right : Option (Grid 12) := box27686_31_gram3248_rightRows.map Grid.ofRows
private theorem box27686_31_gram3248_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3248_run0 0 0 1 10 (148073848626440) true = box27686_31_gram3248_right := by decide +kernel

private def box27686_31_gram3249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3248_left.bind (run row27686Orientation.signs 32 0xa083a07380a2a382826182a032a0213086b996b898b661a58193a27380739143a67196718621762182a032a098409740213086b984a743a732a798b661a587a38193a27391439043a6719671a351a051503140318621762182a0327098409740213086b943a761a58193a273807391439043a67196715371a451705154314031762132a09840213084a743a732a761a587a3a27375a1a671a471a371a351a0517621))).map Grid.toRows)
private def box27686_31_gram3249_run0 : Option (Grid 12) := box27686_31_gram3249_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3249_run0_eq : (box27686_31_gram3248_left.bind (run row27686Orientation.signs 32 0xa083a07380a2a382826182a032a0213086b996b898b661a58193a27380739143a67196718621762182a032a098409740213086b984a743a732a798b661a587a38193a27391439043a6719671a351a051503140318621762182a0327098409740213086b943a761a58193a273807391439043a67196715371a451705154314031762132a09840213084a743a732a761a587a3a27375a1a671a471a371a351a0517621)) = box27686_31_gram3249_run0 := by decide +kernel

private def box27686_31_gram3249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3249_run0.bind (run row27686Orientation.signs 32 0xa083a07380a2a382826182a032a0213086b996b898b661a58193a27380739143a67196718621762182a032a098409740213086b984a743a732a798b661a587a38193a27391439043a6719671a351a051503140318621762182a03270984097402130))).map Grid.toRows)
private def box27686_31_gram3249_run32 : Option (Grid 12) := box27686_31_gram3249_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3249_run32_eq : (box27686_31_gram3249_run0.bind (run row27686Orientation.signs 32 0xa083a07380a2a382826182a032a0213086b996b898b661a58193a27380739143a67196718621762182a032a098409740213086b984a743a732a798b661a587a38193a27391439043a6719671a351a051503140318621762182a03270984097402130)) = box27686_31_gram3249_run32 := by decide +kernel

private def box27686_31_gram3249_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3249_run32.bind (run row27686Orientation.signs 17 0xa083a07380a2a382826182a032a0213086b996b898b661a58193a27380739143a671))).map Grid.toRows)
private def box27686_31_gram3249_run64 : Option (Grid 12) := box27686_31_gram3249_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3249_run64_eq : (box27686_31_gram3249_run32.bind (run row27686Orientation.signs 17 0xa083a07380a2a382826182a032a0213086b996b898b661a58193a27380739143a671)) = box27686_31_gram3249_run64 := by decide +kernel

private theorem box27686_31_gram3249_run : box27686_31_gram3248_left.bind (run row27686Orientation.signs 81 0xa083a07380a2a382826182a032a0213086b996b898b661a58193a27380739143a67196718621762182a032a098409740213086b984a743a732a798b661a587a38193a27391439043a6719671a351a051503140318621762182a0327098409740213086b943a761a58193a273807391439043a67196715371a451705154314031762132a09840213084a743a732a761a587a3a27375a1a671a471a371a351a0517621) = box27686_31_gram3249_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xa083a07380a2a382826182a032a0213086b996b898b661a58193a27380739143a67196718621762182a032a098409740213086b984a743a732a798b661a587a38193a27391439043a6719671a351a051503140318621762182a0327098409740213086b943a761a58193a273807391439043a67196715371a451705154314031762132a09840213084a743a732a761a587a3a27375a1a671a471a371a351a0517621 box27686_31_gram3249_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xa083a07380a2a382826182a032a0213086b996b898b661a58193a27380739143a67196718621762182a032a098409740213086b984a743a732a798b661a587a38193a27391439043a6719671a351a051503140318621762182a03270984097402130 box27686_31_gram3249_run32_eq (box27686_31_gram3249_run64_eq))

def box27686_31_gram3249 : Tree 12 := .close 81 0xa083a07380a2a382826182a032a0213086b996b898b661a58193a27380739143a67196718621762182a032a098409740213086b984a743a732a798b661a587a38193a27391439043a6719671a351a051503140318621762182a0327098409740213086b943a761a58193a273807391439043a67196715371a451705154314031762132a09840213084a743a732a761a587a3a27375a1a671a471a371a351a0517621
private theorem box27686_31_gram3249_checked : box27686_31_gram3249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3248_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3249_run (by decide +kernel)

private def box27686_31_gram3250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3248_right.bind (run row27686Orientation.signs 32 0x81b661a5b1939143b3a2ba92a372b162b281a671b261862132a043a7b1a661a5ba93b1938193a27382739143a372b162a671a621762132a09840213032a7b3a661a5637592a3a273a671a6217621632132a0a940213084a743a732a761a587a3a27375a1a671a471a451a351a0517621))).map Grid.toRows)
private def box27686_31_gram3250_run0 : Option (Grid 12) := box27686_31_gram3250_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3250_run0_eq : (box27686_31_gram3248_right.bind (run row27686Orientation.signs 32 0x81b661a5b1939143b3a2ba92a372b162b281a671b261862132a043a7b1a661a5ba93b1938193a27382739143a372b162a671a621762132a09840213032a7b3a661a5637592a3a273a671a6217621632132a0a940213084a743a732a761a587a3a27375a1a671a471a451a351a0517621)) = box27686_31_gram3250_run0 := by decide +kernel

private def box27686_31_gram3250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3250_run0.bind (run row27686Orientation.signs 24 0x81b661a5b1939143b3a2ba92a372b162b281a671b261862132a043a7b1a661a5ba93b1938193a27382739143a372b162))).map Grid.toRows)
private def box27686_31_gram3250_run32 : Option (Grid 12) := box27686_31_gram3250_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3250_run32_eq : (box27686_31_gram3250_run0.bind (run row27686Orientation.signs 24 0x81b661a5b1939143b3a2ba92a372b162b281a671b261862132a043a7b1a661a5ba93b1938193a27382739143a372b162)) = box27686_31_gram3250_run32 := by decide +kernel

private theorem box27686_31_gram3250_run : box27686_31_gram3248_right.bind (run row27686Orientation.signs 56 0x81b661a5b1939143b3a2ba92a372b162b281a671b261862132a043a7b1a661a5ba93b1938193a27382739143a372b162a671a621762132a09840213032a7b3a661a5637592a3a273a671a6217621632132a0a940213084a743a732a761a587a3a27375a1a671a471a451a351a0517621) = box27686_31_gram3250_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x81b661a5b1939143b3a2ba92a372b162b281a671b261862132a043a7b1a661a5ba93b1938193a27382739143a372b162a671a621762132a09840213032a7b3a661a5637592a3a273a671a6217621632132a0a940213084a743a732a761a587a3a27375a1a671a471a451a351a0517621 box27686_31_gram3250_run0_eq (box27686_31_gram3250_run32_eq)

def box27686_31_gram3250 : Tree 12 := .close 56 0x81b661a5b1939143b3a2ba92a372b162b281a671b261862132a043a7b1a661a5ba93b1938193a27382739143a372b162a671a621762132a09840213032a7b3a661a5637592a3a273a671a6217621632132a0a940213084a743a732a761a587a3a27375a1a671a471a451a351a0517621
private theorem box27686_31_gram3250_checked : box27686_31_gram3250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3248_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3250_run (by decide +kernel)

def box27686_31_gram3248 : Tree 12 := .split 32 0x61a5a671762161a5a62161a54031a6219740213043a732a7a273807391436152a451a3515431503140313270213043a732a75273a37153717051753170313270 1 10 (148073848626440) box27686_31_gram3249 box27686_31_gram3250
private theorem box27686_31_gram3248_checked : box27686_31_gram3248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3244_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3248_run box27686_31_gram3248_left_eq box27686_31_gram3248_right_eq box27686_31_gram3249_checked box27686_31_gram3250_checked

def box27686_31_gram3244 : Tree 12 := .split 11 0x705132a7a2737653637275a1a471a371537197317031 3 7 (86676767153146) box27686_31_gram3245 box27686_31_gram3248
private theorem box27686_31_gram3244_checked : box27686_31_gram3244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3243_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3244_run box27686_31_gram3244_left_eq box27686_31_gram3244_right_eq box27686_31_gram3245_checked box27686_31_gram3248_checked

private def box27686_31_gram3251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3243_right.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27686_31_gram3251_run0 : Option (Grid 12) := box27686_31_gram3251_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3251_run0_eq : (box27686_31_gram3243_right.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_31_gram3251_run0 := by decide +kernel

private theorem box27686_31_gram3251_run : box27686_31_gram3243_right.bind (run row27686Orientation.signs 2 0x95415471) = box27686_31_gram3251_run0 :=
  box27686_31_gram3251_run0_eq

private def box27686_31_gram3251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3251_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram3251_left : Option (Grid 12) := box27686_31_gram3251_leftRows.map Grid.ofRows
private theorem box27686_31_gram3251_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3251_run0 0 0 3 7 (86676767153146) false = box27686_31_gram3251_left := by decide +kernel

private def box27686_31_gram3251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3251_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram3251_right : Option (Grid 12) := box27686_31_gram3251_rightRows.map Grid.ofRows
private theorem box27686_31_gram3251_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3251_run0 0 0 3 7 (86676767153146) true = box27686_31_gram3251_right := by decide +kernel

private def box27686_31_gram3252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3251_left.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a621213061a5a273327032a7a2736372a3717031))).map Grid.toRows)
private def box27686_31_gram3252_run0 : Option (Grid 12) := box27686_31_gram3252_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3252_run0_eq : (box27686_31_gram3251_left.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a621213061a5a273327032a7a2736372a3717031)) = box27686_31_gram3252_run0 := by decide +kernel

private theorem box27686_31_gram3252_run : box27686_31_gram3251_left.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a621213061a5a273327032a7a2736372a3717031) = box27686_31_gram3252_run0 :=
  box27686_31_gram3252_run0_eq

private def box27686_31_gram3252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3252_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram3252_left : Option (Grid 12) := box27686_31_gram3252_leftRows.map Grid.ofRows
private theorem box27686_31_gram3252_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3252_run0 0 0 1 10 (148073848626440) false = box27686_31_gram3252_left := by decide +kernel

private def box27686_31_gram3252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3252_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram3252_right : Option (Grid 12) := box27686_31_gram3252_rightRows.map Grid.ofRows
private theorem box27686_31_gram3252_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3252_run0 0 0 1 10 (148073848626440) true = box27686_31_gram3252_right := by decide +kernel

private def box27686_31_gram3253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3252_left.bind (run row27686Orientation.signs 14 0x61a5a67161a5a671762161a5a671762161a5a67121a761a5a6217621))).map Grid.toRows)
private def box27686_31_gram3253_run0 : Option (Grid 12) := box27686_31_gram3253_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3253_run0_eq : (box27686_31_gram3252_left.bind (run row27686Orientation.signs 14 0x61a5a67161a5a671762161a5a671762161a5a67121a761a5a6217621)) = box27686_31_gram3253_run0 := by decide +kernel

private theorem box27686_31_gram3253_run : box27686_31_gram3252_left.bind (run row27686Orientation.signs 14 0x61a5a67161a5a671762161a5a671762161a5a67121a761a5a6217621) = box27686_31_gram3253_run0 :=
  box27686_31_gram3253_run0_eq

private def box27686_31_gram3253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3253_run0 0 0 1 7 (-57611850238481) false).map Grid.toRows)
private def box27686_31_gram3253_left : Option (Grid 12) := box27686_31_gram3253_leftRows.map Grid.ofRows
private theorem box27686_31_gram3253_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3253_run0 0 0 1 7 (-57611850238481) false = box27686_31_gram3253_left := by decide +kernel

private def box27686_31_gram3253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3253_run0 0 0 1 7 (-57611850238481) true).map Grid.toRows)
private def box27686_31_gram3253_right : Option (Grid 12) := box27686_31_gram3253_rightRows.map Grid.ofRows
private theorem box27686_31_gram3253_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3253_run0 0 0 1 7 (-57611850238481) true = box27686_31_gram3253_right := by decide +kernel

private def box27686_31_gram3254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3253_left.bind (run row27686Orientation.signs 14 0x81b6b176b193b7838673b3a687a39143a671a37163714371a6217621))).map Grid.toRows)
private def box27686_31_gram3254_run0 : Option (Grid 12) := box27686_31_gram3254_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3254_run0_eq : (box27686_31_gram3253_left.bind (run row27686Orientation.signs 14 0x81b6b176b193b7838673b3a687a39143a671a37163714371a6217621)) = box27686_31_gram3254_run0 := by decide +kernel

private theorem box27686_31_gram3254_run : box27686_31_gram3253_left.bind (run row27686Orientation.signs 14 0x81b6b176b193b7838673b3a687a39143a671a37163714371a6217621) = box27686_31_gram3254_run0 :=
  box27686_31_gram3254_run0_eq

def box27686_31_gram3254 : Tree 12 := .close 14 0x81b6b176b193b7838673b3a687a39143a671a37163714371a6217621
private theorem box27686_31_gram3254_checked : box27686_31_gram3254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3253_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3254_run (by decide +kernel)

private def box27686_31_gram3255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3253_right.bind (run row27686Orientation.signs 32 0xb17661a5b78587a385a3b593b193b7838573a372a671957185715371a271327197417621a3212130321032a721a7b3a661a587a3a273914375a1a671a371637143713271a6217621))).map Grid.toRows)
private def box27686_31_gram3255_run0 : Option (Grid 12) := box27686_31_gram3255_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3255_run0_eq : (box27686_31_gram3253_right.bind (run row27686Orientation.signs 32 0xb17661a5b78587a385a3b593b193b7838573a372a671957185715371a271327197417621a3212130321032a721a7b3a661a587a3a273914375a1a671a371637143713271a6217621)) = box27686_31_gram3255_run0 := by decide +kernel

private def box27686_31_gram3255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3255_run0.bind (run row27686Orientation.signs 4 0xb17661a5b78587a3))).map Grid.toRows)
private def box27686_31_gram3255_run32 : Option (Grid 12) := box27686_31_gram3255_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3255_run32_eq : (box27686_31_gram3255_run0.bind (run row27686Orientation.signs 4 0xb17661a5b78587a3)) = box27686_31_gram3255_run32 := by decide +kernel

private theorem box27686_31_gram3255_run : box27686_31_gram3253_right.bind (run row27686Orientation.signs 36 0xb17661a5b78587a385a3b593b193b7838573a372a671957185715371a271327197417621a3212130321032a721a7b3a661a587a3a273914375a1a671a371637143713271a6217621) = box27686_31_gram3255_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb17661a5b78587a385a3b593b193b7838573a372a671957185715371a271327197417621a3212130321032a721a7b3a661a587a3a273914375a1a671a371637143713271a6217621 box27686_31_gram3255_run0_eq (box27686_31_gram3255_run32_eq)

def box27686_31_gram3255 : Tree 12 := .close 36 0xb17661a5b78587a385a3b593b193b7838573a372a671957185715371a271327197417621a3212130321032a721a7b3a661a587a3a273914375a1a671a371637143713271a6217621
private theorem box27686_31_gram3255_checked : box27686_31_gram3255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3253_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3255_run (by decide +kernel)

def box27686_31_gram3253 : Tree 12 := .split 14 0x61a5a67161a5a671762161a5a671762161a5a67121a761a5a6217621 1 7 (-57611850238481) box27686_31_gram3254 box27686_31_gram3255
private theorem box27686_31_gram3253_checked : box27686_31_gram3253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3252_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3253_run box27686_31_gram3253_left_eq box27686_31_gram3253_right_eq box27686_31_gram3254_checked box27686_31_gram3255_checked

private def box27686_31_gram3256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3252_right.bind (run row27686Orientation.signs 32 0x81b6b1a6b193ba83a67386739143a372b1627621a32163212130321043a721a7b3a661a5637587a3a273a372a671a621762163212130321032a721a761a5a27375a1a671a471a3717621))).map Grid.toRows)
private def box27686_31_gram3256_run0 : Option (Grid 12) := box27686_31_gram3256_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3256_run0_eq : (box27686_31_gram3252_right.bind (run row27686Orientation.signs 32 0x81b6b1a6b193ba83a67386739143a372b1627621a32163212130321043a721a7b3a661a5637587a3a273a372a671a621762163212130321032a721a761a5a27375a1a671a471a3717621)) = box27686_31_gram3256_run0 := by decide +kernel

private def box27686_31_gram3256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3256_run0.bind (run row27686Orientation.signs 5 0x81b6b1a6b193ba83a673))).map Grid.toRows)
private def box27686_31_gram3256_run32 : Option (Grid 12) := box27686_31_gram3256_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3256_run32_eq : (box27686_31_gram3256_run0.bind (run row27686Orientation.signs 5 0x81b6b1a6b193ba83a673)) = box27686_31_gram3256_run32 := by decide +kernel

private theorem box27686_31_gram3256_run : box27686_31_gram3252_right.bind (run row27686Orientation.signs 37 0x81b6b1a6b193ba83a67386739143a372b1627621a32163212130321043a721a7b3a661a5637587a3a273a372a671a621762163212130321032a721a761a5a27375a1a671a471a3717621) = box27686_31_gram3256_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x81b6b1a6b193ba83a67386739143a372b1627621a32163212130321043a721a7b3a661a5637587a3a273a372a671a621762163212130321032a721a761a5a27375a1a671a471a3717621 box27686_31_gram3256_run0_eq (box27686_31_gram3256_run32_eq)

def box27686_31_gram3256 : Tree 12 := .close 37 0x81b6b1a6b193ba83a67386739143a372b1627621a32163212130321043a721a7b3a661a5637587a3a273a372a671a621762163212130321032a721a761a5a27375a1a671a471a3717621
private theorem box27686_31_gram3256_checked : box27686_31_gram3256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3252_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3256_run (by decide +kernel)

def box27686_31_gram3252 : Tree 12 := .split 15 0x61a5a62161a5a62161a5a621213061a5a273327032a7a2736372a3717031 1 10 (148073848626440) box27686_31_gram3253 box27686_31_gram3256
private theorem box27686_31_gram3252_checked : box27686_31_gram3252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3251_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3252_run box27686_31_gram3252_left_eq box27686_31_gram3252_right_eq box27686_31_gram3253_checked box27686_31_gram3256_checked

private def box27686_31_gram3257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3251_right.bind (run row27686Orientation.signs 32 0x61a5a6717621632161a5a671762161a5a67161a5a671762161a5a62161a5a6216472615252714271923197402130a273423140313270213032a7a273a0739753954391436372a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram3257_run0 : Option (Grid 12) := box27686_31_gram3257_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3257_run0_eq : (box27686_31_gram3251_right.bind (run row27686Orientation.signs 32 0x61a5a6717621632161a5a671762161a5a67161a5a671762161a5a62161a5a6216472615252714271923197402130a273423140313270213032a7a273a0739753954391436372a072a371537143717031)) = box27686_31_gram3257_run0 := by decide +kernel

private def box27686_31_gram3257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3257_run0.bind (run row27686Orientation.signs 8 0x61a5a6717621632161a5a671762161a5))).map Grid.toRows)
private def box27686_31_gram3257_run32 : Option (Grid 12) := box27686_31_gram3257_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3257_run32_eq : (box27686_31_gram3257_run0.bind (run row27686Orientation.signs 8 0x61a5a6717621632161a5a671762161a5)) = box27686_31_gram3257_run32 := by decide +kernel

private theorem box27686_31_gram3257_run : box27686_31_gram3251_right.bind (run row27686Orientation.signs 40 0x61a5a6717621632161a5a671762161a5a67161a5a671762161a5a62161a5a6216472615252714271923197402130a273423140313270213032a7a273a0739753954391436372a072a371537143717031) = box27686_31_gram3257_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a5a6717621632161a5a671762161a5a67161a5a671762161a5a62161a5a6216472615252714271923197402130a273423140313270213032a7a273a0739753954391436372a072a371537143717031 box27686_31_gram3257_run0_eq (box27686_31_gram3257_run32_eq)

private def box27686_31_gram3257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3257_run32 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram3257_left : Option (Grid 12) := box27686_31_gram3257_leftRows.map Grid.ofRows
private theorem box27686_31_gram3257_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3257_run32 0 0 1 10 (148073848626440) false = box27686_31_gram3257_left := by decide +kernel

private def box27686_31_gram3257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3257_run32 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram3257_right : Option (Grid 12) := box27686_31_gram3257_rightRows.map Grid.ofRows
private theorem box27686_31_gram3257_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3257_run32 0 0 1 10 (148073848626440) true = box27686_31_gram3257_right := by decide +kernel

private def box27686_31_gram3258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3257_left.bind (run row27686Orientation.signs 32 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b176b364b493b193b783a2738273813282b1ba61b2613270b1a661a5b364b493b193827370a2ba92b162a6716471b261a0515031b3a6b29661a56375ba93b1939143b162a671967153719231a621762192a0a94043a721a7b3a6b29661a5637587a3a2739753954375a154a1a6719671a471a371a6217621))).map Grid.toRows)
private def box27686_31_gram3258_run0 : Option (Grid 12) := box27686_31_gram3258_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3258_run0_eq : (box27686_31_gram3257_left.bind (run row27686Orientation.signs 32 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b176b364b493b193b783a2738273813282b1ba61b2613270b1a661a5b364b493b193827370a2ba92b162a6716471b261a0515031b3a6b29661a56375ba93b1939143b162a671967153719231a621762192a0a94043a721a7b3a6b29661a5637587a3a2739753954375a154a1a6719671a471a371a6217621)) = box27686_31_gram3258_run0 := by decide +kernel

private def box27686_31_gram3258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3258_run0.bind (run row27686Orientation.signs 32 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b176b364b493b193b783a2738273813282b1ba61b2613270b1a661a5b364b493b193827370a2ba92b162a6716471b261a0515031b3a6b296))).map Grid.toRows)
private def box27686_31_gram3258_run32 : Option (Grid 12) := box27686_31_gram3258_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3258_run32_eq : (box27686_31_gram3258_run0.bind (run row27686Orientation.signs 32 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b176b364b493b193b783a2738273813282b1ba61b2613270b1a661a5b364b493b193827370a2ba92b162a6716471b261a0515031b3a6b296)) = box27686_31_gram3258_run32 := by decide +kernel

private def box27686_31_gram3258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3258_run32.bind (run row27686Orientation.signs 9 0x81b661a5b173b162b781b281a671b7618621))).map Grid.toRows)
private def box27686_31_gram3258_run64 : Option (Grid 12) := box27686_31_gram3258_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3258_run64_eq : (box27686_31_gram3258_run32.bind (run row27686Orientation.signs 9 0x81b661a5b173b162b781b281a671b7618621)) = box27686_31_gram3258_run64 := by decide +kernel

private theorem box27686_31_gram3258_run : box27686_31_gram3257_left.bind (run row27686Orientation.signs 73 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b176b364b493b193b783a2738273813282b1ba61b2613270b1a661a5b364b493b193827370a2ba92b162a6716471b261a0515031b3a6b29661a56375ba93b1939143b162a671967153719231a621762192a0a94043a721a7b3a6b29661a5637587a3a2739753954375a154a1a6719671a471a371a6217621) = box27686_31_gram3258_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b176b364b493b193b783a2738273813282b1ba61b2613270b1a661a5b364b493b193827370a2ba92b162a6716471b261a0515031b3a6b29661a56375ba93b1939143b162a671967153719231a621762192a0a94043a721a7b3a6b29661a5637587a3a2739753954375a154a1a6719671a471a371a6217621 box27686_31_gram3258_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b176b364b493b193b783a2738273813282b1ba61b2613270b1a661a5b364b493b193827370a2ba92b162a6716471b261a0515031b3a6b296 box27686_31_gram3258_run32_eq (box27686_31_gram3258_run64_eq))

def box27686_31_gram3258 : Tree 12 := .close 73 0x81b661a5b173b162b781b281a671b761862176212130b3a821a7b176b364b493b193b783a2738273813282b1ba61b2613270b1a661a5b364b493b193827370a2ba92b162a6716471b261a0515031b3a6b29661a56375ba93b1939143b162a671967153719231a621762192a0a94043a721a7b3a6b29661a5637587a3a2739753954375a154a1a6719671a471a371a6217621
private theorem box27686_31_gram3258_checked : box27686_31_gram3258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3257_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3258_run (by decide +kernel)

private def box27686_31_gram3259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3257_right.bind (run row27686Orientation.signs 10 0x321021a7a273a37232712130321032a721a7a371))).map Grid.toRows)
private def box27686_31_gram3259_run0 : Option (Grid 12) := box27686_31_gram3259_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3259_run0_eq : (box27686_31_gram3257_right.bind (run row27686Orientation.signs 10 0x321021a7a273a37232712130321032a721a7a371)) = box27686_31_gram3259_run0 := by decide +kernel

private theorem box27686_31_gram3259_run : box27686_31_gram3257_right.bind (run row27686Orientation.signs 10 0x321021a7a273a37232712130321032a721a7a371) = box27686_31_gram3259_run0 :=
  box27686_31_gram3259_run0_eq

def box27686_31_gram3259 : Tree 12 := .close 10 0x321021a7a273a37232712130321032a721a7a371
private theorem box27686_31_gram3259_checked : box27686_31_gram3259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3257_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3259_run (by decide +kernel)

def box27686_31_gram3257 : Tree 12 := .split 40 0x61a5a6717621632161a5a671762161a5a67161a5a671762161a5a62161a5a6216472615252714271923197402130a273423140313270213032a7a273a0739753954391436372a072a371537143717031 1 10 (148073848626440) box27686_31_gram3258 box27686_31_gram3259
private theorem box27686_31_gram3257_checked : box27686_31_gram3257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3251_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3257_run box27686_31_gram3257_left_eq box27686_31_gram3257_right_eq box27686_31_gram3258_checked box27686_31_gram3259_checked

def box27686_31_gram3251 : Tree 12 := .split 2 0x95415471 3 7 (86676767153146) box27686_31_gram3252 box27686_31_gram3257
private theorem box27686_31_gram3251_checked : box27686_31_gram3251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3243_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3251_run box27686_31_gram3251_left_eq box27686_31_gram3251_right_eq box27686_31_gram3252_checked box27686_31_gram3257_checked

def box27686_31_gram3243 : Tree 12 := .split 2 0x507375a1 1 7 (-63048999460579) box27686_31_gram3244 box27686_31_gram3251
theorem box27686_31_gram3243_checked : box27686_31_gram3243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3242_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3243_run box27686_31_gram3243_left_eq box27686_31_gram3243_right_eq box27686_31_gram3244_checked box27686_31_gram3251_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
