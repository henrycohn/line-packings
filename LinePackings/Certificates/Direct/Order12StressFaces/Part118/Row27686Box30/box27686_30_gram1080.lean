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
private def box27686_30_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1072_right.bind (run row27686Orientation.signs 23 0x213032102173a65363522130321052732173765353712130321040312130632032102173607275a1437170313210))).map Grid.toRows)
private def box27686_30_gram1080_run0 : Option (Grid 12) := box27686_30_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1080_run0_eq : (box27686_30_gram1072_right.bind (run row27686Orientation.signs 23 0x213032102173a65363522130321052732173765353712130321040312130632032102173607275a1437170313210)) = box27686_30_gram1080_run0 := by decide +kernel

private theorem box27686_30_gram1080_run : box27686_30_gram1072_right.bind (run row27686Orientation.signs 23 0x213032102173a65363522130321052732173765353712130321040312130632032102173607275a1437170313210) = box27686_30_gram1080_run0 :=
  box27686_30_gram1080_run0_eq

private def box27686_30_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1080_run0 0 0 1 10 (126619635131724) false).map Grid.toRows)
private def box27686_30_gram1080_left : Option (Grid 12) := box27686_30_gram1080_leftRows.map Grid.ofRows
private theorem box27686_30_gram1080_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1080_run0 0 0 1 10 (126619635131724) false = box27686_30_gram1080_left := by decide +kernel

private def box27686_30_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1080_run0 0 0 1 10 (126619635131724) true).map Grid.toRows)
private def box27686_30_gram1080_right : Option (Grid 12) := box27686_30_gram1080_rightRows.map Grid.ofRows
private theorem box27686_30_gram1080_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1080_run0 0 0 1 10 (126619635131724) true = box27686_30_gram1080_right := by decide +kernel

private def box27686_30_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1080_left.bind (run row27686Orientation.signs 32 0x87a161a5817387a1a621a940984061a590a38493a621a940984061a55273817380735371a031a6212130321084a761a587a3a2732173a07387a175a1a471a37121303210))).map Grid.toRows)
private def box27686_30_gram1081_run0 : Option (Grid 12) := box27686_30_gram1081_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1081_run0_eq : (box27686_30_gram1080_left.bind (run row27686Orientation.signs 32 0x87a161a5817387a1a621a940984061a590a38493a621a940984061a55273817380735371a031a6212130321084a761a587a3a2732173a07387a175a1a471a37121303210)) = box27686_30_gram1081_run0 := by decide +kernel

private def box27686_30_gram1081_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1081_run0.bind (run row27686Orientation.signs 2 0x87a161a5))).map Grid.toRows)
private def box27686_30_gram1081_run32 : Option (Grid 12) := box27686_30_gram1081_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1081_run32_eq : (box27686_30_gram1081_run0.bind (run row27686Orientation.signs 2 0x87a161a5)) = box27686_30_gram1081_run32 := by decide +kernel

private theorem box27686_30_gram1081_run : box27686_30_gram1080_left.bind (run row27686Orientation.signs 34 0x87a161a5817387a1a621a940984061a590a38493a621a940984061a55273817380735371a031a6212130321084a761a587a3a2732173a07387a175a1a471a37121303210) = box27686_30_gram1081_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x87a161a5817387a1a621a940984061a590a38493a621a940984061a55273817380735371a031a6212130321084a761a587a3a2732173a07387a175a1a471a37121303210 box27686_30_gram1081_run0_eq (box27686_30_gram1081_run32_eq)

private def box27686_30_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1081_run32 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram1081_left : Option (Grid 12) := box27686_30_gram1081_leftRows.map Grid.ofRows
private theorem box27686_30_gram1081_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1081_run32 0 0 3 7 (15942756206754) false = box27686_30_gram1081_left := by decide +kernel

private def box27686_30_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1081_run32 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram1081_right : Option (Grid 12) := box27686_30_gram1081_rightRows.map Grid.ofRows
private theorem box27686_30_gram1081_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1081_run32 0 0 3 7 (15942756206754) true = box27686_30_gram1081_right := by decide +kernel

private def box27686_30_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1081_left.bind (run row27686Orientation.signs 32 0x7183816282612130321086b996b898b661a582a3a2738173217387a196719731a62186217621984091402130321061a582a390a38493a2738273817321738073763287a184714031a621a94098402130321084a787a390a380a38493a27381732173a073807391436352a371537143717031))).map Grid.toRows)
private def box27686_30_gram1082_run0 : Option (Grid 12) := box27686_30_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1082_run0_eq : (box27686_30_gram1081_left.bind (run row27686Orientation.signs 32 0x7183816282612130321086b996b898b661a582a3a2738173217387a196719731a62186217621984091402130321061a582a390a38493a2738273817321738073763287a184714031a621a94098402130321084a787a390a380a38493a27381732173a073807391436352a371537143717031)) = box27686_30_gram1082_run0 := by decide +kernel

private def box27686_30_gram1082_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1082_run0.bind (run row27686Orientation.signs 25 0x7183816282612130321086b996b898b661a582a3a2738173217387a196719731a62186217621984091402130321061a582a3))).map Grid.toRows)
private def box27686_30_gram1082_run32 : Option (Grid 12) := box27686_30_gram1082_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1082_run32_eq : (box27686_30_gram1082_run0.bind (run row27686Orientation.signs 25 0x7183816282612130321086b996b898b661a582a3a2738173217387a196719731a62186217621984091402130321061a582a3)) = box27686_30_gram1082_run32 := by decide +kernel

private theorem box27686_30_gram1082_run : box27686_30_gram1081_left.bind (run row27686Orientation.signs 57 0x7183816282612130321086b996b898b661a582a3a2738173217387a196719731a62186217621984091402130321061a582a390a38493a2738273817321738073763287a184714031a621a94098402130321084a787a390a380a38493a27381732173a073807391436352a371537143717031) = box27686_30_gram1082_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x7183816282612130321086b996b898b661a582a3a2738173217387a196719731a62186217621984091402130321061a582a390a38493a2738273817321738073763287a184714031a621a94098402130321084a787a390a380a38493a27381732173a073807391436352a371537143717031 box27686_30_gram1082_run0_eq (box27686_30_gram1082_run32_eq)

def box27686_30_gram1082 : Tree 12 := .close 57 0x7183816282612130321086b996b898b661a582a3a2738173217387a196719731a62186217621984091402130321061a582a390a38493a2738273817321738073763287a184714031a621a94098402130321084a787a390a380a38493a27381732173a073807391436352a371537143717031
private theorem box27686_30_gram1082_checked : box27686_30_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1081_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1082_run (by decide +kernel)

private def box27686_30_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1081_right.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219840914096b861a590a3849382738173217380739143763287a184714031a6218621a9409840321084a743a787a382a390a380a38493a273827381732173a073a37143717031))).map Grid.toRows)
private def box27686_30_gram1083_run0 : Option (Grid 12) := box27686_30_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1083_run0_eq : (box27686_30_gram1081_right.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219840914096b861a590a3849382738173217380739143763287a184714031a6218621a9409840321084a743a787a382a390a380a38493a273827381732173a073a37143717031)) = box27686_30_gram1083_run0 := by decide +kernel

private def box27686_30_gram1083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1083_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696719731862176219840914096b8))).map Grid.toRows)
private def box27686_30_gram1083_run32 : Option (Grid 12) := box27686_30_gram1083_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1083_run32_eq : (box27686_30_gram1083_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696719731862176219840914096b8)) = box27686_30_gram1083_run32 := by decide +kernel

private theorem box27686_30_gram1083_run : box27686_30_gram1081_right.bind (run row27686Orientation.signs 42 0x86b996b898b696719731862176219840914096b861a590a3849382738173217380739143763287a184714031a6218621a9409840321084a743a787a382a390a380a38493a273827381732173a073a37143717031) = box27686_30_gram1083_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b696719731862176219840914096b861a590a3849382738173217380739143763287a184714031a6218621a9409840321084a743a787a382a390a380a38493a273827381732173a073a37143717031 box27686_30_gram1083_run0_eq (box27686_30_gram1083_run32_eq)

def box27686_30_gram1083 : Tree 12 := .close 42 0x86b996b898b696719731862176219840914096b861a590a3849382738173217380739143763287a184714031a6218621a9409840321084a743a787a382a390a380a38493a273827381732173a073a37143717031
private theorem box27686_30_gram1083_checked : box27686_30_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1081_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1083_run (by decide +kernel)

def box27686_30_gram1081 : Tree 12 := .split 34 0x87a161a5817387a1a621a940984061a590a38493a621a940984061a55273817380735371a031a6212130321084a761a587a3a2732173a07387a175a1a471a37121303210 3 7 (15942756206754) box27686_30_gram1082 box27686_30_gram1083
private theorem box27686_30_gram1081_checked : box27686_30_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1080_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1081_run box27686_30_gram1081_left_eq box27686_30_gram1081_right_eq box27686_30_gram1082_checked box27686_30_gram1083_checked

private def box27686_30_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1080_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_30_gram1084_run0 : Option (Grid 12) := box27686_30_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1084_run0_eq : (box27686_30_gram1080_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_30_gram1084_run0 := by decide +kernel

private theorem box27686_30_gram1084_run : box27686_30_gram1080_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_30_gram1084_run0 :=
  box27686_30_gram1084_run0_eq

private def box27686_30_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1084_run0 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram1084_left : Option (Grid 12) := box27686_30_gram1084_leftRows.map Grid.ofRows
private theorem box27686_30_gram1084_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1084_run0 0 0 3 7 (15942756206754) false = box27686_30_gram1084_left := by decide +kernel

private def box27686_30_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1084_run0 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram1084_right : Option (Grid 12) := box27686_30_gram1084_rightRows.map Grid.ofRows
private theorem box27686_30_gram1084_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1084_run0 0 0 3 7 (15942756206754) true = box27686_30_gram1084_right := by decide +kernel

private def box27686_30_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1084_left.bind (run row27686Orientation.signs 31 0xa273a9402130321061a575a390a38173217387a1a621a9402130321061a590a3a27321734031a9402130321043a7957487a32173a073a371537143717031))).map Grid.toRows)
private def box27686_30_gram1085_run0 : Option (Grid 12) := box27686_30_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1085_run0_eq : (box27686_30_gram1084_left.bind (run row27686Orientation.signs 31 0xa273a9402130321061a575a390a38173217387a1a621a9402130321061a590a3a27321734031a9402130321043a7957487a32173a073a371537143717031)) = box27686_30_gram1085_run0 := by decide +kernel

private theorem box27686_30_gram1085_run : box27686_30_gram1084_left.bind (run row27686Orientation.signs 31 0xa273a9402130321061a575a390a38173217387a1a621a9402130321061a590a3a27321734031a9402130321043a7957487a32173a073a371537143717031) = box27686_30_gram1085_run0 :=
  box27686_30_gram1085_run0_eq

private def box27686_30_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1085_run0 0 0 1 7 (-57944773163348) false).map Grid.toRows)
private def box27686_30_gram1085_left : Option (Grid 12) := box27686_30_gram1085_leftRows.map Grid.ofRows
private theorem box27686_30_gram1085_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1085_run0 0 0 1 7 (-57944773163348) false = box27686_30_gram1085_left := by decide +kernel

private def box27686_30_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1085_run0 0 0 1 7 (-57944773163348) true).map Grid.toRows)
private def box27686_30_gram1085_right : Option (Grid 12) := box27686_30_gram1085_rightRows.map Grid.ofRows
private theorem box27686_30_gram1085_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1085_run0 0 0 1 7 (-57944773163348) true = box27686_30_gram1085_right := by decide +kernel

private def box27686_30_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1085_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759873867396526352763296716371537197317621a9409840321084a787a392a352732173a07380739543914375a1a4715471a37153714371))).map Grid.toRows)
private def box27686_30_gram1086_run0 : Option (Grid 12) := box27686_30_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1086_run0_eq : (box27686_30_gram1085_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759873867396526352763296716371537197317621a9409840321084a787a392a352732173a07380739543914375a1a4715471a37153714371)) = box27686_30_gram1086_run0 := by decide +kernel

private theorem box27686_30_gram1086_run : box27686_30_gram1085_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759873867396526352763296716371537197317621a9409840321084a787a392a352732173a07380739543914375a1a4715471a37153714371) = box27686_30_gram1086_run0 :=
  box27686_30_gram1086_run0_eq

def box27686_30_gram1086 : Tree 12 := .close 32 0x63a996b898b6a6759873867396526352763296716371537197317621a9409840321084a787a392a352732173a07380739543914375a1a4715471a37153714371
private theorem box27686_30_gram1086_checked : box27686_30_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1085_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1086_run (by decide +kernel)

private def box27686_30_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1085_right.bind (run row27686Orientation.signs 32 0x8641649086b996b898b661a590a39873817360729652605287a196718471973150314031a6218621762192a06450a94098402130321084a761a587a390a380a3a2738273527381732173a07350739543914387a175a1a4715471a371537143717031a621))).map Grid.toRows)
private def box27686_30_gram1087_run0 : Option (Grid 12) := box27686_30_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1087_run0_eq : (box27686_30_gram1085_right.bind (run row27686Orientation.signs 32 0x8641649086b996b898b661a590a39873817360729652605287a196718471973150314031a6218621762192a06450a94098402130321084a761a587a390a380a3a2738273527381732173a07350739543914387a175a1a4715471a371537143717031a621)) = box27686_30_gram1087_run0 := by decide +kernel

private def box27686_30_gram1087_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1087_run0.bind (run row27686Orientation.signs 18 0x8641649086b996b898b661a590a39873817360729652605287a196718471973150314031))).map Grid.toRows)
private def box27686_30_gram1087_run32 : Option (Grid 12) := box27686_30_gram1087_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1087_run32_eq : (box27686_30_gram1087_run0.bind (run row27686Orientation.signs 18 0x8641649086b996b898b661a590a39873817360729652605287a196718471973150314031)) = box27686_30_gram1087_run32 := by decide +kernel

private theorem box27686_30_gram1087_run : box27686_30_gram1085_right.bind (run row27686Orientation.signs 50 0x8641649086b996b898b661a590a39873817360729652605287a196718471973150314031a6218621762192a06450a94098402130321084a761a587a390a380a3a2738273527381732173a07350739543914387a175a1a4715471a371537143717031a621) = box27686_30_gram1087_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x8641649086b996b898b661a590a39873817360729652605287a196718471973150314031a6218621762192a06450a94098402130321084a761a587a390a380a3a2738273527381732173a07350739543914387a175a1a4715471a371537143717031a621 box27686_30_gram1087_run0_eq (box27686_30_gram1087_run32_eq)

def box27686_30_gram1087 : Tree 12 := .close 50 0x8641649086b996b898b661a590a39873817360729652605287a196718471973150314031a6218621762192a06450a94098402130321084a761a587a390a380a3a2738273527381732173a07350739543914387a175a1a4715471a371537143717031a621
private theorem box27686_30_gram1087_checked : box27686_30_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1085_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1087_run (by decide +kernel)

def box27686_30_gram1085 : Tree 12 := .split 31 0xa273a9402130321061a575a390a38173217387a1a621a9402130321061a590a3a27321734031a9402130321043a7957487a32173a073a371537143717031 1 7 (-57944773163348) box27686_30_gram1086 box27686_30_gram1087
private theorem box27686_30_gram1085_checked : box27686_30_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1084_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1085_run box27686_30_gram1085_left_eq box27686_30_gram1085_right_eq box27686_30_gram1086_checked box27686_30_gram1087_checked

private def box27686_30_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1084_right.bind (run row27686Orientation.signs 26 0x2173321061a5217363523210a2735273217332102173a9403210957475a390a3217353714031a940321043a72173a073a3717031))).map Grid.toRows)
private def box27686_30_gram1088_run0 : Option (Grid 12) := box27686_30_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1088_run0_eq : (box27686_30_gram1084_right.bind (run row27686Orientation.signs 26 0x2173321061a5217363523210a2735273217332102173a9403210957475a390a3217353714031a940321043a72173a073a3717031)) = box27686_30_gram1088_run0 := by decide +kernel

private theorem box27686_30_gram1088_run : box27686_30_gram1084_right.bind (run row27686Orientation.signs 26 0x2173321061a5217363523210a2735273217332102173a9403210957475a390a3217353714031a940321043a72173a073a3717031) = box27686_30_gram1088_run0 :=
  box27686_30_gram1088_run0_eq

private def box27686_30_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1088_run0 0 0 1 7 (-57944773163348) false).map Grid.toRows)
private def box27686_30_gram1088_left : Option (Grid 12) := box27686_30_gram1088_leftRows.map Grid.ofRows
private theorem box27686_30_gram1088_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1088_run0 0 0 1 7 (-57944773163348) false = box27686_30_gram1088_left := by decide +kernel

private def box27686_30_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1088_run0 0 0 1 7 (-57944773163348) true).map Grid.toRows)
private def box27686_30_gram1088_right : Option (Grid 12) := box27686_30_gram1088_rightRows.map Grid.ofRows
private theorem box27686_30_gram1088_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1088_run0 0 0 1 7 (-57944773163348) true = box27686_30_gram1088_right := by decide +kernel

private def box27686_30_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1088_left.bind (run row27686Orientation.signs 29 0x96b898b686a598738573965287a19671957153719731a62192a0a940981061a587a390a380a3a27352732173a073914375a1a37143717031a621))).map Grid.toRows)
private def box27686_30_gram1089_run0 : Option (Grid 12) := box27686_30_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1089_run0_eq : (box27686_30_gram1088_left.bind (run row27686Orientation.signs 29 0x96b898b686a598738573965287a19671957153719731a62192a0a940981061a587a390a380a3a27352732173a073914375a1a37143717031a621)) = box27686_30_gram1089_run0 := by decide +kernel

private theorem box27686_30_gram1089_run : box27686_30_gram1088_left.bind (run row27686Orientation.signs 29 0x96b898b686a598738573965287a19671957153719731a62192a0a940981061a587a390a380a3a27352732173a073914375a1a37143717031a621) = box27686_30_gram1089_run0 :=
  box27686_30_gram1089_run0_eq

def box27686_30_gram1089 : Tree 12 := .close 29 0x96b898b686a598738573965287a19671957153719731a62192a0a940981061a587a390a380a3a27352732173a073914375a1a37143717031a621
private theorem box27686_30_gram1089_checked : box27686_30_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1088_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1089_run (by decide +kernel)

private def box27686_30_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1088_right.bind (run row27686Orientation.signs 32 0x86b996b898b698738673965263529671637153719731762192a0a9409840321084a761a587a390a380a3a27352732173a07395439143763275a1a4715471a371537143717031a6213210))).map Grid.toRows)
private def box27686_30_gram1090_run0 : Option (Grid 12) := box27686_30_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1090_run0_eq : (box27686_30_gram1088_right.bind (run row27686Orientation.signs 32 0x86b996b898b698738673965263529671637153719731762192a0a9409840321084a761a587a390a380a3a27352732173a07395439143763275a1a4715471a371537143717031a6213210)) = box27686_30_gram1090_run0 := by decide +kernel

private def box27686_30_gram1090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1090_run0.bind (run row27686Orientation.signs 5 0x86b996b898b698738673))).map Grid.toRows)
private def box27686_30_gram1090_run32 : Option (Grid 12) := box27686_30_gram1090_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1090_run32_eq : (box27686_30_gram1090_run0.bind (run row27686Orientation.signs 5 0x86b996b898b698738673)) = box27686_30_gram1090_run32 := by decide +kernel

private theorem box27686_30_gram1090_run : box27686_30_gram1088_right.bind (run row27686Orientation.signs 37 0x86b996b898b698738673965263529671637153719731762192a0a9409840321084a761a587a390a380a3a27352732173a07395439143763275a1a4715471a371537143717031a6213210) = box27686_30_gram1090_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b698738673965263529671637153719731762192a0a9409840321084a761a587a390a380a3a27352732173a07395439143763275a1a4715471a371537143717031a6213210 box27686_30_gram1090_run0_eq (box27686_30_gram1090_run32_eq)

def box27686_30_gram1090 : Tree 12 := .close 37 0x86b996b898b698738673965263529671637153719731762192a0a9409840321084a761a587a390a380a3a27352732173a07395439143763275a1a4715471a371537143717031a6213210
private theorem box27686_30_gram1090_checked : box27686_30_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1088_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1090_run (by decide +kernel)

def box27686_30_gram1088 : Tree 12 := .split 26 0x2173321061a5217363523210a2735273217332102173a9403210957475a390a3217353714031a940321043a72173a073a3717031 1 7 (-57944773163348) box27686_30_gram1089 box27686_30_gram1090
private theorem box27686_30_gram1088_checked : box27686_30_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1084_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1088_run box27686_30_gram1088_left_eq box27686_30_gram1088_right_eq box27686_30_gram1089_checked box27686_30_gram1090_checked

def box27686_30_gram1084 : Tree 12 := .split 3 0x75a154a1a471 3 7 (15942756206754) box27686_30_gram1085 box27686_30_gram1088
private theorem box27686_30_gram1084_checked : box27686_30_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1080_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1084_run box27686_30_gram1084_left_eq box27686_30_gram1084_right_eq box27686_30_gram1085_checked box27686_30_gram1088_checked

def box27686_30_gram1080 : Tree 12 := .split 23 0x213032102173a65363522130321052732173765353712130321040312130632032102173607275a1437170313210 1 10 (126619635131724) box27686_30_gram1081 box27686_30_gram1084
theorem box27686_30_gram1080_checked : box27686_30_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1072_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1080_run box27686_30_gram1080_left_eq box27686_30_gram1080_right_eq box27686_30_gram1081_checked box27686_30_gram1084_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
