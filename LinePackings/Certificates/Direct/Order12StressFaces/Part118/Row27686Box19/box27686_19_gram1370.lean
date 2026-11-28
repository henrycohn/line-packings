module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1369_left.bind (run row27686Orientation.signs 11 0x6372765332106372537121303210217375a1a4712130))).map Grid.toRows)
private def box27686_19_gram1370_run0 : Option (Grid 12) := box27686_19_gram1370_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1370_run0_eq : (box27686_19_gram1369_left.bind (run row27686Orientation.signs 11 0x6372765332106372537121303210217375a1a4712130)) = box27686_19_gram1370_run0 := by decide +kernel

private theorem box27686_19_gram1370_run : box27686_19_gram1369_left.bind (run row27686Orientation.signs 11 0x6372765332106372537121303210217375a1a4712130) = box27686_19_gram1370_run0 :=
  box27686_19_gram1370_run0_eq

private def box27686_19_gram1370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1370_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram1370_left : Option (Grid 12) := box27686_19_gram1370_leftRows.map Grid.ofRows
private theorem box27686_19_gram1370_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1370_run0 0 0 3 7 (52854312531021) false = box27686_19_gram1370_left := by decide +kernel

private def box27686_19_gram1370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1370_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram1370_right : Option (Grid 12) := box27686_19_gram1370_rightRows.map Grid.ofRows
private theorem box27686_19_gram1370_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1370_run0 0 0 3 7 (52854312531021) true = box27686_19_gram1370_right := by decide +kernel

private def box27686_19_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1370_left.bind (run row27686Orientation.signs 29 0x61a5213032102173a6212130321061a5a2732173a6212130321061a5a6212130321061a5a2732173a65363522130321043a752732173a3715371))).map Grid.toRows)
private def box27686_19_gram1371_run0 : Option (Grid 12) := box27686_19_gram1371_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1371_run0_eq : (box27686_19_gram1370_left.bind (run row27686Orientation.signs 29 0x61a5213032102173a6212130321061a5a2732173a6212130321061a5a6212130321061a5a2732173a65363522130321043a752732173a3715371)) = box27686_19_gram1371_run0 := by decide +kernel

private theorem box27686_19_gram1371_run : box27686_19_gram1370_left.bind (run row27686Orientation.signs 29 0x61a5213032102173a6212130321061a5a2732173a6212130321061a5a6212130321061a5a2732173a65363522130321043a752732173a3715371) = box27686_19_gram1371_run0 :=
  box27686_19_gram1371_run0_eq

private def box27686_19_gram1371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1371_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram1371_left : Option (Grid 12) := box27686_19_gram1371_leftRows.map Grid.ofRows
private theorem box27686_19_gram1371_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1371_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1371_left := by decide +kernel

private def box27686_19_gram1371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1371_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram1371_right : Option (Grid 12) := box27686_19_gram1371_rightRows.map Grid.ofRows
private theorem box27686_19_gram1371_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1371_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1371_right := by decide +kernel

private def box27686_19_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1371_left.bind (run row27686Orientation.signs 10 0x97319140403187a39143a072a371437170317621))).map Grid.toRows)
private def box27686_19_gram1372_run0 : Option (Grid 12) := box27686_19_gram1372_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1372_run0_eq : (box27686_19_gram1371_left.bind (run row27686Orientation.signs 10 0x97319140403187a39143a072a371437170317621)) = box27686_19_gram1372_run0 := by decide +kernel

private theorem box27686_19_gram1372_run : box27686_19_gram1371_left.bind (run row27686Orientation.signs 10 0x97319140403187a39143a072a371437170317621) = box27686_19_gram1372_run0 :=
  box27686_19_gram1372_run0_eq

private def box27686_19_gram1372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1372_run0 0 0 1 10 (126988630292871) false).map Grid.toRows)
private def box27686_19_gram1372_left : Option (Grid 12) := box27686_19_gram1372_leftRows.map Grid.ofRows
private theorem box27686_19_gram1372_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1372_run0 0 0 1 10 (126988630292871) false = box27686_19_gram1372_left := by decide +kernel

private def box27686_19_gram1372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1372_run0 0 0 1 10 (126988630292871) true).map Grid.toRows)
private def box27686_19_gram1372_right : Option (Grid 12) := box27686_19_gram1372_rightRows.map Grid.ofRows
private theorem box27686_19_gram1372_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1372_run0 0 0 1 10 (126988630292871) true = box27686_19_gram1372_right := by decide +kernel

private def box27686_19_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1372_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a685637585a375a3a9838573a38296718261854186218490a940984086b996b898b681738073914396715471537140318621984084a743a76175a97487a382a380a3a2738273a073807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_19_gram1373_run0 : Option (Grid 12) := box27686_19_gram1373_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1373_run0_eq : (box27686_19_gram1372_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a685637585a375a3a9838573a38296718261854186218490a940984086b996b898b681738073914396715471537140318621984084a743a76175a97487a382a380a3a2738273a073807387a175a182a1a471a371)) = box27686_19_gram1373_run0 := by decide +kernel

private def box27686_19_gram1373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1373_run0.bind (run row27686Orientation.signs 13 0x63a996b898b6a685637585a375a3a9838573a382967182618541))).map Grid.toRows)
private def box27686_19_gram1373_run32 : Option (Grid 12) := box27686_19_gram1373_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1373_run32_eq : (box27686_19_gram1373_run0.bind (run row27686Orientation.signs 13 0x63a996b898b6a685637585a375a3a9838573a382967182618541)) = box27686_19_gram1373_run32 := by decide +kernel

private theorem box27686_19_gram1373_run : box27686_19_gram1372_left.bind (run row27686Orientation.signs 45 0x63a996b898b6a685637585a375a3a9838573a38296718261854186218490a940984086b996b898b681738073914396715471537140318621984084a743a76175a97487a382a380a3a2738273a073807387a175a182a1a471a371) = box27686_19_gram1373_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63a996b898b6a685637585a375a3a9838573a38296718261854186218490a940984086b996b898b681738073914396715471537140318621984084a743a76175a97487a382a380a3a2738273a073807387a175a182a1a471a371 box27686_19_gram1373_run0_eq (box27686_19_gram1373_run32_eq)

def box27686_19_gram1373 : Tree 12 := .close 45 0x63a996b898b6a685637585a375a3a9838573a38296718261854186218490a940984086b996b898b681738073914396715471537140318621984084a743a76175a97487a382a380a3a2738273a073807387a175a182a1a471a371
private theorem box27686_19_gram1373_checked : box27686_19_gram1373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1372_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1373_run (by decide +kernel)

private def box27686_19_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1372_right.bind (run row27686Orientation.signs 4 0x617587a175a1a471))).map Grid.toRows)
private def box27686_19_gram1374_run0 : Option (Grid 12) := box27686_19_gram1374_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1374_run0_eq : (box27686_19_gram1372_right.bind (run row27686Orientation.signs 4 0x617587a175a1a471)) = box27686_19_gram1374_run0 := by decide +kernel

private theorem box27686_19_gram1374_run : box27686_19_gram1372_right.bind (run row27686Orientation.signs 4 0x617587a175a1a471) = box27686_19_gram1374_run0 :=
  box27686_19_gram1374_run0_eq

private def box27686_19_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1374_run0 0 0 3 7 (46907084466528) false).map Grid.toRows)
private def box27686_19_gram1374_left : Option (Grid 12) := box27686_19_gram1374_leftRows.map Grid.ofRows
private theorem box27686_19_gram1374_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1374_run0 0 0 3 7 (46907084466528) false = box27686_19_gram1374_left := by decide +kernel

private def box27686_19_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1374_run0 0 0 3 7 (46907084466528) true).map Grid.toRows)
private def box27686_19_gram1374_right : Option (Grid 12) := box27686_19_gram1374_rightRows.map Grid.ofRows
private theorem box27686_19_gram1374_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1374_run0 0 0 3 7 (46907084466528) true = box27686_19_gram1374_right := by decide +kernel

private def box27686_19_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1374_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6605264a196718621984086b998b6617582a3a2738273527381732173807382a1967186719731762198402130321084a787a380a32173a073807350739143a371537143717031))).map Grid.toRows)
private def box27686_19_gram1375_run0 : Option (Grid 12) := box27686_19_gram1375_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1375_run0_eq : (box27686_19_gram1374_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6605264a196718621984086b998b6617582a3a2738273527381732173807382a1967186719731762198402130321084a787a380a32173a073807350739143a371537143717031)) = box27686_19_gram1375_run0 := by decide +kernel

private def box27686_19_gram1375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1375_run0.bind (run row27686Orientation.signs 9 0x6431649063b996b8b39898b6605264a19671))).map Grid.toRows)
private def box27686_19_gram1375_run32 : Option (Grid 12) := box27686_19_gram1375_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1375_run32_eq : (box27686_19_gram1375_run0.bind (run row27686Orientation.signs 9 0x6431649063b996b8b39898b6605264a19671)) = box27686_19_gram1375_run32 := by decide +kernel

private theorem box27686_19_gram1375_run : box27686_19_gram1374_left.bind (run row27686Orientation.signs 41 0x6431649063b996b8b39898b6605264a196718621984086b998b6617582a3a2738273527381732173807382a1967186719731762198402130321084a787a380a32173a073807350739143a371537143717031) = box27686_19_gram1375_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x6431649063b996b8b39898b6605264a196718621984086b998b6617582a3a2738273527381732173807382a1967186719731762198402130321084a787a380a32173a073807350739143a371537143717031 box27686_19_gram1375_run0_eq (box27686_19_gram1375_run32_eq)

def box27686_19_gram1375 : Tree 12 := .close 41 0x6431649063b996b8b39898b6605264a196718621984086b998b6617582a3a2738273527381732173807382a1967186719731762198402130321084a787a380a32173a073807350739143a371537143717031
private theorem box27686_19_gram1375_checked : box27686_19_gram1375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1374_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1375_run (by decide +kernel)

private def box27686_19_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1374_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b998b6617582a3a2738273817321738073914382a1967186719731403176219840321084a743a787a380a32173a0738073a371))).map Grid.toRows)
private def box27686_19_gram1376_run0 : Option (Grid 12) := box27686_19_gram1376_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1376_run0_eq : (box27686_19_gram1374_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b998b6617582a3a2738273817321738073914382a1967186719731403176219840321084a743a787a380a32173a0738073a371)) = box27686_19_gram1376_run0 := by decide +kernel

private def box27686_19_gram1376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1376_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_19_gram1376_run32 : Option (Grid 12) := box27686_19_gram1376_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1376_run32_eq : (box27686_19_gram1376_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_19_gram1376_run32 := by decide +kernel

private theorem box27686_19_gram1376_run : box27686_19_gram1374_right.bind (run row27686Orientation.signs 35 0x63b996b8b39898b69671637186217621984086b998b6617582a3a2738273817321738073914382a1967186719731403176219840321084a743a787a380a32173a0738073a371) = box27686_19_gram1376_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b69671637186217621984086b998b6617582a3a2738273817321738073914382a1967186719731403176219840321084a743a787a380a32173a0738073a371 box27686_19_gram1376_run0_eq (box27686_19_gram1376_run32_eq)

def box27686_19_gram1376 : Tree 12 := .close 35 0x63b996b8b39898b69671637186217621984086b998b6617582a3a2738273817321738073914382a1967186719731403176219840321084a743a787a380a32173a0738073a371
private theorem box27686_19_gram1376_checked : box27686_19_gram1376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1374_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1376_run (by decide +kernel)

def box27686_19_gram1374 : Tree 12 := .split 4 0x617587a175a1a471 3 7 (46907084466528) box27686_19_gram1375 box27686_19_gram1376
private theorem box27686_19_gram1374_checked : box27686_19_gram1374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1372_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1374_run box27686_19_gram1374_left_eq box27686_19_gram1374_right_eq box27686_19_gram1375_checked box27686_19_gram1376_checked

def box27686_19_gram1372 : Tree 12 := .split 10 0x97319140403187a39143a072a371437170317621 1 10 (126988630292871) box27686_19_gram1373 box27686_19_gram1374
private theorem box27686_19_gram1372_checked : box27686_19_gram1372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1371_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1372_run box27686_19_gram1372_left_eq box27686_19_gram1372_right_eq box27686_19_gram1373_checked box27686_19_gram1374_checked

private def box27686_19_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1371_right.bind (run row27686Orientation.signs 20 0x70326471762160212130321061752173403176212130321043a787a3217375a15471a37143717031))).map Grid.toRows)
private def box27686_19_gram1377_run0 : Option (Grid 12) := box27686_19_gram1377_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1377_run0_eq : (box27686_19_gram1371_right.bind (run row27686Orientation.signs 20 0x70326471762160212130321061752173403176212130321043a787a3217375a15471a37143717031)) = box27686_19_gram1377_run0 := by decide +kernel

private theorem box27686_19_gram1377_run : box27686_19_gram1371_right.bind (run row27686Orientation.signs 20 0x70326471762160212130321061752173403176212130321043a787a3217375a15471a37143717031) = box27686_19_gram1377_run0 :=
  box27686_19_gram1377_run0_eq

private def box27686_19_gram1377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1377_run0 0 0 1 10 (126988630292871) false).map Grid.toRows)
private def box27686_19_gram1377_left : Option (Grid 12) := box27686_19_gram1377_leftRows.map Grid.ofRows
private theorem box27686_19_gram1377_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1377_run0 0 0 1 10 (126988630292871) false = box27686_19_gram1377_left := by decide +kernel

private def box27686_19_gram1377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1377_run0 0 0 1 10 (126988630292871) true).map Grid.toRows)
private def box27686_19_gram1377_right : Option (Grid 12) := box27686_19_gram1377_rightRows.map Grid.ofRows
private theorem box27686_19_gram1377_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1377_run0 0 0 1 10 (126988630292871) true = box27686_19_gram1377_right := by decide +kernel

private def box27686_19_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1377_left.bind (run row27686Orientation.signs 32 0x7632763163b996b8b39898b686719840964096b898b664758173807384a2867164716371826142318621762160219840964084a76475617587a382a380a3a2738273a073807387a175a164a154a1a471a371a621))).map Grid.toRows)
private def box27686_19_gram1378_run0 : Option (Grid 12) := box27686_19_gram1378_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1378_run0_eq : (box27686_19_gram1377_left.bind (run row27686Orientation.signs 32 0x7632763163b996b8b39898b686719840964096b898b664758173807384a2867164716371826142318621762160219840964084a76475617587a382a380a3a2738273a073807387a175a164a154a1a471a371a621)) = box27686_19_gram1378_run0 := by decide +kernel

private def box27686_19_gram1378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1378_run0.bind (run row27686Orientation.signs 10 0x7632763163b996b8b39898b686719840964096b8))).map Grid.toRows)
private def box27686_19_gram1378_run32 : Option (Grid 12) := box27686_19_gram1378_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1378_run32_eq : (box27686_19_gram1378_run0.bind (run row27686Orientation.signs 10 0x7632763163b996b8b39898b686719840964096b8)) = box27686_19_gram1378_run32 := by decide +kernel

private theorem box27686_19_gram1378_run : box27686_19_gram1377_left.bind (run row27686Orientation.signs 42 0x7632763163b996b8b39898b686719840964096b898b664758173807384a2867164716371826142318621762160219840964084a76475617587a382a380a3a2738273a073807387a175a164a154a1a471a371a621) = box27686_19_gram1378_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x7632763163b996b8b39898b686719840964096b898b664758173807384a2867164716371826142318621762160219840964084a76475617587a382a380a3a2738273a073807387a175a164a154a1a471a371a621 box27686_19_gram1378_run0_eq (box27686_19_gram1378_run32_eq)

def box27686_19_gram1378 : Tree 12 := .close 42 0x7632763163b996b8b39898b686719840964096b898b664758173807384a2867164716371826142318621762160219840964084a76475617587a382a380a3a2738273a073807387a175a164a154a1a471a371a621
private theorem box27686_19_gram1378_checked : box27686_19_gram1378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1377_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1378_run (by decide +kernel)

private def box27686_19_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1377_right.bind (run row27686Orientation.signs 17 0x9731914064756471537140317621602143a7617587a387a175a164a154a1a371a621))).map Grid.toRows)
private def box27686_19_gram1379_run0 : Option (Grid 12) := box27686_19_gram1379_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1379_run0_eq : (box27686_19_gram1377_right.bind (run row27686Orientation.signs 17 0x9731914064756471537140317621602143a7617587a387a175a164a154a1a371a621)) = box27686_19_gram1379_run0 := by decide +kernel

private theorem box27686_19_gram1379_run : box27686_19_gram1377_right.bind (run row27686Orientation.signs 17 0x9731914064756471537140317621602143a7617587a387a175a164a154a1a371a621) = box27686_19_gram1379_run0 :=
  box27686_19_gram1379_run0_eq

private def box27686_19_gram1379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1379_run0 0 0 3 7 (46907084466528) false).map Grid.toRows)
private def box27686_19_gram1379_left : Option (Grid 12) := box27686_19_gram1379_leftRows.map Grid.ofRows
private theorem box27686_19_gram1379_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1379_run0 0 0 3 7 (46907084466528) false = box27686_19_gram1379_left := by decide +kernel

private def box27686_19_gram1379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1379_run0 0 0 3 7 (46907084466528) true).map Grid.toRows)
private def box27686_19_gram1379_right : Option (Grid 12) := box27686_19_gram1379_rightRows.map Grid.ofRows
private theorem box27686_19_gram1379_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1379_run0 0 0 3 7 (46907084466528) true = box27686_19_gram1379_right := by decide +kernel

private def box27686_19_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1379_left.bind (run row27686Orientation.signs 32 0xb764b4936493b7637632b781b371637163b9b39898b6b176b193b783b781b381867196403210b17664756175b79475a390a3b1938173985395439143b16253719731403176216021a9402130321043a76175a974957487a375a3b78385732173a073a0727032a371))).map Grid.toRows)
private def box27686_19_gram1380_run0 : Option (Grid 12) := box27686_19_gram1380_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1380_run0_eq : (box27686_19_gram1379_left.bind (run row27686Orientation.signs 32 0xb764b4936493b7637632b781b371637163b9b39898b6b176b193b783b781b381867196403210b17664756175b79475a390a3b1938173985395439143b16253719731403176216021a9402130321043a76175a974957487a375a3b78385732173a073a0727032a371)) = box27686_19_gram1380_run0 := by decide +kernel

private def box27686_19_gram1380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1380_run0.bind (run row27686Orientation.signs 20 0xb764b4936493b7637632b781b371637163b9b39898b6b176b193b783b781b381867196403210b176))).map Grid.toRows)
private def box27686_19_gram1380_run32 : Option (Grid 12) := box27686_19_gram1380_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1380_run32_eq : (box27686_19_gram1380_run0.bind (run row27686Orientation.signs 20 0xb764b4936493b7637632b781b371637163b9b39898b6b176b193b783b781b381867196403210b176)) = box27686_19_gram1380_run32 := by decide +kernel

private theorem box27686_19_gram1380_run : box27686_19_gram1379_left.bind (run row27686Orientation.signs 52 0xb764b4936493b7637632b781b371637163b9b39898b6b176b193b783b781b381867196403210b17664756175b79475a390a3b1938173985395439143b16253719731403176216021a9402130321043a76175a974957487a375a3b78385732173a073a0727032a371) = box27686_19_gram1380_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb764b4936493b7637632b781b371637163b9b39898b6b176b193b783b781b381867196403210b17664756175b79475a390a3b1938173985395439143b16253719731403176216021a9402130321043a76175a974957487a375a3b78385732173a073a0727032a371 box27686_19_gram1380_run0_eq (box27686_19_gram1380_run32_eq)

def box27686_19_gram1380 : Tree 12 := .close 52 0xb764b4936493b7637632b781b371637163b9b39898b6b176b193b783b781b381867196403210b17664756175b79475a390a3b1938173985395439143b16253719731403176216021a9402130321043a76175a974957487a375a3b78385732173a073a0727032a371
private theorem box27686_19_gram1380_checked : box27686_19_gram1380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1379_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1380_run (by decide +kernel)

private def box27686_19_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1379_right.bind (run row27686Orientation.signs 32 0xb265b593b283b571b371b176b19382735273b781b3817621b17661a5b794b19387a19731a6213210b39898b6957481739853975395439143b16282a186715341762196402130321043a7957487a3b7838573a2732173a3714371))).map Grid.toRows)
private def box27686_19_gram1381_run0 : Option (Grid 12) := box27686_19_gram1381_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1381_run0_eq : (box27686_19_gram1379_right.bind (run row27686Orientation.signs 32 0xb265b593b283b571b371b176b19382735273b781b3817621b17661a5b794b19387a19731a6213210b39898b6957481739853975395439143b16282a186715341762196402130321043a7957487a3b7838573a2732173a3714371)) = box27686_19_gram1381_run0 := by decide +kernel

private def box27686_19_gram1381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1381_run0.bind (run row27686Orientation.signs 13 0xb265b593b283b571b371b176b19382735273b781b3817621b176))).map Grid.toRows)
private def box27686_19_gram1381_run32 : Option (Grid 12) := box27686_19_gram1381_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1381_run32_eq : (box27686_19_gram1381_run0.bind (run row27686Orientation.signs 13 0xb265b593b283b571b371b176b19382735273b781b3817621b176)) = box27686_19_gram1381_run32 := by decide +kernel

private theorem box27686_19_gram1381_run : box27686_19_gram1379_right.bind (run row27686Orientation.signs 45 0xb265b593b283b571b371b176b19382735273b781b3817621b17661a5b794b19387a19731a6213210b39898b6957481739853975395439143b16282a186715341762196402130321043a7957487a3b7838573a2732173a3714371) = box27686_19_gram1381_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb265b593b283b571b371b176b19382735273b781b3817621b17661a5b794b19387a19731a6213210b39898b6957481739853975395439143b16282a186715341762196402130321043a7957487a3b7838573a2732173a3714371 box27686_19_gram1381_run0_eq (box27686_19_gram1381_run32_eq)

def box27686_19_gram1381 : Tree 12 := .close 45 0xb265b593b283b571b371b176b19382735273b781b3817621b17661a5b794b19387a19731a6213210b39898b6957481739853975395439143b16282a186715341762196402130321043a7957487a3b7838573a2732173a3714371
private theorem box27686_19_gram1381_checked : box27686_19_gram1381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1379_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1381_run (by decide +kernel)

def box27686_19_gram1379 : Tree 12 := .split 17 0x9731914064756471537140317621602143a7617587a387a175a164a154a1a371a621 3 7 (46907084466528) box27686_19_gram1380 box27686_19_gram1381
private theorem box27686_19_gram1379_checked : box27686_19_gram1379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1377_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1379_run box27686_19_gram1379_left_eq box27686_19_gram1379_right_eq box27686_19_gram1380_checked box27686_19_gram1381_checked

def box27686_19_gram1377 : Tree 12 := .split 20 0x70326471762160212130321061752173403176212130321043a787a3217375a15471a37143717031 1 10 (126988630292871) box27686_19_gram1378 box27686_19_gram1379
private theorem box27686_19_gram1377_checked : box27686_19_gram1377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1371_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1377_run box27686_19_gram1377_left_eq box27686_19_gram1377_right_eq box27686_19_gram1378_checked box27686_19_gram1379_checked

def box27686_19_gram1371 : Tree 12 := .split 29 0x61a5213032102173a6212130321061a5a2732173a6212130321061a5a6212130321061a5a2732173a65363522130321043a752732173a3715371 1 7 (-35337628032461) box27686_19_gram1372 box27686_19_gram1377
private theorem box27686_19_gram1371_checked : box27686_19_gram1371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1370_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1371_run box27686_19_gram1371_left_eq box27686_19_gram1371_right_eq box27686_19_gram1372_checked box27686_19_gram1377_checked

private def box27686_19_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1370_right.bind (run row27686Orientation.signs 11 0x3210527321732130321021732130321043a72173a371))).map Grid.toRows)
private def box27686_19_gram1382_run0 : Option (Grid 12) := box27686_19_gram1382_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1382_run0_eq : (box27686_19_gram1370_right.bind (run row27686Orientation.signs 11 0x3210527321732130321021732130321043a72173a371)) = box27686_19_gram1382_run0 := by decide +kernel

private theorem box27686_19_gram1382_run : box27686_19_gram1370_right.bind (run row27686Orientation.signs 11 0x3210527321732130321021732130321043a72173a371) = box27686_19_gram1382_run0 :=
  box27686_19_gram1382_run0_eq

private def box27686_19_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1382_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram1382_left : Option (Grid 12) := box27686_19_gram1382_leftRows.map Grid.ofRows
private theorem box27686_19_gram1382_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1382_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1382_left := by decide +kernel

private def box27686_19_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1382_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram1382_right : Option (Grid 12) := box27686_19_gram1382_rightRows.map Grid.ofRows
private theorem box27686_19_gram1382_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1382_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1382_right := by decide +kernel

private def box27686_19_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1382_left.bind (run row27686Orientation.signs 30 0x61a5a62161a5217376536352a621321061a5a27352732173a621321061a5a2732173a653635253714031321052732173a07275a1a371537143717031))).map Grid.toRows)
private def box27686_19_gram1383_run0 : Option (Grid 12) := box27686_19_gram1383_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1383_run0_eq : (box27686_19_gram1382_left.bind (run row27686Orientation.signs 30 0x61a5a62161a5217376536352a621321061a5a27352732173a621321061a5a2732173a653635253714031321052732173a07275a1a371537143717031)) = box27686_19_gram1383_run0 := by decide +kernel

private theorem box27686_19_gram1383_run : box27686_19_gram1382_left.bind (run row27686Orientation.signs 30 0x61a5a62161a5217376536352a621321061a5a27352732173a621321061a5a2732173a653635253714031321052732173a07275a1a371537143717031) = box27686_19_gram1383_run0 :=
  box27686_19_gram1383_run0_eq

private def box27686_19_gram1383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1383_run0 0 0 1 10 (126988630292871) false).map Grid.toRows)
private def box27686_19_gram1383_left : Option (Grid 12) := box27686_19_gram1383_leftRows.map Grid.ofRows
private theorem box27686_19_gram1383_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1383_run0 0 0 1 10 (126988630292871) false = box27686_19_gram1383_left := by decide +kernel

private def box27686_19_gram1383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1383_run0 0 0 1 10 (126988630292871) true).map Grid.toRows)
private def box27686_19_gram1383_right : Option (Grid 12) := box27686_19_gram1383_rightRows.map Grid.ofRows
private theorem box27686_19_gram1383_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1383_run0 0 0 1 10 (126988630292871) true = box27686_19_gram1383_right := by decide +kernel

private def box27686_19_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1383_left.bind (run row27686Orientation.signs 32 0x6490648086b996b884a798b687a3a3826052873282618621984086b996b884a798b6849387a196718261645197315031862198406175827352738173807350739143547153714031762184a743a7617587a387a175a1a4716471a3717621))).map Grid.toRows)
private def box27686_19_gram1384_run0 : Option (Grid 12) := box27686_19_gram1384_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1384_run0_eq : (box27686_19_gram1383_left.bind (run row27686Orientation.signs 32 0x6490648086b996b884a798b687a3a3826052873282618621984086b996b884a798b6849387a196718261645197315031862198406175827352738173807350739143547153714031762184a743a7617587a387a175a1a4716471a3717621)) = box27686_19_gram1384_run0 := by decide +kernel

private def box27686_19_gram1384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1384_run0.bind (run row27686Orientation.signs 15 0x6490648086b996b884a798b687a3a3826052873282618621984086b996b8))).map Grid.toRows)
private def box27686_19_gram1384_run32 : Option (Grid 12) := box27686_19_gram1384_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1384_run32_eq : (box27686_19_gram1384_run0.bind (run row27686Orientation.signs 15 0x6490648086b996b884a798b687a3a3826052873282618621984086b996b8)) = box27686_19_gram1384_run32 := by decide +kernel

private theorem box27686_19_gram1384_run : box27686_19_gram1383_left.bind (run row27686Orientation.signs 47 0x6490648086b996b884a798b687a3a3826052873282618621984086b996b884a798b6849387a196718261645197315031862198406175827352738173807350739143547153714031762184a743a7617587a387a175a1a4716471a3717621) = box27686_19_gram1384_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x6490648086b996b884a798b687a3a3826052873282618621984086b996b884a798b6849387a196718261645197315031862198406175827352738173807350739143547153714031762184a743a7617587a387a175a1a4716471a3717621 box27686_19_gram1384_run0_eq (box27686_19_gram1384_run32_eq)

def box27686_19_gram1384 : Tree 12 := .close 47 0x6490648086b996b884a798b687a3a3826052873282618621984086b996b884a798b6849387a196718261645197315031862198406175827352738173807350739143547153714031762184a743a7617587a387a175a1a4716471a3717621
private theorem box27686_19_gram1384_checked : box27686_19_gram1384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1383_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1384_run (by decide +kernel)

private def box27686_19_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1383_right.bind (run row27686Orientation.signs 14 0x217387a132a06175a2738173a07387a187a375a182a1a471a3717621))).map Grid.toRows)
private def box27686_19_gram1385_run0 : Option (Grid 12) := box27686_19_gram1385_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1385_run0_eq : (box27686_19_gram1383_right.bind (run row27686Orientation.signs 14 0x217387a132a06175a2738173a07387a187a375a182a1a471a3717621)) = box27686_19_gram1385_run0 := by decide +kernel

private theorem box27686_19_gram1385_run : box27686_19_gram1383_right.bind (run row27686Orientation.signs 14 0x217387a132a06175a2738173a07387a187a375a182a1a471a3717621) = box27686_19_gram1385_run0 :=
  box27686_19_gram1385_run0_eq

private def box27686_19_gram1385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1385_run0 0 0 3 7 (58801540595514) false).map Grid.toRows)
private def box27686_19_gram1385_left : Option (Grid 12) := box27686_19_gram1385_leftRows.map Grid.ofRows
private theorem box27686_19_gram1385_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1385_run0 0 0 3 7 (58801540595514) false = box27686_19_gram1385_left := by decide +kernel

private def box27686_19_gram1385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1385_run0 0 0 3 7 (58801540595514) true).map Grid.toRows)
private def box27686_19_gram1385_right : Option (Grid 12) := box27686_19_gram1385_rightRows.map Grid.ofRows
private theorem box27686_19_gram1385_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1385_run0 0 0 3 7 (58801540595514) true = box27686_19_gram1385_right := by decide +kernel

private def box27686_19_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1385_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a3828732967182618621762186b996b898b66175a27382738173217387a182a1967197318621762132a0984084a7617587a382a3a273827381732173a07380739143a072a371437170317621))).map Grid.toRows)
private def box27686_19_gram1386_run0 : Option (Grid 12) := box27686_19_gram1386_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1386_run0_eq : (box27686_19_gram1385_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a3828732967182618621762186b996b898b66175a27382738173217387a182a1967197318621762132a0984084a7617587a382a3a273827381732173a07380739143a072a371437170317621)) = box27686_19_gram1386_run0 := by decide +kernel

private def box27686_19_gram1386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1386_run0.bind (run row27686Orientation.signs 11 0x409884a798b687a380a3a38287329671826186217621))).map Grid.toRows)
private def box27686_19_gram1386_run32 : Option (Grid 12) := box27686_19_gram1386_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1386_run32_eq : (box27686_19_gram1386_run0.bind (run row27686Orientation.signs 11 0x409884a798b687a380a3a38287329671826186217621)) = box27686_19_gram1386_run32 := by decide +kernel

private theorem box27686_19_gram1386_run : box27686_19_gram1385_left.bind (run row27686Orientation.signs 43 0x409884a798b687a380a3a3828732967182618621762186b996b898b66175a27382738173217387a182a1967197318621762132a0984084a7617587a382a3a273827381732173a07380739143a072a371437170317621) = box27686_19_gram1386_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409884a798b687a380a3a3828732967182618621762186b996b898b66175a27382738173217387a182a1967197318621762132a0984084a7617587a382a3a273827381732173a07380739143a072a371437170317621 box27686_19_gram1386_run0_eq (box27686_19_gram1386_run32_eq)

def box27686_19_gram1386 : Tree 12 := .close 43 0x409884a798b687a380a3a3828732967182618621762186b996b898b66175a27382738173217387a182a1967197318621762132a0984084a7617587a382a3a273827381732173a07380739143a072a371437170317621
private theorem box27686_19_gram1386_checked : box27686_19_gram1386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1385_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1386_run (by decide +kernel)

private def box27686_19_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1385_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b66175827381732173967197318621762132a0984084a7617587a382a3a273827381732173a07380739143a072a371437170317621))).map Grid.toRows)
private def box27686_19_gram1387_run0 : Option (Grid 12) := box27686_19_gram1387_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1387_run0_eq : (box27686_19_gram1385_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b66175827381732173967197318621762132a0984084a7617587a382a3a273827381732173a07380739143a072a371437170317621)) = box27686_19_gram1387_run0 := by decide +kernel

private theorem box27686_19_gram1387_run : box27686_19_gram1385_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b66175827381732173967197318621762132a0984084a7617587a382a3a273827381732173a07380739143a072a371437170317621) = box27686_19_gram1387_run0 :=
  box27686_19_gram1387_run0_eq

def box27686_19_gram1387 : Tree 12 := .close 32 0x81628132826186b996b898b66175827381732173967197318621762132a0984084a7617587a382a3a273827381732173a07380739143a072a371437170317621
private theorem box27686_19_gram1387_checked : box27686_19_gram1387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1385_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1387_run (by decide +kernel)

def box27686_19_gram1385 : Tree 12 := .split 14 0x217387a132a06175a2738173a07387a187a375a182a1a471a3717621 3 7 (58801540595514) box27686_19_gram1386 box27686_19_gram1387
private theorem box27686_19_gram1385_checked : box27686_19_gram1385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1383_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1385_run box27686_19_gram1385_left_eq box27686_19_gram1385_right_eq box27686_19_gram1386_checked box27686_19_gram1387_checked

def box27686_19_gram1383 : Tree 12 := .split 30 0x61a5a62161a5217376536352a621321061a5a27352732173a621321061a5a2732173a653635253714031321052732173a07275a1a371537143717031 1 10 (126988630292871) box27686_19_gram1384 box27686_19_gram1385
private theorem box27686_19_gram1383_checked : box27686_19_gram1383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1382_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1383_run box27686_19_gram1383_left_eq box27686_19_gram1383_right_eq box27686_19_gram1384_checked box27686_19_gram1385_checked

private def box27686_19_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1382_right.bind (run row27686Orientation.signs 22 0x762121303210617576212130321040312130321043a761a52173a6537653635275a15471a371537143717031))).map Grid.toRows)
private def box27686_19_gram1388_run0 : Option (Grid 12) := box27686_19_gram1388_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1388_run0_eq : (box27686_19_gram1382_right.bind (run row27686Orientation.signs 22 0x762121303210617576212130321040312130321043a761a52173a6537653635275a15471a371537143717031)) = box27686_19_gram1388_run0 := by decide +kernel

private theorem box27686_19_gram1388_run : box27686_19_gram1382_right.bind (run row27686Orientation.signs 22 0x762121303210617576212130321040312130321043a761a52173a6537653635275a15471a371537143717031) = box27686_19_gram1388_run0 :=
  box27686_19_gram1388_run0_eq

private def box27686_19_gram1388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1388_run0 0 0 1 10 (126988630292871) false).map Grid.toRows)
private def box27686_19_gram1388_left : Option (Grid 12) := box27686_19_gram1388_leftRows.map Grid.ofRows
private theorem box27686_19_gram1388_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1388_run0 0 0 1 10 (126988630292871) false = box27686_19_gram1388_left := by decide +kernel

private def box27686_19_gram1388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1388_run0 0 0 1 10 (126988630292871) true).map Grid.toRows)
private def box27686_19_gram1388_right : Option (Grid 12) := box27686_19_gram1388_rightRows.map Grid.ofRows
private theorem box27686_19_gram1388_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1388_run0 0 0 1 10 (126988630292871) true = box27686_19_gram1388_right := by decide +kernel

private def box27686_19_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1388_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b3766375b7837632964086b963b996b8b39898b66490984096b884a798b687a18671984096b884a798b68173807387a186719840964084a7647581738073605287a1503164a552738173a671647163715371a621617587a3507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_19_gram1389_run0 : Option (Grid 12) := box27686_19_gram1389_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1389_run0_eq : (box27686_19_gram1388_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b3766375b7837632964086b963b996b8b39898b66490984096b884a798b687a18671984096b884a798b68173807387a186719840964084a7647581738073605287a1503164a552738173a671647163715371a621617587a3507387a175a154a1a471a371)) = box27686_19_gram1389_run0 := by decide +kernel

private def box27686_19_gram1389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1389_run0.bind (run row27686Orientation.signs 21 0x63b996b898b6b3766375b7837632964086b963b996b8b39898b66490984096b884a798b687a186719840))).map Grid.toRows)
private def box27686_19_gram1389_run32 : Option (Grid 12) := box27686_19_gram1389_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1389_run32_eq : (box27686_19_gram1389_run0.bind (run row27686Orientation.signs 21 0x63b996b898b6b3766375b7837632964086b963b996b8b39898b66490984096b884a798b687a186719840)) = box27686_19_gram1389_run32 := by decide +kernel

private theorem box27686_19_gram1389_run : box27686_19_gram1388_left.bind (run row27686Orientation.signs 53 0x63b996b898b6b3766375b7837632964086b963b996b8b39898b66490984096b884a798b687a18671984096b884a798b68173807387a186719840964084a7647581738073605287a1503164a552738173a671647163715371a621617587a3507387a175a154a1a471a371) = box27686_19_gram1389_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b898b6b3766375b7837632964086b963b996b8b39898b66490984096b884a798b687a18671984096b884a798b68173807387a186719840964084a7647581738073605287a1503164a552738173a671647163715371a621617587a3507387a175a154a1a471a371 box27686_19_gram1389_run0_eq (box27686_19_gram1389_run32_eq)

def box27686_19_gram1389 : Tree 12 := .close 53 0x63b996b898b6b3766375b7837632964086b963b996b8b39898b66490984096b884a798b687a18671984096b884a798b68173807387a186719840964084a7647581738073605287a1503164a552738173a671647163715371a621617587a3507387a175a154a1a471a371
private theorem box27686_19_gram1389_checked : box27686_19_gram1389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1388_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1389_run (by decide +kernel)

private def box27686_19_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1388_right.bind (run row27686Orientation.signs 9 0x91435341403143a7a27387a175a154a1a371))).map Grid.toRows)
private def box27686_19_gram1390_run0 : Option (Grid 12) := box27686_19_gram1390_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1390_run0_eq : (box27686_19_gram1388_right.bind (run row27686Orientation.signs 9 0x91435341403143a7a27387a175a154a1a371)) = box27686_19_gram1390_run0 := by decide +kernel

private theorem box27686_19_gram1390_run : box27686_19_gram1388_right.bind (run row27686Orientation.signs 9 0x91435341403143a7a27387a175a154a1a371) = box27686_19_gram1390_run0 :=
  box27686_19_gram1390_run0_eq

private def box27686_19_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1390_run0 0 0 3 7 (58801540595514) false).map Grid.toRows)
private def box27686_19_gram1390_left : Option (Grid 12) := box27686_19_gram1390_leftRows.map Grid.ofRows
private theorem box27686_19_gram1390_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1390_run0 0 0 3 7 (58801540595514) false = box27686_19_gram1390_left := by decide +kernel

private def box27686_19_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1390_run0 0 0 3 7 (58801540595514) true).map Grid.toRows)
private def box27686_19_gram1390_right : Option (Grid 12) := box27686_19_gram1390_rightRows.map Grid.ofRows
private theorem box27686_19_gram1390_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1390_run0 0 0 3 7 (58801540595514) true = box27686_19_gram1390_right := by decide +kernel

private def box27686_19_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1390_left.bind (run row27686Orientation.signs 32 0xb386b37686a5637585a375a3a673a382763263718261321086b963b996b8b39898b6b7819671973186217621984021303210617582a390a38573a27382738173807397539543914382a14031762132a0a9402130321084a743a7b794a974957487a3a2732173a073a072a371537197317031))).map Grid.toRows)
private def box27686_19_gram1391_run0 : Option (Grid 12) := box27686_19_gram1391_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1391_run0_eq : (box27686_19_gram1390_left.bind (run row27686Orientation.signs 32 0xb386b37686a5637585a375a3a673a382763263718261321086b963b996b8b39898b6b7819671973186217621984021303210617582a390a38573a27382738173807397539543914382a14031762132a0a9402130321084a743a7b794a974957487a3a2732173a073a072a371537197317031)) = box27686_19_gram1391_run0 := by decide +kernel

private def box27686_19_gram1391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1391_run0.bind (run row27686Orientation.signs 25 0xb386b37686a5637585a375a3a673a382763263718261321086b963b996b8b39898b6b7819671973186217621984021303210))).map Grid.toRows)
private def box27686_19_gram1391_run32 : Option (Grid 12) := box27686_19_gram1391_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1391_run32_eq : (box27686_19_gram1391_run0.bind (run row27686Orientation.signs 25 0xb386b37686a5637585a375a3a673a382763263718261321086b963b996b8b39898b6b7819671973186217621984021303210)) = box27686_19_gram1391_run32 := by decide +kernel

private theorem box27686_19_gram1391_run : box27686_19_gram1390_left.bind (run row27686Orientation.signs 57 0xb386b37686a5637585a375a3a673a382763263718261321086b963b996b8b39898b6b7819671973186217621984021303210617582a390a38573a27382738173807397539543914382a14031762132a0a9402130321084a743a7b794a974957487a3a2732173a073a072a371537197317031) = box27686_19_gram1391_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb386b37686a5637585a375a3a673a382763263718261321086b963b996b8b39898b6b7819671973186217621984021303210617582a390a38573a27382738173807397539543914382a14031762132a0a9402130321084a743a7b794a974957487a3a2732173a073a072a371537197317031 box27686_19_gram1391_run0_eq (box27686_19_gram1391_run32_eq)

def box27686_19_gram1391 : Tree 12 := .close 57 0xb386b37686a5637585a375a3a673a382763263718261321086b963b996b8b39898b6b7819671973186217621984021303210617582a390a38573a27382738173807397539543914382a14031762132a0a9402130321084a743a7b794a974957487a3a2732173a073a072a371537197317031
private theorem box27686_19_gram1391_checked : box27686_19_gram1391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1390_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1391_run (by decide +kernel)

private def box27686_19_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1390_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b696718671637197317621984084a7617587a380a3817321739143a372762132a043a787a3a2732173a0738073a072a37143717031))).map Grid.toRows)
private def box27686_19_gram1392_run0 : Option (Grid 12) := box27686_19_gram1392_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1392_run0_eq : (box27686_19_gram1390_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b696718671637197317621984084a7617587a380a3817321739143a372762132a043a787a3a2732173a0738073a072a37143717031)) = box27686_19_gram1392_run0 := by decide +kernel

private theorem box27686_19_gram1392_run : box27686_19_gram1390_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b696718671637197317621984084a7617587a380a3817321739143a372762132a043a787a3a2732173a0738073a072a37143717031) = box27686_19_gram1392_run0 :=
  box27686_19_gram1392_run0_eq

def box27686_19_gram1392 : Tree 12 := .close 30 0x63b996b8b39898b696718671637197317621984084a7617587a380a3817321739143a372762132a043a787a3a2732173a0738073a072a37143717031
private theorem box27686_19_gram1392_checked : box27686_19_gram1392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1390_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1392_run (by decide +kernel)

def box27686_19_gram1390 : Tree 12 := .split 9 0x91435341403143a7a27387a175a154a1a371 3 7 (58801540595514) box27686_19_gram1391 box27686_19_gram1392
private theorem box27686_19_gram1390_checked : box27686_19_gram1390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1388_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1390_run box27686_19_gram1390_left_eq box27686_19_gram1390_right_eq box27686_19_gram1391_checked box27686_19_gram1392_checked

def box27686_19_gram1388 : Tree 12 := .split 22 0x762121303210617576212130321040312130321043a761a52173a6537653635275a15471a371537143717031 1 10 (126988630292871) box27686_19_gram1389 box27686_19_gram1390
private theorem box27686_19_gram1388_checked : box27686_19_gram1388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1382_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1388_run box27686_19_gram1388_left_eq box27686_19_gram1388_right_eq box27686_19_gram1389_checked box27686_19_gram1390_checked

def box27686_19_gram1382 : Tree 12 := .split 11 0x3210527321732130321021732130321043a72173a371 1 7 (-35337628032461) box27686_19_gram1383 box27686_19_gram1388
private theorem box27686_19_gram1382_checked : box27686_19_gram1382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1370_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1382_run box27686_19_gram1382_left_eq box27686_19_gram1382_right_eq box27686_19_gram1383_checked box27686_19_gram1388_checked

def box27686_19_gram1370 : Tree 12 := .split 11 0x6372765332106372537121303210217375a1a4712130 3 7 (52854312531021) box27686_19_gram1371 box27686_19_gram1382
theorem box27686_19_gram1370_checked : box27686_19_gram1370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1369_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1370_run box27686_19_gram1370_left_eq box27686_19_gram1370_right_eq box27686_19_gram1371_checked box27686_19_gram1382_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
