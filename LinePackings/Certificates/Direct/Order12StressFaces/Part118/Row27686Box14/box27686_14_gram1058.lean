module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1057_left.bind (run row27686Orientation.signs 6 0x63525273537175a154a1a471))).map Grid.toRows)
private def box27686_14_gram1058_run0 : Option (Grid 12) := box27686_14_gram1058_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1058_run0_eq : (box27686_14_gram1057_left.bind (run row27686Orientation.signs 6 0x63525273537175a154a1a471)) = box27686_14_gram1058_run0 := by decide +kernel

private theorem box27686_14_gram1058_run : box27686_14_gram1057_left.bind (run row27686Orientation.signs 6 0x63525273537175a154a1a471) = box27686_14_gram1058_run0 :=
  box27686_14_gram1058_run0_eq

private def box27686_14_gram1058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1058_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram1058_left : Option (Grid 12) := box27686_14_gram1058_leftRows.map Grid.ofRows
private theorem box27686_14_gram1058_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1058_run0 0 0 3 7 (51003243083561) false = box27686_14_gram1058_left := by decide +kernel

private def box27686_14_gram1058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1058_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram1058_right : Option (Grid 12) := box27686_14_gram1058_rightRows.map Grid.ofRows
private theorem box27686_14_gram1058_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1058_run0 0 0 3 7 (51003243083561) true = box27686_14_gram1058_right := by decide +kernel

private def box27686_14_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1058_left.bind (run row27686Orientation.signs 15 0x2130321061a5a6212130321061a5a27321732130321043a72173a653a371))).map Grid.toRows)
private def box27686_14_gram1059_run0 : Option (Grid 12) := box27686_14_gram1059_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1059_run0_eq : (box27686_14_gram1058_left.bind (run row27686Orientation.signs 15 0x2130321061a5a6212130321061a5a27321732130321043a72173a653a371)) = box27686_14_gram1059_run0 := by decide +kernel

private theorem box27686_14_gram1059_run : box27686_14_gram1058_left.bind (run row27686Orientation.signs 15 0x2130321061a5a6212130321061a5a27321732130321043a72173a653a371) = box27686_14_gram1059_run0 :=
  box27686_14_gram1059_run0_eq

private def box27686_14_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1059_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram1059_left : Option (Grid 12) := box27686_14_gram1059_leftRows.map Grid.ofRows
private theorem box27686_14_gram1059_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1059_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram1059_left := by decide +kernel

private def box27686_14_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1059_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram1059_right : Option (Grid 12) := box27686_14_gram1059_rightRows.map Grid.ofRows
private theorem box27686_14_gram1059_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1059_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram1059_right := by decide +kernel

private def box27686_14_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1059_left.bind (run row27686Orientation.signs 8 0x97319140403187a39143437170317621))).map Grid.toRows)
private def box27686_14_gram1060_run0 : Option (Grid 12) := box27686_14_gram1060_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1060_run0_eq : (box27686_14_gram1059_left.bind (run row27686Orientation.signs 8 0x97319140403187a39143437170317621)) = box27686_14_gram1060_run0 := by decide +kernel

private theorem box27686_14_gram1060_run : box27686_14_gram1059_left.bind (run row27686Orientation.signs 8 0x97319140403187a39143437170317621) = box27686_14_gram1060_run0 :=
  box27686_14_gram1060_run0_eq

private def box27686_14_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1060_run0 0 0 1 10 (125436713359414) false).map Grid.toRows)
private def box27686_14_gram1060_left : Option (Grid 12) := box27686_14_gram1060_leftRows.map Grid.ofRows
private theorem box27686_14_gram1060_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1060_run0 0 0 1 10 (125436713359414) false = box27686_14_gram1060_left := by decide +kernel

private def box27686_14_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1060_run0 0 0 1 10 (125436713359414) true).map Grid.toRows)
private def box27686_14_gram1060_right : Option (Grid 12) := box27686_14_gram1060_rightRows.map Grid.ofRows
private theorem box27686_14_gram1060_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1060_run0 0 0 1 10 (125436713359414) true = box27686_14_gram1060_right := by decide +kernel

private def box27686_14_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1060_left.bind (run row27686Orientation.signs 17 0x96b898b6967186717621984084a7617587a380a38173a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram1061_run0 : Option (Grid 12) := box27686_14_gram1061_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1061_run0_eq : (box27686_14_gram1060_left.bind (run row27686Orientation.signs 17 0x96b898b6967186717621984084a7617587a380a38173a073807387a175a1a471a371)) = box27686_14_gram1061_run0 := by decide +kernel

private theorem box27686_14_gram1061_run : box27686_14_gram1060_left.bind (run row27686Orientation.signs 17 0x96b898b6967186717621984084a7617587a380a38173a073807387a175a1a471a371) = box27686_14_gram1061_run0 :=
  box27686_14_gram1061_run0_eq

def box27686_14_gram1061 : Tree 12 := .close 17 0x96b898b6967186717621984084a7617587a380a38173a073807387a175a1a471a371
private theorem box27686_14_gram1061_checked : box27686_14_gram1061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1060_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1061_run (by decide +kernel)

private def box27686_14_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1060_right.bind (run row27686Orientation.signs 31 0xa273a263a653a382a632826186b963b996b8b39898b682a38273817396718671637153717621984084a7617587a380a3a273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram1062_run0 : Option (Grid 12) := box27686_14_gram1062_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1062_run0_eq : (box27686_14_gram1060_right.bind (run row27686Orientation.signs 31 0xa273a263a653a382a632826186b963b996b8b39898b682a38273817396718671637153717621984084a7617587a380a3a273a073807387a175a1a471a371)) = box27686_14_gram1062_run0 := by decide +kernel

private theorem box27686_14_gram1062_run : box27686_14_gram1060_right.bind (run row27686Orientation.signs 31 0xa273a263a653a382a632826186b963b996b8b39898b682a38273817396718671637153717621984084a7617587a380a3a273a073807387a175a1a471a371) = box27686_14_gram1062_run0 :=
  box27686_14_gram1062_run0_eq

def box27686_14_gram1062 : Tree 12 := .close 31 0xa273a263a653a382a632826186b963b996b8b39898b682a38273817396718671637153717621984084a7617587a380a3a273a073807387a175a1a471a371
private theorem box27686_14_gram1062_checked : box27686_14_gram1062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1060_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1062_run (by decide +kernel)

def box27686_14_gram1060 : Tree 12 := .split 8 0x97319140403187a39143437170317621 1 10 (125436713359414) box27686_14_gram1061 box27686_14_gram1062
private theorem box27686_14_gram1060_checked : box27686_14_gram1060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1059_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1060_run box27686_14_gram1060_left_eq box27686_14_gram1060_right_eq box27686_14_gram1061_checked box27686_14_gram1062_checked

private def box27686_14_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1059_right.bind (run row27686Orientation.signs 32 0xb1766175b76475a3b493b1939143a382b781b37153718261762164909640914043a7b1766475617587a375a3b193a273a382b781b381b193a2739143a3828732b38153718261403176216021321043a7b176b1756175b79487a375a3b783a273a382b162873253718261973176219140617575a3a2738273a38253718261403176212130321043a7617587a375a3a273a38253718261762121303210617575a3a273a38253718261762121303210617575a3a273827364a1867164715371a621762121303210617587a375a321735471a371537143717621))).map Grid.toRows)
private def box27686_14_gram1063_run0 : Option (Grid 12) := box27686_14_gram1063_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1063_run0_eq : (box27686_14_gram1059_right.bind (run row27686Orientation.signs 32 0xb1766175b76475a3b493b1939143a382b781b37153718261762164909640914043a7b1766475617587a375a3b193a273a382b781b381b193a2739143a3828732b38153718261403176216021321043a7b176b1756175b79487a375a3b783a273a382b162873253718261973176219140617575a3a2738273a38253718261403176212130321043a7617587a375a3a273a38253718261762121303210617575a3a273a38253718261762121303210617575a3a273827364a1867164715371a621762121303210617587a375a321735471a371537143717621)) = box27686_14_gram1063_run0 := by decide +kernel

private def box27686_14_gram1063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1063_run0.bind (run row27686Orientation.signs 32 0xb1766175b76475a3b493b1939143a382b781b37153718261762164909640914043a7b1766475617587a375a3b193a273a382b781b381b193a2739143a3828732b38153718261403176216021321043a7b176b1756175b79487a375a3b783a273a382b162873253718261973176219140617575a3a2738273a38253718261403176212130321043a7617587a375a3a273a382537182617621))).map Grid.toRows)
private def box27686_14_gram1063_run32 : Option (Grid 12) := box27686_14_gram1063_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1063_run32_eq : (box27686_14_gram1063_run0.bind (run row27686Orientation.signs 32 0xb1766175b76475a3b493b1939143a382b781b37153718261762164909640914043a7b1766475617587a375a3b193a273a382b781b381b193a2739143a3828732b38153718261403176216021321043a7b176b1756175b79487a375a3b783a273a382b162873253718261973176219140617575a3a2738273a38253718261403176212130321043a7617587a375a3a273a382537182617621)) = box27686_14_gram1063_run32 := by decide +kernel

private def box27686_14_gram1063_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1063_run32.bind (run row27686Orientation.signs 32 0xb1766175b76475a3b493b1939143a382b781b37153718261762164909640914043a7b1766475617587a375a3b193a273a382b781b381b193a2739143a3828732b38153718261403176216021321043a7b176b1756175b794))).map Grid.toRows)
private def box27686_14_gram1063_run64 : Option (Grid 12) := box27686_14_gram1063_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1063_run64_eq : (box27686_14_gram1063_run32.bind (run row27686Orientation.signs 32 0xb1766175b76475a3b493b1939143a382b781b37153718261762164909640914043a7b1766475617587a375a3b193a273a382b781b381b193a2739143a3828732b38153718261403176216021321043a7b176b1756175b794)) = box27686_14_gram1063_run64 := by decide +kernel

private def box27686_14_gram1063_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1063_run64.bind (run row27686Orientation.signs 12 0xb1766175b76475a3b493b1939143a382b781b37153718261))).map Grid.toRows)
private def box27686_14_gram1063_run96 : Option (Grid 12) := box27686_14_gram1063_run96Rows.map Grid.ofRows
private theorem box27686_14_gram1063_run96_eq : (box27686_14_gram1063_run64.bind (run row27686Orientation.signs 12 0xb1766175b76475a3b493b1939143a382b781b37153718261)) = box27686_14_gram1063_run96 := by decide +kernel

private theorem box27686_14_gram1063_run : box27686_14_gram1059_right.bind (run row27686Orientation.signs 108 0xb1766175b76475a3b493b1939143a382b781b37153718261762164909640914043a7b1766475617587a375a3b193a273a382b781b381b193a2739143a3828732b38153718261403176216021321043a7b176b1756175b79487a375a3b783a273a382b162873253718261973176219140617575a3a2738273a38253718261403176212130321043a7617587a375a3a273a38253718261762121303210617575a3a273a38253718261762121303210617575a3a273827364a1867164715371a621762121303210617587a375a321735471a371537143717621) = box27686_14_gram1063_run96 :=
  run_from_eq row27686Orientation.signs 32 76 0xb1766175b76475a3b493b1939143a382b781b37153718261762164909640914043a7b1766475617587a375a3b193a273a382b781b381b193a2739143a3828732b38153718261403176216021321043a7b176b1756175b79487a375a3b783a273a382b162873253718261973176219140617575a3a2738273a38253718261403176212130321043a7617587a375a3a273a38253718261762121303210617575a3a273a38253718261762121303210617575a3a273827364a1867164715371a621762121303210617587a375a321735471a371537143717621 box27686_14_gram1063_run0_eq (run_from_eq row27686Orientation.signs 32 44 0xb1766175b76475a3b493b1939143a382b781b37153718261762164909640914043a7b1766475617587a375a3b193a273a382b781b381b193a2739143a3828732b38153718261403176216021321043a7b176b1756175b79487a375a3b783a273a382b162873253718261973176219140617575a3a2738273a38253718261403176212130321043a7617587a375a3a273a382537182617621 box27686_14_gram1063_run32_eq (run_from_eq row27686Orientation.signs 32 12 0xb1766175b76475a3b493b1939143a382b781b37153718261762164909640914043a7b1766475617587a375a3b193a273a382b781b381b193a2739143a3828732b38153718261403176216021321043a7b176b1756175b794 box27686_14_gram1063_run64_eq (box27686_14_gram1063_run96_eq)))

def box27686_14_gram1063 : Tree 12 := .close 108 0xb1766175b76475a3b493b1939143a382b781b37153718261762164909640914043a7b1766475617587a375a3b193a273a382b781b381b193a2739143a3828732b38153718261403176216021321043a7b176b1756175b79487a375a3b783a273a382b162873253718261973176219140617575a3a2738273a38253718261403176212130321043a7617587a375a3a273a38253718261762121303210617575a3a273a38253718261762121303210617575a3a273827364a1867164715371a621762121303210617587a375a321735471a371537143717621
private theorem box27686_14_gram1063_checked : box27686_14_gram1063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1059_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1063_run (by decide +kernel)

def box27686_14_gram1059 : Tree 12 := .split 15 0x2130321061a5a6212130321061a5a27321732130321043a72173a653a371 1 7 (-32734854658264) box27686_14_gram1060 box27686_14_gram1063
private theorem box27686_14_gram1059_checked : box27686_14_gram1059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1058_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1059_run box27686_14_gram1059_left_eq box27686_14_gram1059_right_eq box27686_14_gram1060_checked box27686_14_gram1063_checked

private def box27686_14_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1058_right.bind (run row27686Orientation.signs 18 0x61a5a62161a5a6212130321061a5a6212130321043a761a5a974a2732173a6537653a371))).map Grid.toRows)
private def box27686_14_gram1064_run0 : Option (Grid 12) := box27686_14_gram1064_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1064_run0_eq : (box27686_14_gram1058_right.bind (run row27686Orientation.signs 18 0x61a5a62161a5a6212130321061a5a6212130321043a761a5a974a2732173a6537653a371)) = box27686_14_gram1064_run0 := by decide +kernel

private theorem box27686_14_gram1064_run : box27686_14_gram1058_right.bind (run row27686Orientation.signs 18 0x61a5a62161a5a6212130321061a5a6212130321043a761a5a974a2732173a6537653a371) = box27686_14_gram1064_run0 :=
  box27686_14_gram1064_run0_eq

private def box27686_14_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1064_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram1064_left : Option (Grid 12) := box27686_14_gram1064_leftRows.map Grid.ofRows
private theorem box27686_14_gram1064_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1064_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram1064_left := by decide +kernel

private def box27686_14_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1064_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram1064_right : Option (Grid 12) := box27686_14_gram1064_rightRows.map Grid.ofRows
private theorem box27686_14_gram1064_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1064_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram1064_right := by decide +kernel

private def box27686_14_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1064_left.bind (run row27686Orientation.signs 15 0x973191409574827353719731403187a39143a07275a1a371437170317621))).map Grid.toRows)
private def box27686_14_gram1065_run0 : Option (Grid 12) := box27686_14_gram1065_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1065_run0_eq : (box27686_14_gram1064_left.bind (run row27686Orientation.signs 15 0x973191409574827353719731403187a39143a07275a1a371437170317621)) = box27686_14_gram1065_run0 := by decide +kernel

private theorem box27686_14_gram1065_run : box27686_14_gram1064_left.bind (run row27686Orientation.signs 15 0x973191409574827353719731403187a39143a07275a1a371437170317621) = box27686_14_gram1065_run0 :=
  box27686_14_gram1065_run0_eq

private def box27686_14_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1065_run0 0 0 1 10 (125436713359414) false).map Grid.toRows)
private def box27686_14_gram1065_left : Option (Grid 12) := box27686_14_gram1065_leftRows.map Grid.ofRows
private theorem box27686_14_gram1065_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1065_run0 0 0 1 10 (125436713359414) false = box27686_14_gram1065_left := by decide +kernel

private def box27686_14_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1065_run0 0 0 1 10 (125436713359414) true).map Grid.toRows)
private def box27686_14_gram1065_right : Option (Grid 12) := box27686_14_gram1065_rightRows.map Grid.ofRows
private theorem box27686_14_gram1065_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1065_run0 0 0 1 10 (125436713359414) true = box27686_14_gram1065_right := by decide +kernel

private def box27686_14_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1065_left.bind (run row27686Orientation.signs 14 0x86b996b898b696718671984084a7617587a3807387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram1066_run0 : Option (Grid 12) := box27686_14_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1066_run0_eq : (box27686_14_gram1065_left.bind (run row27686Orientation.signs 14 0x86b996b898b696718671984084a7617587a3807387a175a1a471a371)) = box27686_14_gram1066_run0 := by decide +kernel

private theorem box27686_14_gram1066_run : box27686_14_gram1065_left.bind (run row27686Orientation.signs 14 0x86b996b898b696718671984084a7617587a3807387a175a1a471a371) = box27686_14_gram1066_run0 :=
  box27686_14_gram1066_run0_eq

def box27686_14_gram1066 : Tree 12 := .close 14 0x86b996b898b696718671984084a7617587a3807387a175a1a471a371
private theorem box27686_14_gram1066_checked : box27686_14_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1065_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1066_run (by decide +kernel)

private def box27686_14_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1065_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a685637585a375a3a983a3828261854186218490a940984086b996b898b6857381738073967154715371826170518621984084a7617587a382a380a3a2738173a073807350739753954387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_14_gram1067_run0 : Option (Grid 12) := box27686_14_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1067_run0_eq : (box27686_14_gram1065_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a685637585a375a3a983a3828261854186218490a940984086b996b898b6857381738073967154715371826170518621984084a7617587a382a380a3a2738173a073807350739753954387a175a154a182a1a471a371)) = box27686_14_gram1067_run0 := by decide +kernel

private def box27686_14_gram1067_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1067_run0.bind (run row27686Orientation.signs 14 0x63a996b898b6a685637585a375a3a983a3828261854186218490a940))).map Grid.toRows)
private def box27686_14_gram1067_run32 : Option (Grid 12) := box27686_14_gram1067_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1067_run32_eq : (box27686_14_gram1067_run0.bind (run row27686Orientation.signs 14 0x63a996b898b6a685637585a375a3a983a3828261854186218490a940)) = box27686_14_gram1067_run32 := by decide +kernel

private theorem box27686_14_gram1067_run : box27686_14_gram1065_right.bind (run row27686Orientation.signs 46 0x63a996b898b6a685637585a375a3a983a3828261854186218490a940984086b996b898b6857381738073967154715371826170518621984084a7617587a382a380a3a2738173a073807350739753954387a175a154a182a1a471a371) = box27686_14_gram1067_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63a996b898b6a685637585a375a3a983a3828261854186218490a940984086b996b898b6857381738073967154715371826170518621984084a7617587a382a380a3a2738173a073807350739753954387a175a154a182a1a471a371 box27686_14_gram1067_run0_eq (box27686_14_gram1067_run32_eq)

def box27686_14_gram1067 : Tree 12 := .close 46 0x63a996b898b6a685637585a375a3a983a3828261854186218490a940984086b996b898b6857381738073967154715371826170518621984084a7617587a382a380a3a2738173a073807350739753954387a175a154a182a1a471a371
private theorem box27686_14_gram1067_checked : box27686_14_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1065_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1067_run (by decide +kernel)

def box27686_14_gram1065 : Tree 12 := .split 15 0x973191409574827353719731403187a39143a07275a1a371437170317621 1 10 (125436713359414) box27686_14_gram1066 box27686_14_gram1067
private theorem box27686_14_gram1065_checked : box27686_14_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1064_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1065_run box27686_14_gram1065_left_eq box27686_14_gram1065_right_eq box27686_14_gram1066_checked box27686_14_gram1067_checked

private def box27686_14_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1064_right.bind (run row27686Orientation.signs 17 0x762160212130321040312130321043a76175217375a164715471a371437170317621))).map Grid.toRows)
private def box27686_14_gram1068_run0 : Option (Grid 12) := box27686_14_gram1068_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1068_run0_eq : (box27686_14_gram1064_right.bind (run row27686Orientation.signs 17 0x762160212130321040312130321043a76175217375a164715471a371437170317621)) = box27686_14_gram1068_run0 := by decide +kernel

private theorem box27686_14_gram1068_run : box27686_14_gram1064_right.bind (run row27686Orientation.signs 17 0x762160212130321040312130321043a76175217375a164715471a371437170317621) = box27686_14_gram1068_run0 :=
  box27686_14_gram1068_run0_eq

private def box27686_14_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1068_run0 0 0 1 10 (125436713359414) false).map Grid.toRows)
private def box27686_14_gram1068_left : Option (Grid 12) := box27686_14_gram1068_leftRows.map Grid.ofRows
private theorem box27686_14_gram1068_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1068_run0 0 0 1 10 (125436713359414) false = box27686_14_gram1068_left := by decide +kernel

private def box27686_14_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1068_run0 0 0 1 10 (125436713359414) true).map Grid.toRows)
private def box27686_14_gram1068_right : Option (Grid 12) := box27686_14_gram1068_rightRows.map Grid.ofRows
private theorem box27686_14_gram1068_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1068_run0 0 0 1 10 (125436713359414) true = box27686_14_gram1068_right := by decide +kernel

private def box27686_14_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1068_left.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6867163719840964084a76475617587a380a38173a07387a175a164a154a1a671a471a371a621))).map Grid.toRows)
private def box27686_14_gram1069_run0 : Option (Grid 12) := box27686_14_gram1069_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1069_run0_eq : (box27686_14_gram1068_left.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6867163719840964084a76475617587a380a38173a07387a175a164a154a1a671a471a371a621)) = box27686_14_gram1069_run0 := by decide +kernel

private theorem box27686_14_gram1069_run : box27686_14_gram1068_left.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6867163719840964084a76475617587a380a38173a07387a175a164a154a1a671a471a371a621) = box27686_14_gram1069_run0 :=
  box27686_14_gram1069_run0_eq

def box27686_14_gram1069 : Tree 12 := .close 23 0x63b996b8b39898b6867163719840964084a76475617587a380a38173a07387a175a164a154a1a671a471a371a621
private theorem box27686_14_gram1069_checked : box27686_14_gram1069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1068_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1069_run (by decide +kernel)

private def box27686_14_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1068_right.bind (run row27686Orientation.signs 27 0x7032326163b996b8b39898b6867198409640647581738073647140317621602184a743a7617587a387a175a164a154a1a671a471a371))).map Grid.toRows)
private def box27686_14_gram1070_run0 : Option (Grid 12) := box27686_14_gram1070_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1070_run0_eq : (box27686_14_gram1068_right.bind (run row27686Orientation.signs 27 0x7032326163b996b8b39898b6867198409640647581738073647140317621602184a743a7617587a387a175a164a154a1a671a471a371)) = box27686_14_gram1070_run0 := by decide +kernel

private theorem box27686_14_gram1070_run : box27686_14_gram1068_right.bind (run row27686Orientation.signs 27 0x7032326163b996b8b39898b6867198409640647581738073647140317621602184a743a7617587a387a175a164a154a1a671a471a371) = box27686_14_gram1070_run0 :=
  box27686_14_gram1070_run0_eq

def box27686_14_gram1070 : Tree 12 := .close 27 0x7032326163b996b8b39898b6867198409640647581738073647140317621602184a743a7617587a387a175a164a154a1a671a471a371
private theorem box27686_14_gram1070_checked : box27686_14_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1068_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1070_run (by decide +kernel)

def box27686_14_gram1068 : Tree 12 := .split 17 0x762160212130321040312130321043a76175217375a164715471a371437170317621 1 10 (125436713359414) box27686_14_gram1069 box27686_14_gram1070
private theorem box27686_14_gram1068_checked : box27686_14_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1064_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1068_run box27686_14_gram1068_left_eq box27686_14_gram1068_right_eq box27686_14_gram1069_checked box27686_14_gram1070_checked

def box27686_14_gram1064 : Tree 12 := .split 18 0x61a5a62161a5a6212130321061a5a6212130321043a761a5a974a2732173a6537653a371 1 7 (-32734854658264) box27686_14_gram1065 box27686_14_gram1068
private theorem box27686_14_gram1064_checked : box27686_14_gram1064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1058_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1064_run box27686_14_gram1064_left_eq box27686_14_gram1064_right_eq box27686_14_gram1065_checked box27686_14_gram1068_checked

def box27686_14_gram1058 : Tree 12 := .split 6 0x63525273537175a154a1a471 3 7 (51003243083561) box27686_14_gram1059 box27686_14_gram1064
theorem box27686_14_gram1058_checked : box27686_14_gram1058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1057_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1058_run box27686_14_gram1058_left_eq box27686_14_gram1058_right_eq box27686_14_gram1059_checked box27686_14_gram1064_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
