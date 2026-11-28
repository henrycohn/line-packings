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
private def box27686_19_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1369_right.bind (run row27686Orientation.signs 10 0x32102173637221303210a974217375a1a4712130))).map Grid.toRows)
private def box27686_19_gram1393_run0 : Option (Grid 12) := box27686_19_gram1393_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1393_run0_eq : (box27686_19_gram1369_right.bind (run row27686Orientation.signs 10 0x32102173637221303210a974217375a1a4712130)) = box27686_19_gram1393_run0 := by decide +kernel

private theorem box27686_19_gram1393_run : box27686_19_gram1369_right.bind (run row27686Orientation.signs 10 0x32102173637221303210a974217375a1a4712130) = box27686_19_gram1393_run0 :=
  box27686_19_gram1393_run0_eq

private def box27686_19_gram1393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1393_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram1393_left : Option (Grid 12) := box27686_19_gram1393_leftRows.map Grid.ofRows
private theorem box27686_19_gram1393_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1393_run0 0 0 3 7 (52854312531021) false = box27686_19_gram1393_left := by decide +kernel

private def box27686_19_gram1393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1393_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram1393_right : Option (Grid 12) := box27686_19_gram1393_rightRows.map Grid.ofRows
private theorem box27686_19_gram1393_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1393_run0 0 0 3 7 (52854312531021) true = box27686_19_gram1393_right := by decide +kernel

private def box27686_19_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1393_left.bind (run row27686Orientation.signs 13 0x2130321061a5a653765363522130321043a752732173a3715371))).map Grid.toRows)
private def box27686_19_gram1394_run0 : Option (Grid 12) := box27686_19_gram1394_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1394_run0_eq : (box27686_19_gram1393_left.bind (run row27686Orientation.signs 13 0x2130321061a5a653765363522130321043a752732173a3715371)) = box27686_19_gram1394_run0 := by decide +kernel

private theorem box27686_19_gram1394_run : box27686_19_gram1393_left.bind (run row27686Orientation.signs 13 0x2130321061a5a653765363522130321043a752732173a3715371) = box27686_19_gram1394_run0 :=
  box27686_19_gram1394_run0_eq

private def box27686_19_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1394_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram1394_left : Option (Grid 12) := box27686_19_gram1394_leftRows.map Grid.ofRows
private theorem box27686_19_gram1394_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1394_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1394_left := by decide +kernel

private def box27686_19_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1394_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram1394_right : Option (Grid 12) := box27686_19_gram1394_rightRows.map Grid.ofRows
private theorem box27686_19_gram1394_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1394_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1394_right := by decide +kernel

private def box27686_19_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1394_left.bind (run row27686Orientation.signs 29 0x32a0a9402130617590a3a27364715371a051762132a0a940a27350732130617575a35371403132a075a3a273a073a072a3715371437170317621))).map Grid.toRows)
private def box27686_19_gram1395_run0 : Option (Grid 12) := box27686_19_gram1395_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1395_run0_eq : (box27686_19_gram1394_left.bind (run row27686Orientation.signs 29 0x32a0a9402130617590a3a27364715371a051762132a0a940a27350732130617575a35371403132a075a3a273a073a072a3715371437170317621)) = box27686_19_gram1395_run0 := by decide +kernel

private theorem box27686_19_gram1395_run : box27686_19_gram1394_left.bind (run row27686Orientation.signs 29 0x32a0a9402130617590a3a27364715371a051762132a0a940a27350732130617575a35371403132a075a3a273a073a072a3715371437170317621) = box27686_19_gram1395_run0 :=
  box27686_19_gram1395_run0_eq

private def box27686_19_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1395_run0 0 0 1 10 (149622328250007) false).map Grid.toRows)
private def box27686_19_gram1395_left : Option (Grid 12) := box27686_19_gram1395_leftRows.map Grid.ofRows
private theorem box27686_19_gram1395_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1395_run0 0 0 1 10 (149622328250007) false = box27686_19_gram1395_left := by decide +kernel

private def box27686_19_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1395_run0 0 0 1 10 (149622328250007) true).map Grid.toRows)
private def box27686_19_gram1395_right : Option (Grid 12) := box27686_19_gram1395_rightRows.map Grid.ofRows
private theorem box27686_19_gram1395_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1395_run0 0 0 1 10 (149622328250007) true = box27686_19_gram1395_right := by decide +kernel

private def box27686_19_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1395_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_19_gram1396_run0 : Option (Grid 12) := box27686_19_gram1396_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1396_run0_eq : (box27686_19_gram1395_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_19_gram1396_run0 := by decide +kernel

private theorem box27686_19_gram1396_run : box27686_19_gram1395_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_19_gram1396_run0 :=
  box27686_19_gram1396_run0_eq

private def box27686_19_gram1396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1396_run0 0 0 3 7 (46907084466528) false).map Grid.toRows)
private def box27686_19_gram1396_left : Option (Grid 12) := box27686_19_gram1396_leftRows.map Grid.ofRows
private theorem box27686_19_gram1396_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1396_run0 0 0 3 7 (46907084466528) false = box27686_19_gram1396_left := by decide +kernel

private def box27686_19_gram1396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1396_run0 0 0 3 7 (46907084466528) true).map Grid.toRows)
private def box27686_19_gram1396_right : Option (Grid 12) := box27686_19_gram1396_rightRows.map Grid.ofRows
private theorem box27686_19_gram1396_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1396_run0 0 0 3 7 (46907084466528) true = box27686_19_gram1396_right := by decide +kernel

private def box27686_19_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1396_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b193b1627632b781637163b9b39898b6b296b193b16296718621762186b9b39898b6b29661a521739853954382a19671547153719731a6218621762192a032a091406175b794957475a390a38573a2738273817321735471537197314031762132a0a9402130321087a375a3a2732173a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1397_run0 : Option (Grid 12) := box27686_19_gram1397_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1397_run0_eq : (box27686_19_gram1396_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b193b1627632b781637163b9b39898b6b296b193b16296718621762186b9b39898b6b29661a521739853954382a19671547153719731a6218621762192a032a091406175b794957475a390a38573a2738273817321735471537197314031762132a0a9402130321087a375a3a2732173a0739143a072a371537143717031)) = box27686_19_gram1397_run0 := by decide +kernel

private def box27686_19_gram1397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1397_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b193b1627632b781637163b9b39898b6b296b193b16296718621762186b9b39898b6b29661a521739853954382a19671547153719731a6218621762192a0))).map Grid.toRows)
private def box27686_19_gram1397_run32 : Option (Grid 12) := box27686_19_gram1397_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1397_run32_eq : (box27686_19_gram1397_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b193b1627632b781637163b9b39898b6b296b193b16296718621762186b9b39898b6b29661a521739853954382a19671547153719731a6218621762192a0)) = box27686_19_gram1397_run32 := by decide +kernel

private def box27686_19_gram1397_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1397_run32.bind (run row27686Orientation.signs 2 0x81b6b176))).map Grid.toRows)
private def box27686_19_gram1397_run64 : Option (Grid 12) := box27686_19_gram1397_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1397_run64_eq : (box27686_19_gram1397_run32.bind (run row27686Orientation.signs 2 0x81b6b176)) = box27686_19_gram1397_run64 := by decide +kernel

private theorem box27686_19_gram1397_run : box27686_19_gram1396_left.bind (run row27686Orientation.signs 66 0x81b6b1766175b193b1627632b781637163b9b39898b6b296b193b16296718621762186b9b39898b6b29661a521739853954382a19671547153719731a6218621762192a032a091406175b794957475a390a38573a2738273817321735471537197314031762132a0a9402130321087a375a3a2732173a0739143a072a371537143717031) = box27686_19_gram1397_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x81b6b1766175b193b1627632b781637163b9b39898b6b296b193b16296718621762186b9b39898b6b29661a521739853954382a19671547153719731a6218621762192a032a091406175b794957475a390a38573a2738273817321735471537197314031762132a0a9402130321087a375a3a2732173a0739143a072a371537143717031 box27686_19_gram1397_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x81b6b1766175b193b1627632b781637163b9b39898b6b296b193b16296718621762186b9b39898b6b29661a521739853954382a19671547153719731a6218621762192a0 box27686_19_gram1397_run32_eq (box27686_19_gram1397_run64_eq))

def box27686_19_gram1397 : Tree 12 := .close 66 0x81b6b1766175b193b1627632b781637163b9b39898b6b296b193b16296718621762186b9b39898b6b29661a521739853954382a19671547153719731a6218621762192a032a091406175b794957475a390a38573a2738273817321735471537197314031762132a0a9402130321087a375a3a2732173a0739143a072a371537143717031
private theorem box27686_19_gram1397_checked : box27686_19_gram1397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1396_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1397_run (by decide +kernel)

private def box27686_19_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1396_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a6737632b781637163b9b39898b6862186b998b661a5b794b19382738173217398a2b16296719731a6218621762192a032a0a9409140b39898b6b29661a587a390a3a273827381732173a07398a2a37287a196719731a6218621762192a032a0a940914061a5a273827381732173a37282a14031a62132a087a390a3a2732173a0739143a072a37143717031))).map Grid.toRows)
private def box27686_19_gram1398_run0 : Option (Grid 12) := box27686_19_gram1398_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1398_run0_eq : (box27686_19_gram1396_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a6737632b781637163b9b39898b6862186b998b661a5b794b19382738173217398a2b16296719731a6218621762192a032a0a9409140b39898b6b29661a587a390a3a273827381732173a07398a2a37287a196719731a6218621762192a032a0a940914061a5a273827381732173a37282a14031a62132a087a390a3a2732173a0739143a072a37143717031)) = box27686_19_gram1398_run0 := by decide +kernel

private def box27686_19_gram1398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1398_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a6737632b781637163b9b39898b6862186b998b661a5b794b19382738173217398a2b16296719731a6218621762192a032a0a9409140b39898b6b29661a587a390a3a273827381732173a073))).map Grid.toRows)
private def box27686_19_gram1398_run32 : Option (Grid 12) := box27686_19_gram1398_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1398_run32_eq : (box27686_19_gram1398_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a6737632b781637163b9b39898b6862186b998b661a5b794b19382738173217398a2b16296719731a6218621762192a032a0a9409140b39898b6b29661a587a390a3a273827381732173a073)) = box27686_19_gram1398_run32 := by decide +kernel

private def box27686_19_gram1398_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1398_run32.bind (run row27686Orientation.signs 10 0x81b6b17661a5b193a6737632b781637163b9b398))).map Grid.toRows)
private def box27686_19_gram1398_run64 : Option (Grid 12) := box27686_19_gram1398_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1398_run64_eq : (box27686_19_gram1398_run32.bind (run row27686Orientation.signs 10 0x81b6b17661a5b193a6737632b781637163b9b398)) = box27686_19_gram1398_run64 := by decide +kernel

private theorem box27686_19_gram1398_run : box27686_19_gram1396_right.bind (run row27686Orientation.signs 74 0x81b6b17661a5b193a6737632b781637163b9b39898b6862186b998b661a5b794b19382738173217398a2b16296719731a6218621762192a032a0a9409140b39898b6b29661a587a390a3a273827381732173a07398a2a37287a196719731a6218621762192a032a0a940914061a5a273827381732173a37282a14031a62132a087a390a3a2732173a0739143a072a37143717031) = box27686_19_gram1398_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x81b6b17661a5b193a6737632b781637163b9b39898b6862186b998b661a5b794b19382738173217398a2b16296719731a6218621762192a032a0a9409140b39898b6b29661a587a390a3a273827381732173a07398a2a37287a196719731a6218621762192a032a0a940914061a5a273827381732173a37282a14031a62132a087a390a3a2732173a0739143a072a37143717031 box27686_19_gram1398_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x81b6b17661a5b193a6737632b781637163b9b39898b6862186b998b661a5b794b19382738173217398a2b16296719731a6218621762192a032a0a9409140b39898b6b29661a587a390a3a273827381732173a073 box27686_19_gram1398_run32_eq (box27686_19_gram1398_run64_eq))

def box27686_19_gram1398 : Tree 12 := .close 74 0x81b6b17661a5b193a6737632b781637163b9b39898b6862186b998b661a5b794b19382738173217398a2b16296719731a6218621762192a032a0a9409140b39898b6b29661a587a390a3a273827381732173a07398a2a37287a196719731a6218621762192a032a0a940914061a5a273827381732173a37282a14031a62132a087a390a3a2732173a0739143a072a37143717031
private theorem box27686_19_gram1398_checked : box27686_19_gram1398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1396_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1398_run (by decide +kernel)

def box27686_19_gram1396 : Tree 12 := .split 1 0x87a1 3 7 (46907084466528) box27686_19_gram1397 box27686_19_gram1398
private theorem box27686_19_gram1396_checked : box27686_19_gram1396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1395_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1396_run box27686_19_gram1396_left_eq box27686_19_gram1396_right_eq box27686_19_gram1397_checked box27686_19_gram1398_checked

private def box27686_19_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1395_right.bind (run row27686Orientation.signs 32 0xa96596a395a3a693a963a653a382956253718261634192a032a06490a940964086b963b996b8b39821a798b661a575a390a3a27382735273217398a296a281a282a164715371a62186217621602192a032a06490a940964021a76475617575a390a3a27382738173217387a182a15371a0317621602132a0a9402130321081a721a7617587a375a390a3a27387a164a154a1a471a371a031a621))).map Grid.toRows)
private def box27686_19_gram1399_run0 : Option (Grid 12) := box27686_19_gram1399_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1399_run0_eq : (box27686_19_gram1395_right.bind (run row27686Orientation.signs 32 0xa96596a395a3a693a963a653a382956253718261634192a032a06490a940964086b963b996b8b39821a798b661a575a390a3a27382735273217398a296a281a282a164715371a62186217621602192a032a06490a940964021a76475617575a390a3a27382738173217387a182a15371a0317621602132a0a9402130321081a721a7617587a375a390a3a27387a164a154a1a471a371a031a621)) = box27686_19_gram1399_run0 := by decide +kernel

private def box27686_19_gram1399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1399_run0.bind (run row27686Orientation.signs 32 0xa96596a395a3a693a963a653a382956253718261634192a032a06490a940964086b963b996b8b39821a798b661a575a390a3a27382735273217398a296a281a282a164715371a62186217621602192a032a06490a940964021a7))).map Grid.toRows)
private def box27686_19_gram1399_run32 : Option (Grid 12) := box27686_19_gram1399_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1399_run32_eq : (box27686_19_gram1399_run0.bind (run row27686Orientation.signs 32 0xa96596a395a3a693a963a653a382956253718261634192a032a06490a940964086b963b996b8b39821a798b661a575a390a3a27382735273217398a296a281a282a164715371a62186217621602192a032a06490a940964021a7)) = box27686_19_gram1399_run32 := by decide +kernel

private def box27686_19_gram1399_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1399_run32.bind (run row27686Orientation.signs 13 0xa96596a395a3a693a963a653a382956253718261634192a032a0))).map Grid.toRows)
private def box27686_19_gram1399_run64 : Option (Grid 12) := box27686_19_gram1399_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1399_run64_eq : (box27686_19_gram1399_run32.bind (run row27686Orientation.signs 13 0xa96596a395a3a693a963a653a382956253718261634192a032a0)) = box27686_19_gram1399_run64 := by decide +kernel

private theorem box27686_19_gram1399_run : box27686_19_gram1395_right.bind (run row27686Orientation.signs 77 0xa96596a395a3a693a963a653a382956253718261634192a032a06490a940964086b963b996b8b39821a798b661a575a390a3a27382735273217398a296a281a282a164715371a62186217621602192a032a06490a940964021a76475617575a390a3a27382738173217387a182a15371a0317621602132a0a9402130321081a721a7617587a375a390a3a27387a164a154a1a471a371a031a621) = box27686_19_gram1399_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0xa96596a395a3a693a963a653a382956253718261634192a032a06490a940964086b963b996b8b39821a798b661a575a390a3a27382735273217398a296a281a282a164715371a62186217621602192a032a06490a940964021a76475617575a390a3a27382738173217387a182a15371a0317621602132a0a9402130321081a721a7617587a375a390a3a27387a164a154a1a471a371a031a621 box27686_19_gram1399_run0_eq (run_from_eq row27686Orientation.signs 32 13 0xa96596a395a3a693a963a653a382956253718261634192a032a06490a940964086b963b996b8b39821a798b661a575a390a3a27382735273217398a296a281a282a164715371a62186217621602192a032a06490a940964021a7 box27686_19_gram1399_run32_eq (box27686_19_gram1399_run64_eq))

def box27686_19_gram1399 : Tree 12 := .close 77 0xa96596a395a3a693a963a653a382956253718261634192a032a06490a940964086b963b996b8b39821a798b661a575a390a3a27382735273217398a296a281a282a164715371a62186217621602192a032a06490a940964021a76475617575a390a3a27382738173217387a182a15371a0317621602132a0a9402130321081a721a7617587a375a390a3a27387a164a154a1a471a371a031a621
private theorem box27686_19_gram1399_checked : box27686_19_gram1399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1395_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1399_run (by decide +kernel)

def box27686_19_gram1395 : Tree 12 := .split 29 0x32a0a9402130617590a3a27364715371a051762132a0a940a27350732130617575a35371403132a075a3a273a073a072a3715371437170317621 1 10 (149622328250007) box27686_19_gram1396 box27686_19_gram1399
private theorem box27686_19_gram1395_checked : box27686_19_gram1395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1394_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1395_run box27686_19_gram1395_left_eq box27686_19_gram1395_right_eq box27686_19_gram1396_checked box27686_19_gram1399_checked

private def box27686_19_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1394_right.bind (run row27686Orientation.signs 32 0xb176b193b781b371b176b794b193b162b781973176219140213032106175b38475a3b193217391435371403176212130321084a743a7617587a375a3217387a1a471a371537143717621))).map Grid.toRows)
private def box27686_19_gram1400_run0 : Option (Grid 12) := box27686_19_gram1400_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1400_run0_eq : (box27686_19_gram1394_right.bind (run row27686Orientation.signs 32 0xb176b193b781b371b176b794b193b162b781973176219140213032106175b38475a3b193217391435371403176212130321084a743a7617587a375a3217387a1a471a371537143717621)) = box27686_19_gram1400_run0 := by decide +kernel

private def box27686_19_gram1400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1400_run0.bind (run row27686Orientation.signs 5 0xb176b193b781b371b176))).map Grid.toRows)
private def box27686_19_gram1400_run32 : Option (Grid 12) := box27686_19_gram1400_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1400_run32_eq : (box27686_19_gram1400_run0.bind (run row27686Orientation.signs 5 0xb176b193b781b371b176)) = box27686_19_gram1400_run32 := by decide +kernel

private theorem box27686_19_gram1400_run : box27686_19_gram1394_right.bind (run row27686Orientation.signs 37 0xb176b193b781b371b176b794b193b162b781973176219140213032106175b38475a3b193217391435371403176212130321084a743a7617587a375a3217387a1a471a371537143717621) = box27686_19_gram1400_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb176b193b781b371b176b794b193b162b781973176219140213032106175b38475a3b193217391435371403176212130321084a743a7617587a375a3217387a1a471a371537143717621 box27686_19_gram1400_run0_eq (box27686_19_gram1400_run32_eq)

def box27686_19_gram1400 : Tree 12 := .close 37 0xb176b193b781b371b176b794b193b162b781973176219140213032106175b38475a3b193217391435371403176212130321084a743a7617587a375a3217387a1a471a371537143717621
private theorem box27686_19_gram1400_checked : box27686_19_gram1400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1394_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1400_run (by decide +kernel)

def box27686_19_gram1394 : Tree 12 := .split 13 0x2130321061a5a653765363522130321043a752732173a3715371 1 7 (-35337628032461) box27686_19_gram1395 box27686_19_gram1400
private theorem box27686_19_gram1394_checked : box27686_19_gram1394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1393_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1394_run box27686_19_gram1394_left_eq box27686_19_gram1394_right_eq box27686_19_gram1395_checked box27686_19_gram1400_checked

private def box27686_19_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1393_right.bind (run row27686Orientation.signs 16 0x213061a5a65376536352527332a075a3a2735371a031403143a7a072a3717031))).map Grid.toRows)
private def box27686_19_gram1401_run0 : Option (Grid 12) := box27686_19_gram1401_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1401_run0_eq : (box27686_19_gram1393_right.bind (run row27686Orientation.signs 16 0x213061a5a65376536352527332a075a3a2735371a031403143a7a072a3717031)) = box27686_19_gram1401_run0 := by decide +kernel

private theorem box27686_19_gram1401_run : box27686_19_gram1393_right.bind (run row27686Orientation.signs 16 0x213061a5a65376536352527332a075a3a2735371a031403143a7a072a3717031) = box27686_19_gram1401_run0 :=
  box27686_19_gram1401_run0_eq

private def box27686_19_gram1401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1401_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram1401_left : Option (Grid 12) := box27686_19_gram1401_leftRows.map Grid.ofRows
private theorem box27686_19_gram1401_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1401_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1401_left := by decide +kernel

private def box27686_19_gram1401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1401_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram1401_right : Option (Grid 12) := box27686_19_gram1401_rightRows.map Grid.ofRows
private theorem box27686_19_gram1401_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1401_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1401_right := by decide +kernel

private def box27686_19_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1401_left.bind (run row27686Orientation.signs 9 0x2173403132a0a273a073a072a37143717031))).map Grid.toRows)
private def box27686_19_gram1402_run0 : Option (Grid 12) := box27686_19_gram1402_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1402_run0_eq : (box27686_19_gram1401_left.bind (run row27686Orientation.signs 9 0x2173403132a0a273a073a072a37143717031)) = box27686_19_gram1402_run0 := by decide +kernel

private theorem box27686_19_gram1402_run : box27686_19_gram1401_left.bind (run row27686Orientation.signs 9 0x2173403132a0a273a073a072a37143717031) = box27686_19_gram1402_run0 :=
  box27686_19_gram1402_run0_eq

private def box27686_19_gram1402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1402_run0 0 0 1 10 (149622328250007) false).map Grid.toRows)
private def box27686_19_gram1402_left : Option (Grid 12) := box27686_19_gram1402_leftRows.map Grid.ofRows
private theorem box27686_19_gram1402_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1402_run0 0 0 1 10 (149622328250007) false = box27686_19_gram1402_left := by decide +kernel

private def box27686_19_gram1402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1402_run0 0 0 1 10 (149622328250007) true).map Grid.toRows)
private def box27686_19_gram1402_right : Option (Grid 12) := box27686_19_gram1402_rightRows.map Grid.ofRows
private theorem box27686_19_gram1402_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1402_run0 0 0 1 10 (149622328250007) true = box27686_19_gram1402_right := by decide +kernel

private def box27686_19_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1402_left.bind (run row27686Orientation.signs 19 0xa37232a0a9406175a273a372762132a0a273a0517051503132a0a07353717051507387a175a1))).map Grid.toRows)
private def box27686_19_gram1403_run0 : Option (Grid 12) := box27686_19_gram1403_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1403_run0_eq : (box27686_19_gram1402_left.bind (run row27686Orientation.signs 19 0xa37232a0a9406175a273a372762132a0a273a0517051503132a0a07353717051507387a175a1)) = box27686_19_gram1403_run0 := by decide +kernel

private theorem box27686_19_gram1403_run : box27686_19_gram1402_left.bind (run row27686Orientation.signs 19 0xa37232a0a9406175a273a372762132a0a273a0517051503132a0a07353717051507387a175a1) = box27686_19_gram1403_run0 :=
  box27686_19_gram1403_run0_eq

private def box27686_19_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1403_run0 0 0 3 7 (58801540595514) false).map Grid.toRows)
private def box27686_19_gram1403_left : Option (Grid 12) := box27686_19_gram1403_leftRows.map Grid.ofRows
private theorem box27686_19_gram1403_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1403_run0 0 0 3 7 (58801540595514) false = box27686_19_gram1403_left := by decide +kernel

private def box27686_19_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1403_run0 0 0 3 7 (58801540595514) true).map Grid.toRows)
private def box27686_19_gram1403_right : Option (Grid 12) := box27686_19_gram1403_rightRows.map Grid.ofRows
private theorem box27686_19_gram1403_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1403_run0 0 0 3 7 (58801540595514) true = box27686_19_gram1403_right := by decide +kernel

private def box27686_19_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1403_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a3a273827381732173a37287a1967186719731a621762132a09840914084a7617587a390a380a3a27381732173a073a37270514031762132a0a94087a390a3a2732173a073807350739143a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1404_run0 : Option (Grid 12) := box27686_19_gram1404_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1404_run0_eq : (box27686_19_gram1403_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a3a273827381732173a37287a1967186719731a621762132a09840914084a7617587a390a380a3a27381732173a073a37270514031762132a0a94087a390a3a2732173a073807350739143a072a371537143717031)) = box27686_19_gram1404_run0 := by decide +kernel

private def box27686_19_gram1404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1404_run0.bind (run row27686Orientation.signs 16 0x826186b996b898b661a582a3a273827381732173a37287a1967186719731a621))).map Grid.toRows)
private def box27686_19_gram1404_run32 : Option (Grid 12) := box27686_19_gram1404_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1404_run32_eq : (box27686_19_gram1404_run0.bind (run row27686Orientation.signs 16 0x826186b996b898b661a582a3a273827381732173a37287a1967186719731a621)) = box27686_19_gram1404_run32 := by decide +kernel

private theorem box27686_19_gram1404_run : box27686_19_gram1403_left.bind (run row27686Orientation.signs 48 0x826186b996b898b661a582a3a273827381732173a37287a1967186719731a621762132a09840914084a7617587a390a380a3a27381732173a073a37270514031762132a0a94087a390a3a2732173a073807350739143a072a371537143717031) = box27686_19_gram1404_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x826186b996b898b661a582a3a273827381732173a37287a1967186719731a621762132a09840914084a7617587a390a380a3a27381732173a073a37270514031762132a0a94087a390a3a2732173a073807350739143a072a371537143717031 box27686_19_gram1404_run0_eq (box27686_19_gram1404_run32_eq)

def box27686_19_gram1404 : Tree 12 := .close 48 0x826186b996b898b661a582a3a273827381732173a37287a1967186719731a621762132a09840914084a7617587a390a380a3a27381732173a073a37270514031762132a0a94087a390a3a2732173a073807350739143a072a371537143717031
private theorem box27686_19_gram1404_checked : box27686_19_gram1404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1403_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1404_run (by decide +kernel)

private def box27686_19_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1403_right.bind (run row27686Orientation.signs 32 0x862186b996b821a798b686a561a585a382a38573a273827381732173a37282a196719731a621762132a0984084a787a390a380a3a2732173a0739143a372a072a37143717031))).map Grid.toRows)
private def box27686_19_gram1405_run0 : Option (Grid 12) := box27686_19_gram1405_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1405_run0_eq : (box27686_19_gram1403_right.bind (run row27686Orientation.signs 32 0x862186b996b821a798b686a561a585a382a38573a273827381732173a37282a196719731a621762132a0984084a787a390a380a3a2732173a0739143a372a072a37143717031)) = box27686_19_gram1405_run0 := by decide +kernel

private def box27686_19_gram1405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1405_run0.bind (run row27686Orientation.signs 3 0x862186b996b8))).map Grid.toRows)
private def box27686_19_gram1405_run32 : Option (Grid 12) := box27686_19_gram1405_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1405_run32_eq : (box27686_19_gram1405_run0.bind (run row27686Orientation.signs 3 0x862186b996b8)) = box27686_19_gram1405_run32 := by decide +kernel

private theorem box27686_19_gram1405_run : box27686_19_gram1403_right.bind (run row27686Orientation.signs 35 0x862186b996b821a798b686a561a585a382a38573a273827381732173a37282a196719731a621762132a0984084a787a390a380a3a2732173a0739143a372a072a37143717031) = box27686_19_gram1405_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x862186b996b821a798b686a561a585a382a38573a273827381732173a37282a196719731a621762132a0984084a787a390a380a3a2732173a0739143a372a072a37143717031 box27686_19_gram1405_run0_eq (box27686_19_gram1405_run32_eq)

def box27686_19_gram1405 : Tree 12 := .close 35 0x862186b996b821a798b686a561a585a382a38573a273827381732173a37282a196719731a621762132a0984084a787a390a380a3a2732173a0739143a372a072a37143717031
private theorem box27686_19_gram1405_checked : box27686_19_gram1405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1403_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1405_run (by decide +kernel)

def box27686_19_gram1403 : Tree 12 := .split 19 0xa37232a0a9406175a273a372762132a0a273a0517051503132a0a07353717051507387a175a1 3 7 (58801540595514) box27686_19_gram1404 box27686_19_gram1405
private theorem box27686_19_gram1403_checked : box27686_19_gram1403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1402_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1403_run box27686_19_gram1403_left_eq box27686_19_gram1403_right_eq box27686_19_gram1404_checked box27686_19_gram1405_checked

private def box27686_19_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1402_right.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba8686a585a38573a672a3725371a6217621a32163212130321032a721a7617587a375a3a273a3727621a32132a02130321032a721a7a273a371a031))).map Grid.toRows)
private def box27686_19_gram1406_run0 : Option (Grid 12) := box27686_19_gram1406_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1406_run0_eq : (box27686_19_gram1402_right.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba8686a585a38573a672a3725371a6217621a32163212130321032a721a7617587a375a3a273a3727621a32132a02130321032a721a7a273a371a031)) = box27686_19_gram1406_run0 := by decide +kernel

private theorem box27686_19_gram1406_run : box27686_19_gram1402_right.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba8686a585a38573a672a3725371a6217621a32163212130321032a721a7617587a375a3a273a3727621a32132a02130321032a721a7a273a371a031) = box27686_19_gram1406_run0 :=
  box27686_19_gram1406_run0_eq

def box27686_19_gram1406 : Tree 12 := .close 32 0xa3b6b3a6ba8686a585a38573a672a3725371a6217621a32163212130321032a721a7617587a375a3a273a3727621a32132a02130321032a721a7a273a371a031
private theorem box27686_19_gram1406_checked : box27686_19_gram1406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1402_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1406_run (by decide +kernel)

def box27686_19_gram1402 : Tree 12 := .split 9 0x2173403132a0a273a073a072a37143717031 1 10 (149622328250007) box27686_19_gram1403 box27686_19_gram1406
private theorem box27686_19_gram1402_checked : box27686_19_gram1402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1401_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1402_run box27686_19_gram1402_left_eq box27686_19_gram1402_right_eq box27686_19_gram1403_checked box27686_19_gram1406_checked

private def box27686_19_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1401_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582a3a27382738173a372967186719731762132a098402130321084a781a721a7617587a375a390a380a3a273a073975395439143a37287a154a180a1537195414031762132a0a9402130321043a721a76175a17475a3a273a073a0725471a371437170317621))).map Grid.toRows)
private def box27686_19_gram1407_run0 : Option (Grid 12) := box27686_19_gram1407_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1407_run0_eq : (box27686_19_gram1401_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582a3a27382738173a372967186719731762132a098402130321084a781a721a7617587a375a390a380a3a273a073975395439143a37287a154a180a1537195414031762132a0a9402130321043a721a76175a17475a3a273a073a0725471a371437170317621)) = box27686_19_gram1407_run0 := by decide +kernel

private def box27686_19_gram1407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1407_run0.bind (run row27686Orientation.signs 26 0x81628132826186b996b898b6617582a3a27382738173a372967186719731762132a098402130321084a781a721a7617587a375a3))).map Grid.toRows)
private def box27686_19_gram1407_run32 : Option (Grid 12) := box27686_19_gram1407_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1407_run32_eq : (box27686_19_gram1407_run0.bind (run row27686Orientation.signs 26 0x81628132826186b996b898b6617582a3a27382738173a372967186719731762132a098402130321084a781a721a7617587a375a3)) = box27686_19_gram1407_run32 := by decide +kernel

private theorem box27686_19_gram1407_run : box27686_19_gram1401_right.bind (run row27686Orientation.signs 58 0x81628132826186b996b898b6617582a3a27382738173a372967186719731762132a098402130321084a781a721a7617587a375a390a380a3a273a073975395439143a37287a154a180a1537195414031762132a0a9402130321043a721a76175a17475a3a273a073a0725471a371437170317621) = box27686_19_gram1407_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x81628132826186b996b898b6617582a3a27382738173a372967186719731762132a098402130321084a781a721a7617587a375a390a380a3a273a073975395439143a37287a154a180a1537195414031762132a0a9402130321043a721a76175a17475a3a273a073a0725471a371437170317621 box27686_19_gram1407_run0_eq (box27686_19_gram1407_run32_eq)

def box27686_19_gram1407 : Tree 12 := .close 58 0x81628132826186b996b898b6617582a3a27382738173a372967186719731762132a098402130321084a781a721a7617587a375a390a380a3a273a073975395439143a37287a154a180a1537195414031762132a0a9402130321043a721a76175a17475a3a273a073a0725471a371437170317621
private theorem box27686_19_gram1407_checked : box27686_19_gram1407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1401_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1407_run (by decide +kernel)

def box27686_19_gram1401 : Tree 12 := .split 16 0x213061a5a65376536352527332a075a3a2735371a031403143a7a072a3717031 1 7 (-35337628032461) box27686_19_gram1402 box27686_19_gram1407
private theorem box27686_19_gram1401_checked : box27686_19_gram1401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1393_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1401_run box27686_19_gram1401_left_eq box27686_19_gram1401_right_eq box27686_19_gram1402_checked box27686_19_gram1407_checked

def box27686_19_gram1393 : Tree 12 := .split 10 0x32102173637221303210a974217375a1a4712130 3 7 (52854312531021) box27686_19_gram1394 box27686_19_gram1401
theorem box27686_19_gram1393_checked : box27686_19_gram1393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1369_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1393_run box27686_19_gram1393_left_eq box27686_19_gram1393_right_eq box27686_19_gram1394_checked box27686_19_gram1401_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
