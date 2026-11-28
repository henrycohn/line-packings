module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1227_right.bind (run row27686Orientation.signs 12 0x75a3537121303210a974637275a154a1a471a37121303210))).map Grid.toRows)
private def box27686_17_gram1249_run0 : Option (Grid 12) := box27686_17_gram1249_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1249_run0_eq : (box27686_17_gram1227_right.bind (run row27686Orientation.signs 12 0x75a3537121303210a974637275a154a1a471a37121303210)) = box27686_17_gram1249_run0 := by decide +kernel

private theorem box27686_17_gram1249_run : box27686_17_gram1227_right.bind (run row27686Orientation.signs 12 0x75a3537121303210a974637275a154a1a471a37121303210) = box27686_17_gram1249_run0 :=
  box27686_17_gram1249_run0_eq

private def box27686_17_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1249_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram1249_left : Option (Grid 12) := box27686_17_gram1249_leftRows.map Grid.ofRows
private theorem box27686_17_gram1249_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1249_run0 0 0 3 7 (52111280490072) false = box27686_17_gram1249_left := by decide +kernel

private def box27686_17_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1249_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram1249_right : Option (Grid 12) := box27686_17_gram1249_rightRows.map Grid.ofRows
private theorem box27686_17_gram1249_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1249_run0 0 0 3 7 (52111280490072) true = box27686_17_gram1249_right := by decide +kernel

private def box27686_17_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1249_left.bind (run row27686Orientation.signs 26 0x61a57032a6212130321061a52173a621a9402130321061a5a2732173a03140312130321043a775a321737653a072a37153717031))).map Grid.toRows)
private def box27686_17_gram1250_run0 : Option (Grid 12) := box27686_17_gram1250_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1250_run0_eq : (box27686_17_gram1249_left.bind (run row27686Orientation.signs 26 0x61a57032a6212130321061a52173a621a9402130321061a5a2732173a03140312130321043a775a321737653a072a37153717031)) = box27686_17_gram1250_run0 := by decide +kernel

private theorem box27686_17_gram1250_run : box27686_17_gram1249_left.bind (run row27686Orientation.signs 26 0x61a57032a6212130321061a52173a621a9402130321061a5a2732173a03140312130321043a775a321737653a072a37153717031) = box27686_17_gram1250_run0 :=
  box27686_17_gram1250_run0_eq

private def box27686_17_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1250_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram1250_left : Option (Grid 12) := box27686_17_gram1250_leftRows.map Grid.ofRows
private theorem box27686_17_gram1250_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1250_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram1250_left := by decide +kernel

private def box27686_17_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1250_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram1250_right : Option (Grid 12) := box27686_17_gram1250_rightRows.map Grid.ofRows
private theorem box27686_17_gram1250_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1250_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram1250_right := by decide +kernel

private def box27686_17_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1250_left.bind (run row27686Orientation.signs 13 0x827364514031617587a39143a0725471a3715371437170317621))).map Grid.toRows)
private def box27686_17_gram1251_run0 : Option (Grid 12) := box27686_17_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1251_run0_eq : (box27686_17_gram1250_left.bind (run row27686Orientation.signs 13 0x827364514031617587a39143a0725471a3715371437170317621)) = box27686_17_gram1251_run0 := by decide +kernel

private theorem box27686_17_gram1251_run : box27686_17_gram1250_left.bind (run row27686Orientation.signs 13 0x827364514031617587a39143a0725471a3715371437170317621) = box27686_17_gram1251_run0 :=
  box27686_17_gram1251_run0_eq

private def box27686_17_gram1251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1251_run0 0 0 1 10 (149217709143196) false).map Grid.toRows)
private def box27686_17_gram1251_left : Option (Grid 12) := box27686_17_gram1251_leftRows.map Grid.ofRows
private theorem box27686_17_gram1251_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1251_run0 0 0 1 10 (149217709143196) false = box27686_17_gram1251_left := by decide +kernel

private def box27686_17_gram1251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1251_run0 0 0 1 10 (149217709143196) true).map Grid.toRows)
private def box27686_17_gram1251_right : Option (Grid 12) := box27686_17_gram1251_rightRows.map Grid.ofRows
private theorem box27686_17_gram1251_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1251_run0 0 0 1 10 (149217709143196) true = box27686_17_gram1251_right := by decide +kernel

private def box27686_17_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1251_left.bind (run row27686Orientation.signs 6 0x32a0a273a051507375a1a471))).map Grid.toRows)
private def box27686_17_gram1252_run0 : Option (Grid 12) := box27686_17_gram1252_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1252_run0_eq : (box27686_17_gram1251_left.bind (run row27686Orientation.signs 6 0x32a0a273a051507375a1a471)) = box27686_17_gram1252_run0 := by decide +kernel

private theorem box27686_17_gram1252_run : box27686_17_gram1251_left.bind (run row27686Orientation.signs 6 0x32a0a273a051507375a1a471) = box27686_17_gram1252_run0 :=
  box27686_17_gram1252_run0_eq

private def box27686_17_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1252_run0 0 0 3 7 (46149683343501) false).map Grid.toRows)
private def box27686_17_gram1252_left : Option (Grid 12) := box27686_17_gram1252_leftRows.map Grid.ofRows
private theorem box27686_17_gram1252_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1252_run0 0 0 3 7 (46149683343501) false = box27686_17_gram1252_left := by decide +kernel

private def box27686_17_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1252_run0 0 0 3 7 (46149683343501) true).map Grid.toRows)
private def box27686_17_gram1252_right : Option (Grid 12) := box27686_17_gram1252_rightRows.map Grid.ofRows
private theorem box27686_17_gram1252_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1252_run0 0 0 3 7 (46149683343501) true = box27686_17_gram1252_right := by decide +kernel

private def box27686_17_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1252_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b193b1627632b781637163b9b39898b6b29661a5817398539543b16287a196715471a6218621762192a06175b794957475a38573a2738273217382a153719731762132a0a94091402130321087a375a3b193a2732173a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_17_gram1253_run0 : Option (Grid 12) := box27686_17_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1253_run0_eq : (box27686_17_gram1252_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b193b1627632b781637163b9b39898b6b29661a5817398539543b16287a196715471a6218621762192a06175b794957475a38573a2738273217382a153719731762132a0a94091402130321087a375a3b193a2732173a0739143a072a371537143717031)) = box27686_17_gram1253_run0 := by decide +kernel

private def box27686_17_gram1253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1253_run0.bind (run row27686Orientation.signs 21 0x81b6b1766175b193b1627632b781637163b9b39898b6b29661a5817398539543b16287a196715471a621))).map Grid.toRows)
private def box27686_17_gram1253_run32 : Option (Grid 12) := box27686_17_gram1253_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1253_run32_eq : (box27686_17_gram1253_run0.bind (run row27686Orientation.signs 21 0x81b6b1766175b193b1627632b781637163b9b39898b6b29661a5817398539543b16287a196715471a621)) = box27686_17_gram1253_run32 := by decide +kernel

private theorem box27686_17_gram1253_run : box27686_17_gram1252_left.bind (run row27686Orientation.signs 53 0x81b6b1766175b193b1627632b781637163b9b39898b6b29661a5817398539543b16287a196715471a6218621762192a06175b794957475a38573a2738273217382a153719731762132a0a94091402130321087a375a3b193a2732173a0739143a072a371537143717031) = box27686_17_gram1253_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x81b6b1766175b193b1627632b781637163b9b39898b6b29661a5817398539543b16287a196715471a6218621762192a06175b794957475a38573a2738273217382a153719731762132a0a94091402130321087a375a3b193a2732173a0739143a072a371537143717031 box27686_17_gram1253_run0_eq (box27686_17_gram1253_run32_eq)

def box27686_17_gram1253 : Tree 12 := .close 53 0x81b6b1766175b193b1627632b781637163b9b39898b6b29661a5817398539543b16287a196715471a6218621762192a06175b794957475a38573a2738273217382a153719731762132a0a94091402130321087a375a3b193a2732173a0739143a072a371537143717031
private theorem box27686_17_gram1253_checked : box27686_17_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1252_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1253_run (by decide +kernel)

private def box27686_17_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1252_right.bind (run row27686Orientation.signs 32 0x76326371763132a063b996b8b39898b698a29671826197318621762192a0a940914086b998b661a590a3a273827381732173a07398a2a37287a196719731a6218621762192a032a0a940914061a587a390a3a273827381732173a37287a182a14031a62132a0a94087a3a2732173a0739143a072a37143717031))).map Grid.toRows)
private def box27686_17_gram1254_run0 : Option (Grid 12) := box27686_17_gram1254_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1254_run0_eq : (box27686_17_gram1252_right.bind (run row27686Orientation.signs 32 0x76326371763132a063b996b8b39898b698a29671826197318621762192a0a940914086b998b661a590a3a273827381732173a07398a2a37287a196719731a6218621762192a032a0a940914061a587a390a3a273827381732173a37287a182a14031a62132a0a94087a3a2732173a0739143a072a37143717031)) = box27686_17_gram1254_run0 := by decide +kernel

private def box27686_17_gram1254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1254_run0.bind (run row27686Orientation.signs 29 0x76326371763132a063b996b8b39898b698a29671826197318621762192a0a940914086b998b661a590a3a273827381732173a07398a2a37287a1))).map Grid.toRows)
private def box27686_17_gram1254_run32 : Option (Grid 12) := box27686_17_gram1254_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1254_run32_eq : (box27686_17_gram1254_run0.bind (run row27686Orientation.signs 29 0x76326371763132a063b996b8b39898b698a29671826197318621762192a0a940914086b998b661a590a3a273827381732173a07398a2a37287a1)) = box27686_17_gram1254_run32 := by decide +kernel

private theorem box27686_17_gram1254_run : box27686_17_gram1252_right.bind (run row27686Orientation.signs 61 0x76326371763132a063b996b8b39898b698a29671826197318621762192a0a940914086b998b661a590a3a273827381732173a07398a2a37287a196719731a6218621762192a032a0a940914061a587a390a3a273827381732173a37287a182a14031a62132a0a94087a3a2732173a0739143a072a37143717031) = box27686_17_gram1254_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x76326371763132a063b996b8b39898b698a29671826197318621762192a0a940914086b998b661a590a3a273827381732173a07398a2a37287a196719731a6218621762192a032a0a940914061a587a390a3a273827381732173a37287a182a14031a62132a0a94087a3a2732173a0739143a072a37143717031 box27686_17_gram1254_run0_eq (box27686_17_gram1254_run32_eq)

def box27686_17_gram1254 : Tree 12 := .close 61 0x76326371763132a063b996b8b39898b698a29671826197318621762192a0a940914086b998b661a590a3a273827381732173a07398a2a37287a196719731a6218621762192a032a0a940914061a587a390a3a273827381732173a37287a182a14031a62132a0a94087a3a2732173a0739143a072a37143717031
private theorem box27686_17_gram1254_checked : box27686_17_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1252_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1254_run (by decide +kernel)

def box27686_17_gram1252 : Tree 12 := .split 6 0x32a0a273a051507375a1a471 3 7 (46149683343501) box27686_17_gram1253 box27686_17_gram1254
private theorem box27686_17_gram1252_checked : box27686_17_gram1252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1251_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1252_run box27686_17_gram1252_left_eq box27686_17_gram1252_right_eq box27686_17_gram1253_checked box27686_17_gram1254_checked

private def box27686_17_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1251_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a282a18621762192a0a940964086b921a798b690a36493a27382738173217387a182a196716471637153719731a031862176216321602132a0a940984091402130321084a781a721a76475617587a375a390a380a3a27387a154a182a180a1a471a371a031))).map Grid.toRows)
private def box27686_17_gram1255_run0 : Option (Grid 12) := box27686_17_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1255_run0_eq : (box27686_17_gram1251_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637598a282a18621762192a0a940964086b921a798b690a36493a27382738173217387a182a196716471637153719731a031862176216321602132a0a940984091402130321084a781a721a76475617587a375a390a380a3a27387a154a182a180a1a471a371a031)) = box27686_17_gram1255_run0 := by decide +kernel

private def box27686_17_gram1255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1255_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6637598a282a18621762192a0a940964086b921a798b690a36493a27382738173217387a182a19671))).map Grid.toRows)
private def box27686_17_gram1255_run32 : Option (Grid 12) := box27686_17_gram1255_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1255_run32_eq : (box27686_17_gram1255_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6637598a282a18621762192a0a940964086b921a798b690a36493a27382738173217387a182a19671)) = box27686_17_gram1255_run32 := by decide +kernel

private theorem box27686_17_gram1255_run : box27686_17_gram1251_right.bind (run row27686Orientation.signs 56 0x63b996b8b39898b6637598a282a18621762192a0a940964086b921a798b690a36493a27382738173217387a182a196716471637153719731a031862176216321602132a0a940984091402130321084a781a721a76475617587a375a390a380a3a27387a154a182a180a1a471a371a031) = box27686_17_gram1255_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b6637598a282a18621762192a0a940964086b921a798b690a36493a27382738173217387a182a196716471637153719731a031862176216321602132a0a940984091402130321084a781a721a76475617587a375a390a380a3a27387a154a182a180a1a471a371a031 box27686_17_gram1255_run0_eq (box27686_17_gram1255_run32_eq)

def box27686_17_gram1255 : Tree 12 := .close 56 0x63b996b8b39898b6637598a282a18621762192a0a940964086b921a798b690a36493a27382738173217387a182a196716471637153719731a031862176216321602132a0a940984091402130321084a781a721a76475617587a375a390a380a3a27387a154a182a180a1a471a371a031
private theorem box27686_17_gram1255_checked : box27686_17_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1251_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1255_run (by decide +kernel)

def box27686_17_gram1251 : Tree 12 := .split 13 0x827364514031617587a39143a0725471a3715371437170317621 1 10 (149217709143196) box27686_17_gram1252 box27686_17_gram1255
private theorem box27686_17_gram1251_checked : box27686_17_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1250_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1251_run box27686_17_gram1251_left_eq box27686_17_gram1251_right_eq box27686_17_gram1252_checked box27686_17_gram1255_checked

private def box27686_17_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1250_right.bind (run row27686Orientation.signs 32 0x71535362321063b9b39898b6527398539543867153715341762196402130321064756175957475a390a385732173a07287a154a16471537153419731a031403176216021a9402130321043a76175a174917487a375a390a3a2732173a073a072a471a371537143716451973170317621))).map Grid.toRows)
private def box27686_17_gram1256_run0 : Option (Grid 12) := box27686_17_gram1256_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1256_run0_eq : (box27686_17_gram1250_right.bind (run row27686Orientation.signs 32 0x71535362321063b9b39898b6527398539543867153715341762196402130321064756175957475a390a385732173a07287a154a16471537153419731a031403176216021a9402130321043a76175a174917487a375a390a3a2732173a073a072a471a371537143716451973170317621)) = box27686_17_gram1256_run0 := by decide +kernel

private def box27686_17_gram1256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1256_run0.bind (run row27686Orientation.signs 24 0x71535362321063b9b39898b6527398539543867153715341762196402130321064756175957475a390a385732173a072))).map Grid.toRows)
private def box27686_17_gram1256_run32 : Option (Grid 12) := box27686_17_gram1256_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1256_run32_eq : (box27686_17_gram1256_run0.bind (run row27686Orientation.signs 24 0x71535362321063b9b39898b6527398539543867153715341762196402130321064756175957475a390a385732173a072)) = box27686_17_gram1256_run32 := by decide +kernel

private theorem box27686_17_gram1256_run : box27686_17_gram1250_right.bind (run row27686Orientation.signs 56 0x71535362321063b9b39898b6527398539543867153715341762196402130321064756175957475a390a385732173a07287a154a16471537153419731a031403176216021a9402130321043a76175a174917487a375a390a3a2732173a073a072a471a371537143716451973170317621) = box27686_17_gram1256_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x71535362321063b9b39898b6527398539543867153715341762196402130321064756175957475a390a385732173a07287a154a16471537153419731a031403176216021a9402130321043a76175a174917487a375a390a3a2732173a073a072a471a371537143716451973170317621 box27686_17_gram1256_run0_eq (box27686_17_gram1256_run32_eq)

def box27686_17_gram1256 : Tree 12 := .close 56 0x71535362321063b9b39898b6527398539543867153715341762196402130321064756175957475a390a385732173a07287a154a16471537153419731a031403176216021a9402130321043a76175a174917487a375a390a3a2732173a073a072a471a371537143716451973170317621
private theorem box27686_17_gram1256_checked : box27686_17_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1250_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1256_run (by decide +kernel)

def box27686_17_gram1250 : Tree 12 := .split 26 0x61a57032a6212130321061a52173a621a9402130321061a5a2732173a03140312130321043a775a321737653a072a37153717031 1 7 (-34295154944767) box27686_17_gram1251 box27686_17_gram1256
private theorem box27686_17_gram1250_checked : box27686_17_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1249_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1250_run box27686_17_gram1250_left_eq box27686_17_gram1250_right_eq box27686_17_gram1251_checked box27686_17_gram1256_checked

private def box27686_17_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1249_right.bind (run row27686Orientation.signs 13 0x321061a5a6537653635253712130321043a775a3a27352732173))).map Grid.toRows)
private def box27686_17_gram1257_run0 : Option (Grid 12) := box27686_17_gram1257_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1257_run0_eq : (box27686_17_gram1249_right.bind (run row27686Orientation.signs 13 0x321061a5a6537653635253712130321043a775a3a27352732173)) = box27686_17_gram1257_run0 := by decide +kernel

private theorem box27686_17_gram1257_run : box27686_17_gram1249_right.bind (run row27686Orientation.signs 13 0x321061a5a6537653635253712130321043a775a3a27352732173) = box27686_17_gram1257_run0 :=
  box27686_17_gram1257_run0_eq

private def box27686_17_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1257_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram1257_left : Option (Grid 12) := box27686_17_gram1257_leftRows.map Grid.ofRows
private theorem box27686_17_gram1257_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1257_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram1257_left := by decide +kernel

private def box27686_17_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1257_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram1257_right : Option (Grid 12) := box27686_17_gram1257_rightRows.map Grid.ofRows
private theorem box27686_17_gram1257_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1257_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram1257_right := by decide +kernel

private def box27686_17_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1257_left.bind (run row27686Orientation.signs 20 0x32a0762121a76175a2732173a372762132a0a940a2732173403132a0a273a073a072a37143717031))).map Grid.toRows)
private def box27686_17_gram1258_run0 : Option (Grid 12) := box27686_17_gram1258_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1258_run0_eq : (box27686_17_gram1257_left.bind (run row27686Orientation.signs 20 0x32a0762121a76175a2732173a372762132a0a940a2732173403132a0a273a073a072a37143717031)) = box27686_17_gram1258_run0 := by decide +kernel

private theorem box27686_17_gram1258_run : box27686_17_gram1257_left.bind (run row27686Orientation.signs 20 0x32a0762121a76175a2732173a372762132a0a940a2732173403132a0a273a073a072a37143717031) = box27686_17_gram1258_run0 :=
  box27686_17_gram1258_run0_eq

private def box27686_17_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1258_run0 0 0 1 10 (149217709143196) false).map Grid.toRows)
private def box27686_17_gram1258_left : Option (Grid 12) := box27686_17_gram1258_leftRows.map Grid.ofRows
private theorem box27686_17_gram1258_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1258_run0 0 0 1 10 (149217709143196) false = box27686_17_gram1258_left := by decide +kernel

private def box27686_17_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1258_run0 0 0 1 10 (149217709143196) true).map Grid.toRows)
private def box27686_17_gram1258_right : Option (Grid 12) := box27686_17_gram1258_rightRows.map Grid.ofRows
private theorem box27686_17_gram1258_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1258_run0 0 0 1 10 (149217709143196) true = box27686_17_gram1258_right := by decide +kernel

private def box27686_17_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1258_left.bind (run row27686Orientation.signs 3 0x617587a175a1))).map Grid.toRows)
private def box27686_17_gram1259_run0 : Option (Grid 12) := box27686_17_gram1259_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1259_run0_eq : (box27686_17_gram1258_left.bind (run row27686Orientation.signs 3 0x617587a175a1)) = box27686_17_gram1259_run0 := by decide +kernel

private theorem box27686_17_gram1259_run : box27686_17_gram1258_left.bind (run row27686Orientation.signs 3 0x617587a175a1) = box27686_17_gram1259_run0 :=
  box27686_17_gram1259_run0_eq

private def box27686_17_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1259_run0 0 0 3 7 (58072877636642) false).map Grid.toRows)
private def box27686_17_gram1259_left : Option (Grid 12) := box27686_17_gram1259_leftRows.map Grid.ofRows
private theorem box27686_17_gram1259_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1259_run0 0 0 3 7 (58072877636642) false = box27686_17_gram1259_left := by decide +kernel

private def box27686_17_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1259_run0 0 0 3 7 (58072877636642) true).map Grid.toRows)
private def box27686_17_gram1259_right : Option (Grid 12) := box27686_17_gram1259_rightRows.map Grid.ofRows
private theorem box27686_17_gram1259_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1259_run0 0 0 3 7 (58072877636642) true = box27686_17_gram1259_right := by decide +kernel

private def box27686_17_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1259_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b696718671637197317621984084a7617587a321738073a372762132a087a390a3a2732173a0739143a072a37143717031))).map Grid.toRows)
private def box27686_17_gram1260_run0 : Option (Grid 12) := box27686_17_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1260_run0_eq : (box27686_17_gram1259_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b696718671637197317621984084a7617587a321738073a372762132a087a390a3a2732173a0739143a072a37143717031)) = box27686_17_gram1260_run0 := by decide +kernel

private theorem box27686_17_gram1260_run : box27686_17_gram1259_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b696718671637197317621984084a7617587a321738073a372762132a087a390a3a2732173a0739143a072a37143717031) = box27686_17_gram1260_run0 :=
  box27686_17_gram1260_run0_eq

def box27686_17_gram1260 : Tree 12 := .close 28 0x63b996b8b39898b696718671637197317621984084a7617587a321738073a372762132a087a390a3a2732173a0739143a072a37143717031
private theorem box27686_17_gram1260_checked : box27686_17_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1259_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1260_run (by decide +kernel)

private def box27686_17_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1259_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b663759671867197317621984084a721a787a390a380a3a2732173a07380739143a372a072a371537143717031))).map Grid.toRows)
private def box27686_17_gram1261_run0 : Option (Grid 12) := box27686_17_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1261_run0_eq : (box27686_17_gram1259_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b663759671867197317621984084a721a787a390a380a3a2732173a07380739143a372a072a371537143717031)) = box27686_17_gram1261_run0 := by decide +kernel

private theorem box27686_17_gram1261_run : box27686_17_gram1259_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b663759671867197317621984084a721a787a390a380a3a2732173a07380739143a372a072a371537143717031) = box27686_17_gram1261_run0 :=
  box27686_17_gram1261_run0_eq

def box27686_17_gram1261 : Tree 12 := .close 26 0x63b996b8b39898b663759671867197317621984084a721a787a390a380a3a2732173a07380739143a372a072a371537143717031
private theorem box27686_17_gram1261_checked : box27686_17_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1259_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1261_run (by decide +kernel)

def box27686_17_gram1259 : Tree 12 := .split 3 0x617587a175a1 3 7 (58072877636642) box27686_17_gram1260 box27686_17_gram1261
private theorem box27686_17_gram1259_checked : box27686_17_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1258_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1259_run box27686_17_gram1259_left_eq box27686_17_gram1259_right_eq box27686_17_gram1260_checked box27686_17_gram1261_checked

private def box27686_17_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1258_right.bind (run row27686Orientation.signs 32 0x81628132826186212130321086b932a781a721a798b68675617587a396a375a382a38573a2738273a372857163715371a6217621a321632132a0a94098402130321084a732a721a7617587a390a380a3a27387a175a180a1a371a031))).map Grid.toRows)
private def box27686_17_gram1262_run0 : Option (Grid 12) := box27686_17_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1262_run0_eq : (box27686_17_gram1258_right.bind (run row27686Orientation.signs 32 0x81628132826186212130321086b932a781a721a798b68675617587a396a375a382a38573a2738273a372857163715371a6217621a321632132a0a94098402130321084a732a721a7617587a390a380a3a27387a175a180a1a371a031)) = box27686_17_gram1262_run0 := by decide +kernel

private def box27686_17_gram1262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1262_run0.bind (run row27686Orientation.signs 14 0x81628132826186212130321086b932a781a721a798b68675617587a3))).map Grid.toRows)
private def box27686_17_gram1262_run32 : Option (Grid 12) := box27686_17_gram1262_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1262_run32_eq : (box27686_17_gram1262_run0.bind (run row27686Orientation.signs 14 0x81628132826186212130321086b932a781a721a798b68675617587a3)) = box27686_17_gram1262_run32 := by decide +kernel

private theorem box27686_17_gram1262_run : box27686_17_gram1258_right.bind (run row27686Orientation.signs 46 0x81628132826186212130321086b932a781a721a798b68675617587a396a375a382a38573a2738273a372857163715371a6217621a321632132a0a94098402130321084a732a721a7617587a390a380a3a27387a175a180a1a371a031) = box27686_17_gram1262_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x81628132826186212130321086b932a781a721a798b68675617587a396a375a382a38573a2738273a372857163715371a6217621a321632132a0a94098402130321084a732a721a7617587a390a380a3a27387a175a180a1a371a031 box27686_17_gram1262_run0_eq (box27686_17_gram1262_run32_eq)

def box27686_17_gram1262 : Tree 12 := .close 46 0x81628132826186212130321086b932a781a721a798b68675617587a396a375a382a38573a2738273a372857163715371a6217621a321632132a0a94098402130321084a732a721a7617587a390a380a3a27387a175a180a1a371a031
private theorem box27686_17_gram1262_checked : box27686_17_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1258_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1262_run (by decide +kernel)

def box27686_17_gram1258 : Tree 12 := .split 20 0x32a0762121a76175a2732173a372762132a0a940a2732173403132a0a273a073a072a37143717031 1 10 (149217709143196) box27686_17_gram1259 box27686_17_gram1262
private theorem box27686_17_gram1258_checked : box27686_17_gram1258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1257_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1258_run box27686_17_gram1258_left_eq box27686_17_gram1258_right_eq box27686_17_gram1259_checked box27686_17_gram1262_checked

private def box27686_17_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1257_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637575a3a37296718671537153419731762198402130321084a781a721a7617587a375a380a3a273975395439143a37287a154a180a15371954153414031762132a02130321043a721a76175a17475a3a273a073a072a3715371437170317621))).map Grid.toRows)
private def box27686_17_gram1263_run0 : Option (Grid 12) := box27686_17_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1263_run0_eq : (box27686_17_gram1257_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637575a3a37296718671537153419731762198402130321084a781a721a7617587a375a380a3a273975395439143a37287a154a180a15371954153414031762132a02130321043a721a76175a17475a3a273a073a072a3715371437170317621)) = box27686_17_gram1263_run0 := by decide +kernel

private def box27686_17_gram1263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1263_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6637575a3a37296718671537153419731762198402130321084a781a721a76175))).map Grid.toRows)
private def box27686_17_gram1263_run32 : Option (Grid 12) := box27686_17_gram1263_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1263_run32_eq : (box27686_17_gram1263_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6637575a3a37296718671537153419731762198402130321084a781a721a76175)) = box27686_17_gram1263_run32 := by decide +kernel

private theorem box27686_17_gram1263_run : box27686_17_gram1257_right.bind (run row27686Orientation.signs 52 0x63b996b8b39898b6637575a3a37296718671537153419731762198402130321084a781a721a7617587a375a380a3a273975395439143a37287a154a180a15371954153414031762132a02130321043a721a76175a17475a3a273a073a072a3715371437170317621) = box27686_17_gram1263_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b996b8b39898b6637575a3a37296718671537153419731762198402130321084a781a721a7617587a375a380a3a273975395439143a37287a154a180a15371954153414031762132a02130321043a721a76175a17475a3a273a073a072a3715371437170317621 box27686_17_gram1263_run0_eq (box27686_17_gram1263_run32_eq)

def box27686_17_gram1263 : Tree 12 := .close 52 0x63b996b8b39898b6637575a3a37296718671537153419731762198402130321084a781a721a7617587a375a380a3a273975395439143a37287a154a180a15371954153414031762132a02130321043a721a76175a17475a3a273a073a072a3715371437170317621
private theorem box27686_17_gram1263_checked : box27686_17_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1257_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1263_run (by decide +kernel)

def box27686_17_gram1257 : Tree 12 := .split 13 0x321061a5a6537653635253712130321043a775a3a27352732173 1 7 (-34295154944767) box27686_17_gram1258 box27686_17_gram1263
private theorem box27686_17_gram1257_checked : box27686_17_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1249_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1257_run box27686_17_gram1257_left_eq box27686_17_gram1257_right_eq box27686_17_gram1258_checked box27686_17_gram1263_checked

def box27686_17_gram1249 : Tree 12 := .split 12 0x75a3537121303210a974637275a154a1a471a37121303210 3 7 (52111280490072) box27686_17_gram1250 box27686_17_gram1257
theorem box27686_17_gram1249_checked : box27686_17_gram1249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1227_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1249_run box27686_17_gram1249_left_eq box27686_17_gram1249_right_eq box27686_17_gram1250_checked box27686_17_gram1257_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
