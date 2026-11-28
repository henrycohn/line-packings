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
private def box27686_14_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram987_left.bind (run row27686Orientation.signs 6 0x5371a941437575a154a1a471))).map Grid.toRows)
private def box27686_14_gram988_run0 : Option (Grid 12) := box27686_14_gram988_run0Rows.map Grid.ofRows
private theorem box27686_14_gram988_run0_eq : (box27686_14_gram987_left.bind (run row27686Orientation.signs 6 0x5371a941437575a154a1a471)) = box27686_14_gram988_run0 := by decide +kernel

private theorem box27686_14_gram988_run : box27686_14_gram987_left.bind (run row27686Orientation.signs 6 0x5371a941437575a154a1a471) = box27686_14_gram988_run0 :=
  box27686_14_gram988_run0_eq

private def box27686_14_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram988_run0 0 0 3 7 (27071641644031) false).map Grid.toRows)
private def box27686_14_gram988_left : Option (Grid 12) := box27686_14_gram988_leftRows.map Grid.ofRows
private theorem box27686_14_gram988_left_eq : splitChild? row27686Orientation.signs box27686_14_gram988_run0 0 0 3 7 (27071641644031) false = box27686_14_gram988_left := by decide +kernel

private def box27686_14_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram988_run0 0 0 3 7 (27071641644031) true).map Grid.toRows)
private def box27686_14_gram988_right : Option (Grid 12) := box27686_14_gram988_rightRows.map Grid.ofRows
private theorem box27686_14_gram988_right_eq : splitChild? row27686Orientation.signs box27686_14_gram988_run0 0 0 3 7 (27071641644031) true = box27686_14_gram988_right := by decide +kernel

private def box27686_14_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram988_left.bind (run row27686Orientation.signs 32 0x61a52173a6212130321061a5a2732173a6212130321061a5a62121303210a27321737653635221303210527321736152213063203210527321736072a37153717031))).map Grid.toRows)
private def box27686_14_gram989_run0 : Option (Grid 12) := box27686_14_gram989_run0Rows.map Grid.ofRows
private theorem box27686_14_gram989_run0_eq : (box27686_14_gram988_left.bind (run row27686Orientation.signs 32 0x61a52173a6212130321061a5a2732173a6212130321061a5a62121303210a27321737653635221303210527321736152213063203210527321736072a37153717031)) = box27686_14_gram989_run0 := by decide +kernel

private def box27686_14_gram989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram989_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_14_gram989_run32 : Option (Grid 12) := box27686_14_gram989_run32Rows.map Grid.ofRows
private theorem box27686_14_gram989_run32_eq : (box27686_14_gram989_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_14_gram989_run32 := by decide +kernel

private theorem box27686_14_gram989_run : box27686_14_gram988_left.bind (run row27686Orientation.signs 33 0x61a52173a6212130321061a5a2732173a6212130321061a5a62121303210a27321737653635221303210527321736152213063203210527321736072a37153717031) = box27686_14_gram989_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a52173a6212130321061a5a2732173a6212130321061a5a62121303210a27321737653635221303210527321736152213063203210527321736072a37153717031 box27686_14_gram989_run0_eq (box27686_14_gram989_run32_eq)

private def box27686_14_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram989_run32 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram989_left : Option (Grid 12) := box27686_14_gram989_leftRows.map Grid.ofRows
private theorem box27686_14_gram989_left_eq : splitChild? row27686Orientation.signs box27686_14_gram989_run32 0 0 1 7 (-55911361029230) false = box27686_14_gram989_left := by decide +kernel

private def box27686_14_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram989_run32 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram989_right : Option (Grid 12) := box27686_14_gram989_rightRows.map Grid.ofRows
private theorem box27686_14_gram989_right_eq : splitChild? row27686Orientation.signs box27686_14_gram989_run32 0 0 1 7 (-55911361029230) true = box27686_14_gram989_right := by decide +kernel

private def box27686_14_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram989_left.bind (run row27686Orientation.signs 27 0x849396719731a9409840914061a58493847380739871537197314031a62187a3a273a073914375a1a471a37143717031762121303210))).map Grid.toRows)
private def box27686_14_gram990_run0 : Option (Grid 12) := box27686_14_gram990_run0Rows.map Grid.ofRows
private theorem box27686_14_gram990_run0_eq : (box27686_14_gram989_left.bind (run row27686Orientation.signs 27 0x849396719731a9409840914061a58493847380739871537197314031a62187a3a273a073914375a1a471a37143717031762121303210)) = box27686_14_gram990_run0 := by decide +kernel

private theorem box27686_14_gram990_run : box27686_14_gram989_left.bind (run row27686Orientation.signs 27 0x849396719731a9409840914061a58493847380739871537197314031a62187a3a273a073914375a1a471a37143717031762121303210) = box27686_14_gram990_run0 :=
  box27686_14_gram990_run0_eq

private def box27686_14_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram990_run0 0 0 1 10 (125436713359414) false).map Grid.toRows)
private def box27686_14_gram990_left : Option (Grid 12) := box27686_14_gram990_leftRows.map Grid.ofRows
private theorem box27686_14_gram990_left_eq : splitChild? row27686Orientation.signs box27686_14_gram990_run0 0 0 1 10 (125436713359414) false = box27686_14_gram990_left := by decide +kernel

private def box27686_14_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram990_run0 0 0 1 10 (125436713359414) true).map Grid.toRows)
private def box27686_14_gram990_right : Option (Grid 12) := box27686_14_gram990_rightRows.map Grid.ofRows
private theorem box27686_14_gram990_right_eq : splitChild? row27686Orientation.signs box27686_14_gram990_run0 0 0 1 10 (125436713359414) true = box27686_14_gram990_right := by decide +kernel

private def box27686_14_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram990_left.bind (run row27686Orientation.signs 32 0x61a996b898b661a59174a98397839671a6218621a940984084a798b686a561a587a382a390a380a3a9838573a27382738173a073807387a185a175a1a471a371a621))).map Grid.toRows)
private def box27686_14_gram991_run0 : Option (Grid 12) := box27686_14_gram991_run0Rows.map Grid.ofRows
private theorem box27686_14_gram991_run0_eq : (box27686_14_gram990_left.bind (run row27686Orientation.signs 32 0x61a996b898b661a59174a98397839671a6218621a940984084a798b686a561a587a382a390a380a3a9838573a27382738173a073807387a185a175a1a471a371a621)) = box27686_14_gram991_run0 := by decide +kernel

private def box27686_14_gram991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram991_run0.bind (run row27686Orientation.signs 1 0x61a9))).map Grid.toRows)
private def box27686_14_gram991_run32 : Option (Grid 12) := box27686_14_gram991_run32Rows.map Grid.ofRows
private theorem box27686_14_gram991_run32_eq : (box27686_14_gram991_run0.bind (run row27686Orientation.signs 1 0x61a9)) = box27686_14_gram991_run32 := by decide +kernel

private theorem box27686_14_gram991_run : box27686_14_gram990_left.bind (run row27686Orientation.signs 33 0x61a996b898b661a59174a98397839671a6218621a940984084a798b686a561a587a382a390a380a3a9838573a27382738173a073807387a185a175a1a471a371a621) = box27686_14_gram991_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a996b898b661a59174a98397839671a6218621a940984084a798b686a561a587a382a390a380a3a9838573a27382738173a073807387a185a175a1a471a371a621 box27686_14_gram991_run0_eq (box27686_14_gram991_run32_eq)

def box27686_14_gram991 : Tree 12 := .close 33 0x61a996b898b661a59174a98397839671a6218621a940984084a798b686a561a587a382a390a380a3a9838573a27382738173a073807387a185a175a1a471a371a621
private theorem box27686_14_gram991_checked : box27686_14_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram990_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram991_run (by decide +kernel)

private def box27686_14_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram990_right.bind (run row27686Orientation.signs 25 0x81628132826186b996b898b686a561a582a3857382739671a621984084a761a587a380a3a273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram992_run0 : Option (Grid 12) := box27686_14_gram992_run0Rows.map Grid.ofRows
private theorem box27686_14_gram992_run0_eq : (box27686_14_gram990_right.bind (run row27686Orientation.signs 25 0x81628132826186b996b898b686a561a582a3857382739671a621984084a761a587a380a3a273a073807387a175a1a471a371)) = box27686_14_gram992_run0 := by decide +kernel

private theorem box27686_14_gram992_run : box27686_14_gram990_right.bind (run row27686Orientation.signs 25 0x81628132826186b996b898b686a561a582a3857382739671a621984084a761a587a380a3a273a073807387a175a1a471a371) = box27686_14_gram992_run0 :=
  box27686_14_gram992_run0_eq

def box27686_14_gram992 : Tree 12 := .close 25 0x81628132826186b996b898b686a561a582a3857382739671a621984084a761a587a380a3a273a073807387a175a1a471a371
private theorem box27686_14_gram992_checked : box27686_14_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram990_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram992_run (by decide +kernel)

def box27686_14_gram990 : Tree 12 := .split 27 0x849396719731a9409840914061a58493847380739871537197314031a62187a3a273a073914375a1a471a37143717031762121303210 1 10 (125436713359414) box27686_14_gram991 box27686_14_gram992
private theorem box27686_14_gram990_checked : box27686_14_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram989_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram990_run box27686_14_gram990_left_eq box27686_14_gram990_right_eq box27686_14_gram991_checked box27686_14_gram992_checked

private def box27686_14_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram989_right.bind (run row27686Orientation.signs 32 0xa9402130321098b661a5a27382732173a073703296718261a62186217621a0212130321061a5a27382732173a073a62121303210a273217397319140213032109574857321735371974140312130321087a32173914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_14_gram993_run0 : Option (Grid 12) := box27686_14_gram993_run0Rows.map Grid.ofRows
private theorem box27686_14_gram993_run0_eq : (box27686_14_gram989_right.bind (run row27686Orientation.signs 32 0xa9402130321098b661a5a27382732173a073703296718261a62186217621a0212130321061a5a27382732173a073a62121303210a273217397319140213032109574857321735371974140312130321087a32173914387a175a1a471a37143717031)) = box27686_14_gram993_run0 := by decide +kernel

private def box27686_14_gram993_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram993_run0.bind (run row27686Orientation.signs 17 0xa9402130321098b661a5a27382732173a073703296718261a62186217621a0212130))).map Grid.toRows)
private def box27686_14_gram993_run32 : Option (Grid 12) := box27686_14_gram993_run32Rows.map Grid.ofRows
private theorem box27686_14_gram993_run32_eq : (box27686_14_gram993_run0.bind (run row27686Orientation.signs 17 0xa9402130321098b661a5a27382732173a073703296718261a62186217621a0212130)) = box27686_14_gram993_run32 := by decide +kernel

private theorem box27686_14_gram993_run : box27686_14_gram989_right.bind (run row27686Orientation.signs 49 0xa9402130321098b661a5a27382732173a073703296718261a62186217621a0212130321061a5a27382732173a073a62121303210a273217397319140213032109574857321735371974140312130321087a32173914387a175a1a471a37143717031) = box27686_14_gram993_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa9402130321098b661a5a27382732173a073703296718261a62186217621a0212130321061a5a27382732173a073a62121303210a273217397319140213032109574857321735371974140312130321087a32173914387a175a1a471a37143717031 box27686_14_gram993_run0_eq (box27686_14_gram993_run32_eq)

private def box27686_14_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram993_run32 0 0 1 10 (125436713359414) false).map Grid.toRows)
private def box27686_14_gram993_left : Option (Grid 12) := box27686_14_gram993_leftRows.map Grid.ofRows
private theorem box27686_14_gram993_left_eq : splitChild? row27686Orientation.signs box27686_14_gram993_run32 0 0 1 10 (125436713359414) false = box27686_14_gram993_left := by decide +kernel

private def box27686_14_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram993_run32 0 0 1 10 (125436713359414) true).map Grid.toRows)
private def box27686_14_gram993_right : Option (Grid 12) := box27686_14_gram993_rightRows.map Grid.ofRows
private theorem box27686_14_gram993_right_eq : splitChild? row27686Orientation.signs box27686_14_gram993_run32 0 0 1 10 (125436713359414) true = box27686_14_gram993_right := by decide +kernel

private def box27686_14_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram993_left.bind (run row27686Orientation.signs 31 0xa09490a3a983a07398a2a982a3828261a940984086b984a798b686a561a592a382a380a3a98392838573a27382739853954387a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_14_gram994_run0 : Option (Grid 12) := box27686_14_gram994_run0Rows.map Grid.ofRows
private theorem box27686_14_gram994_run0_eq : (box27686_14_gram993_left.bind (run row27686Orientation.signs 31 0xa09490a3a983a07398a2a982a3828261a940984086b984a798b686a561a592a382a380a3a98392838573a27382739853954387a175a154a1a471a371a621)) = box27686_14_gram994_run0 := by decide +kernel

private theorem box27686_14_gram994_run : box27686_14_gram993_left.bind (run row27686Orientation.signs 31 0xa09490a3a983a07398a2a982a3828261a940984086b984a798b686a561a592a382a380a3a98392838573a27382739853954387a175a154a1a471a371a621) = box27686_14_gram994_run0 :=
  box27686_14_gram994_run0_eq

def box27686_14_gram994 : Tree 12 := .close 31 0xa09490a3a983a07398a2a982a3828261a940984086b984a798b686a561a592a382a380a3a98392838573a27382739853954387a175a154a1a471a371a621
private theorem box27686_14_gram994_checked : box27686_14_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram993_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram994_run (by decide +kernel)

private def box27686_14_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram993_right.bind (run row27686Orientation.signs 32 0x64316321649063b996b8b39898b661a590a36072967186716471a05197314031a6217621a0216021a9409840914086b984a743a798b661a587a390a380a3a983a273a073807350739853954387a175a154a19671a471a371a62186217621a021))).map Grid.toRows)
private def box27686_14_gram995_run0 : Option (Grid 12) := box27686_14_gram995_run0Rows.map Grid.ofRows
private theorem box27686_14_gram995_run0_eq : (box27686_14_gram993_right.bind (run row27686Orientation.signs 32 0x64316321649063b996b8b39898b661a590a36072967186716471a05197314031a6217621a0216021a9409840914086b984a743a798b661a587a390a380a3a983a273a073807350739853954387a175a154a19671a471a371a62186217621a021)) = box27686_14_gram995_run0 := by decide +kernel

private def box27686_14_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram995_run0.bind (run row27686Orientation.signs 16 0x64316321649063b996b8b39898b661a590a36072967186716471a05197314031))).map Grid.toRows)
private def box27686_14_gram995_run32 : Option (Grid 12) := box27686_14_gram995_run32Rows.map Grid.ofRows
private theorem box27686_14_gram995_run32_eq : (box27686_14_gram995_run0.bind (run row27686Orientation.signs 16 0x64316321649063b996b8b39898b661a590a36072967186716471a05197314031)) = box27686_14_gram995_run32 := by decide +kernel

private theorem box27686_14_gram995_run : box27686_14_gram993_right.bind (run row27686Orientation.signs 48 0x64316321649063b996b8b39898b661a590a36072967186716471a05197314031a6217621a0216021a9409840914086b984a743a798b661a587a390a380a3a983a273a073807350739853954387a175a154a19671a471a371a62186217621a021) = box27686_14_gram995_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x64316321649063b996b8b39898b661a590a36072967186716471a05197314031a6217621a0216021a9409840914086b984a743a798b661a587a390a380a3a983a273a073807350739853954387a175a154a19671a471a371a62186217621a021 box27686_14_gram995_run0_eq (box27686_14_gram995_run32_eq)

def box27686_14_gram995 : Tree 12 := .close 48 0x64316321649063b996b8b39898b661a590a36072967186716471a05197314031a6217621a0216021a9409840914086b984a743a798b661a587a390a380a3a983a273a073807350739853954387a175a154a19671a471a371a62186217621a021
private theorem box27686_14_gram995_checked : box27686_14_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram993_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram995_run (by decide +kernel)

def box27686_14_gram993 : Tree 12 := .split 49 0xa9402130321098b661a5a27382732173a073703296718261a62186217621a0212130321061a5a27382732173a073a62121303210a273217397319140213032109574857321735371974140312130321087a32173914387a175a1a471a37143717031 1 10 (125436713359414) box27686_14_gram994 box27686_14_gram995
private theorem box27686_14_gram993_checked : box27686_14_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram989_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram993_run box27686_14_gram993_left_eq box27686_14_gram993_right_eq box27686_14_gram994_checked box27686_14_gram995_checked

def box27686_14_gram989 : Tree 12 := .split 33 0x61a52173a6212130321061a5a2732173a6212130321061a5a62121303210a27321737653635221303210527321736152213063203210527321736072a37153717031 1 7 (-55911361029230) box27686_14_gram990 box27686_14_gram993
private theorem box27686_14_gram989_checked : box27686_14_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram988_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram989_run box27686_14_gram989_left_eq box27686_14_gram989_right_eq box27686_14_gram990_checked box27686_14_gram993_checked

private def box27686_14_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram988_right.bind (run row27686Orientation.signs 11 0x52732173213032102173213032102130321021736372))).map Grid.toRows)
private def box27686_14_gram996_run0 : Option (Grid 12) := box27686_14_gram996_run0Rows.map Grid.ofRows
private theorem box27686_14_gram996_run0_eq : (box27686_14_gram988_right.bind (run row27686Orientation.signs 11 0x52732173213032102173213032102130321021736372)) = box27686_14_gram996_run0 := by decide +kernel

private theorem box27686_14_gram996_run : box27686_14_gram988_right.bind (run row27686Orientation.signs 11 0x52732173213032102173213032102130321021736372) = box27686_14_gram996_run0 :=
  box27686_14_gram996_run0_eq

private def box27686_14_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram996_run0 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram996_left : Option (Grid 12) := box27686_14_gram996_leftRows.map Grid.ofRows
private theorem box27686_14_gram996_left_eq : splitChild? row27686Orientation.signs box27686_14_gram996_run0 0 0 1 7 (-55911361029230) false = box27686_14_gram996_left := by decide +kernel

private def box27686_14_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram996_run0 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram996_right : Option (Grid 12) := box27686_14_gram996_rightRows.map Grid.ofRows
private theorem box27686_14_gram996_right_eq : splitChild? row27686Orientation.signs box27686_14_gram996_run0 0 0 1 7 (-55911361029230) true = box27686_14_gram996_right := by decide +kernel

private def box27686_14_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram996_left.bind (run row27686Orientation.signs 32 0x86b961a5a27321739671a621762132102173321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5217376a2a621321061a52173a621a9409840321061a584938473a273217380739741973191409810321087a32173a073807385715371a3414031321087a32173a6539143635275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_14_gram997_run0 : Option (Grid 12) := box27686_14_gram997_run0Rows.map Grid.ofRows
private theorem box27686_14_gram997_run0_eq : (box27686_14_gram996_left.bind (run row27686Orientation.signs 32 0x86b961a5a27321739671a621762132102173321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5217376a2a621321061a52173a621a9409840321061a584938473a273217380739741973191409810321087a32173a073807385715371a3414031321087a32173a6539143635275a1a471a3715371437170313210)) = box27686_14_gram997_run0 := by decide +kernel

private def box27686_14_gram997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram997_run0.bind (run row27686Orientation.signs 32 0x86b961a5a27321739671a621762132102173321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5217376a2a621321061a52173a621a94098403210))).map Grid.toRows)
private def box27686_14_gram997_run32 : Option (Grid 12) := box27686_14_gram997_run32Rows.map Grid.ofRows
private theorem box27686_14_gram997_run32_eq : (box27686_14_gram997_run0.bind (run row27686Orientation.signs 32 0x86b961a5a27321739671a621762132102173321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5217376a2a621321061a52173a621a94098403210)) = box27686_14_gram997_run32 := by decide +kernel

private def box27686_14_gram997_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram997_run32.bind (run row27686Orientation.signs 3 0x86b961a5a273))).map Grid.toRows)
private def box27686_14_gram997_run64 : Option (Grid 12) := box27686_14_gram997_run64Rows.map Grid.ofRows
private theorem box27686_14_gram997_run64_eq : (box27686_14_gram997_run32.bind (run row27686Orientation.signs 3 0x86b961a5a273)) = box27686_14_gram997_run64 := by decide +kernel

private theorem box27686_14_gram997_run : box27686_14_gram996_left.bind (run row27686Orientation.signs 67 0x86b961a5a27321739671a621762132102173321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5217376a2a621321061a52173a621a9409840321061a584938473a273217380739741973191409810321087a32173a073807385715371a3414031321087a32173a6539143635275a1a471a3715371437170313210) = box27686_14_gram997_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x86b961a5a27321739671a621762132102173321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5217376a2a621321061a52173a621a9409840321061a584938473a273217380739741973191409810321087a32173a073807385715371a3414031321087a32173a6539143635275a1a471a3715371437170313210 box27686_14_gram997_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x86b961a5a27321739671a621762132102173321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5217376a2a621321061a52173a621a94098403210 box27686_14_gram997_run32_eq (box27686_14_gram997_run64_eq))

private def box27686_14_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram997_run64 0 0 1 10 (125436713359414) false).map Grid.toRows)
private def box27686_14_gram997_left : Option (Grid 12) := box27686_14_gram997_leftRows.map Grid.ofRows
private theorem box27686_14_gram997_left_eq : splitChild? row27686Orientation.signs box27686_14_gram997_run64 0 0 1 10 (125436713359414) false = box27686_14_gram997_left := by decide +kernel

private def box27686_14_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram997_run64 0 0 1 10 (125436713359414) true).map Grid.toRows)
private def box27686_14_gram997_right : Option (Grid 12) := box27686_14_gram997_rightRows.map Grid.ofRows
private theorem box27686_14_gram997_right_eq : splitChild? row27686Orientation.signs box27686_14_gram997_run64 0 0 1 10 (125436713359414) true = box27686_14_gram997_right := by decide +kernel

private def box27686_14_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram997_left.bind (run row27686Orientation.signs 32 0x98b698a3a983984396718471a3418621a940984086b984a798b686a561a597a387a385a382a3a9838573a27382738173a07387a175a19671a471a371a341a62176213210))).map Grid.toRows)
private def box27686_14_gram998_run0 : Option (Grid 12) := box27686_14_gram998_run0Rows.map Grid.ofRows
private theorem box27686_14_gram998_run0_eq : (box27686_14_gram997_left.bind (run row27686Orientation.signs 32 0x98b698a3a983984396718471a3418621a940984086b984a798b686a561a597a387a385a382a3a9838573a27382738173a07387a175a19671a471a371a341a62176213210)) = box27686_14_gram998_run0 := by decide +kernel

private def box27686_14_gram998_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram998_run0.bind (run row27686Orientation.signs 2 0x98b698a3))).map Grid.toRows)
private def box27686_14_gram998_run32 : Option (Grid 12) := box27686_14_gram998_run32Rows.map Grid.ofRows
private theorem box27686_14_gram998_run32_eq : (box27686_14_gram998_run0.bind (run row27686Orientation.signs 2 0x98b698a3)) = box27686_14_gram998_run32 := by decide +kernel

private theorem box27686_14_gram998_run : box27686_14_gram997_left.bind (run row27686Orientation.signs 34 0x98b698a3a983984396718471a3418621a940984086b984a798b686a561a597a387a385a382a3a9838573a27382738173a07387a175a19671a471a371a341a62176213210) = box27686_14_gram998_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b698a3a983984396718471a3418621a940984086b984a798b686a561a597a387a385a382a3a9838573a27382738173a07387a175a19671a471a371a341a62176213210 box27686_14_gram998_run0_eq (box27686_14_gram998_run32_eq)

def box27686_14_gram998 : Tree 12 := .close 34 0x98b698a3a983984396718471a3418621a940984086b984a798b686a561a597a387a385a382a3a9838573a27382738173a07387a175a19671a471a371a341a62176213210
private theorem box27686_14_gram998_checked : box27686_14_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram997_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram998_run (by decide +kernel)

private def box27686_14_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram997_right.bind (run row27686Orientation.signs 16 0x86b996b898b696718621984084a761a587a382a3a27382738173807387a1a341))).map Grid.toRows)
private def box27686_14_gram999_run0 : Option (Grid 12) := box27686_14_gram999_run0Rows.map Grid.ofRows
private theorem box27686_14_gram999_run0_eq : (box27686_14_gram997_right.bind (run row27686Orientation.signs 16 0x86b996b898b696718621984084a761a587a382a3a27382738173807387a1a341)) = box27686_14_gram999_run0 := by decide +kernel

private theorem box27686_14_gram999_run : box27686_14_gram997_right.bind (run row27686Orientation.signs 16 0x86b996b898b696718621984084a761a587a382a3a27382738173807387a1a341) = box27686_14_gram999_run0 :=
  box27686_14_gram999_run0_eq

def box27686_14_gram999 : Tree 12 := .close 16 0x86b996b898b696718621984084a761a587a382a3a27382738173807387a1a341
private theorem box27686_14_gram999_checked : box27686_14_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram997_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram999_run (by decide +kernel)

def box27686_14_gram997 : Tree 12 := .split 67 0x86b961a5a27321739671a621762132102173321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5217376a2a621321061a52173a621a9409840321061a584938473a273217380739741973191409810321087a32173a073807385715371a3414031321087a32173a6539143635275a1a471a3715371437170313210 1 10 (125436713359414) box27686_14_gram998 box27686_14_gram999
private theorem box27686_14_gram997_checked : box27686_14_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram996_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram997_run box27686_14_gram997_left_eq box27686_14_gram997_right_eq box27686_14_gram998_checked box27686_14_gram999_checked

private def box27686_14_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram996_right.bind (run row27686Orientation.signs 32 0x98b69671862176212130321061a582732173a6212130321061a5a27321739571504197315031a62191402130321061a595748573547153714031a62161a587a3a2732173a65376539143635287a175a1a371537143717031))).map Grid.toRows)
private def box27686_14_gram1000_run0 : Option (Grid 12) := box27686_14_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1000_run0_eq : (box27686_14_gram996_right.bind (run row27686Orientation.signs 32 0x98b69671862176212130321061a582732173a6212130321061a5a27321739571504197315031a62191402130321061a595748573547153714031a62161a587a3a2732173a65376539143635287a175a1a371537143717031)) = box27686_14_gram1000_run0 := by decide +kernel

private def box27686_14_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1000_run0.bind (run row27686Orientation.signs 12 0x98b69671862176212130321061a582732173a62121303210))).map Grid.toRows)
private def box27686_14_gram1000_run32 : Option (Grid 12) := box27686_14_gram1000_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1000_run32_eq : (box27686_14_gram1000_run0.bind (run row27686Orientation.signs 12 0x98b69671862176212130321061a582732173a62121303210)) = box27686_14_gram1000_run32 := by decide +kernel

private theorem box27686_14_gram1000_run : box27686_14_gram996_right.bind (run row27686Orientation.signs 44 0x98b69671862176212130321061a582732173a6212130321061a5a27321739571504197315031a62191402130321061a595748573547153714031a62161a587a3a2732173a65376539143635287a175a1a371537143717031) = box27686_14_gram1000_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b69671862176212130321061a582732173a6212130321061a5a27321739571504197315031a62191402130321061a595748573547153714031a62161a587a3a2732173a65376539143635287a175a1a371537143717031 box27686_14_gram1000_run0_eq (box27686_14_gram1000_run32_eq)

private def box27686_14_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1000_run32 0 0 1 10 (125436713359414) false).map Grid.toRows)
private def box27686_14_gram1000_left : Option (Grid 12) := box27686_14_gram1000_leftRows.map Grid.ofRows
private theorem box27686_14_gram1000_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1000_run32 0 0 1 10 (125436713359414) false = box27686_14_gram1000_left := by decide +kernel

private def box27686_14_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1000_run32 0 0 1 10 (125436713359414) true).map Grid.toRows)
private def box27686_14_gram1000_right : Option (Grid 12) := box27686_14_gram1000_rightRows.map Grid.ofRows
private theorem box27686_14_gram1000_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1000_run32 0 0 1 10 (125436713359414) true = box27686_14_gram1000_right := by decide +kernel

private def box27686_14_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1000_left.bind (run row27686Orientation.signs 32 0x409898b696a5a974957495a3a9839783807384715471a6218621984084a798b686a561a587a385a382a380a384938573a27382738173a0738073985387a185a175a1a471a371a621))).map Grid.toRows)
private def box27686_14_gram1001_run0 : Option (Grid 12) := box27686_14_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1001_run0_eq : (box27686_14_gram1000_left.bind (run row27686Orientation.signs 32 0x409898b696a5a974957495a3a9839783807384715471a6218621984084a798b686a561a587a385a382a380a384938573a27382738173a0738073985387a185a175a1a471a371a621)) = box27686_14_gram1001_run0 := by decide +kernel

private def box27686_14_gram1001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1001_run0.bind (run row27686Orientation.signs 4 0x409898b696a5a974))).map Grid.toRows)
private def box27686_14_gram1001_run32 : Option (Grid 12) := box27686_14_gram1001_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1001_run32_eq : (box27686_14_gram1001_run0.bind (run row27686Orientation.signs 4 0x409898b696a5a974)) = box27686_14_gram1001_run32 := by decide +kernel

private theorem box27686_14_gram1001_run : box27686_14_gram1000_left.bind (run row27686Orientation.signs 36 0x409898b696a5a974957495a3a9839783807384715471a6218621984084a798b686a561a587a385a382a380a384938573a27382738173a0738073985387a185a175a1a471a371a621) = box27686_14_gram1001_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x409898b696a5a974957495a3a9839783807384715471a6218621984084a798b686a561a587a385a382a380a384938573a27382738173a0738073985387a185a175a1a471a371a621 box27686_14_gram1001_run0_eq (box27686_14_gram1001_run32_eq)

def box27686_14_gram1001 : Tree 12 := .close 36 0x409898b696a5a974957495a3a9839783807384715471a6218621984084a798b686a561a587a385a382a380a384938573a27382738173a0738073985387a185a175a1a471a371a621
private theorem box27686_14_gram1001_checked : box27686_14_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1000_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1001_run (by decide +kernel)

private def box27686_14_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1000_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a590a36052967186716471a0514031a621a940984084a743a7617587a380a38493a2735273a073807350739853954387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_14_gram1002_run0 : Option (Grid 12) := box27686_14_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1002_run0_eq : (box27686_14_gram1000_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a590a36052967186716471a0514031a621a940984084a743a7617587a380a38493a2735273a073807350739853954387a175a154a1a471a371a051)) = box27686_14_gram1002_run0 := by decide +kernel

private def box27686_14_gram1002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1002_run0.bind (run row27686Orientation.signs 4 0x6431649063b996b8))).map Grid.toRows)
private def box27686_14_gram1002_run32 : Option (Grid 12) := box27686_14_gram1002_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1002_run32_eq : (box27686_14_gram1002_run0.bind (run row27686Orientation.signs 4 0x6431649063b996b8)) = box27686_14_gram1002_run32 := by decide +kernel

private theorem box27686_14_gram1002_run : box27686_14_gram1000_right.bind (run row27686Orientation.signs 36 0x6431649063b996b8b39898b661a590a36052967186716471a0514031a621a940984084a743a7617587a380a38493a2735273a073807350739853954387a175a154a1a471a371a051) = box27686_14_gram1002_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x6431649063b996b8b39898b661a590a36052967186716471a0514031a621a940984084a743a7617587a380a38493a2735273a073807350739853954387a175a154a1a471a371a051 box27686_14_gram1002_run0_eq (box27686_14_gram1002_run32_eq)

def box27686_14_gram1002 : Tree 12 := .close 36 0x6431649063b996b8b39898b661a590a36052967186716471a0514031a621a940984084a743a7617587a380a38493a2735273a073807350739853954387a175a154a1a471a371a051
private theorem box27686_14_gram1002_checked : box27686_14_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1000_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1002_run (by decide +kernel)

def box27686_14_gram1000 : Tree 12 := .split 44 0x98b69671862176212130321061a582732173a6212130321061a5a27321739571504197315031a62191402130321061a595748573547153714031a62161a587a3a2732173a65376539143635287a175a1a371537143717031 1 10 (125436713359414) box27686_14_gram1001 box27686_14_gram1002
private theorem box27686_14_gram1000_checked : box27686_14_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram996_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1000_run box27686_14_gram1000_left_eq box27686_14_gram1000_right_eq box27686_14_gram1001_checked box27686_14_gram1002_checked

def box27686_14_gram996 : Tree 12 := .split 11 0x52732173213032102173213032102130321021736372 1 7 (-55911361029230) box27686_14_gram997 box27686_14_gram1000
private theorem box27686_14_gram996_checked : box27686_14_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram988_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram996_run box27686_14_gram996_left_eq box27686_14_gram996_right_eq box27686_14_gram997_checked box27686_14_gram1000_checked

def box27686_14_gram988 : Tree 12 := .split 6 0x5371a941437575a154a1a471 3 7 (27071641644031) box27686_14_gram989 box27686_14_gram996
theorem box27686_14_gram988_checked : box27686_14_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram987_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram988_run box27686_14_gram988_left_eq box27686_14_gram988_right_eq box27686_14_gram989_checked box27686_14_gram996_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
