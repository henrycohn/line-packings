module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1089_left.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram1090_run0 : Option (Grid 12) := box27686_16_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1090_run0_eq : (box27686_16_gram1089_left.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471)) = box27686_16_gram1090_run0 := by decide +kernel

private theorem box27686_16_gram1090_run : box27686_16_gram1089_left.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471) = box27686_16_gram1090_run0 :=
  box27686_16_gram1090_run0_eq

private def box27686_16_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1090_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram1090_left : Option (Grid 12) := box27686_16_gram1090_leftRows.map Grid.ofRows
private theorem box27686_16_gram1090_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1090_run0 0 0 3 7 (27866141072741) false = box27686_16_gram1090_left := by decide +kernel

private def box27686_16_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1090_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram1090_right : Option (Grid 12) := box27686_16_gram1090_rightRows.map Grid.ofRows
private theorem box27686_16_gram1090_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1090_run0 0 0 3 7 (27866141072741) true = box27686_16_gram1090_right := by decide +kernel

private def box27686_16_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1090_left.bind (run row27686Orientation.signs 9 0x7653635261525273637232102173a9535371))).map Grid.toRows)
private def box27686_16_gram1091_run0 : Option (Grid 12) := box27686_16_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1091_run0_eq : (box27686_16_gram1090_left.bind (run row27686Orientation.signs 9 0x7653635261525273637232102173a9535371)) = box27686_16_gram1091_run0 := by decide +kernel

private theorem box27686_16_gram1091_run : box27686_16_gram1090_left.bind (run row27686Orientation.signs 9 0x7653635261525273637232102173a9535371) = box27686_16_gram1091_run0 :=
  box27686_16_gram1091_run0_eq

private def box27686_16_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1091_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1091_left : Option (Grid 12) := box27686_16_gram1091_leftRows.map Grid.ofRows
private theorem box27686_16_gram1091_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1091_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram1091_left := by decide +kernel

private def box27686_16_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1091_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1091_right : Option (Grid 12) := box27686_16_gram1091_rightRows.map Grid.ofRows
private theorem box27686_16_gram1091_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1091_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram1091_right := by decide +kernel

private def box27686_16_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1091_left.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a52173a6213210a2732173321021733210217332108571403187a321739143a3715371437170312130))).map Grid.toRows)
private def box27686_16_gram1092_run0 : Option (Grid 12) := box27686_16_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1092_run0_eq : (box27686_16_gram1091_left.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a52173a6213210a2732173321021733210217332108571403187a321739143a3715371437170312130)) = box27686_16_gram1092_run0 := by decide +kernel

private def box27686_16_gram1092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1092_run0.bind (run row27686Orientation.signs 8 0x61a5a2732173a621321061a5a2732173))).map Grid.toRows)
private def box27686_16_gram1092_run32 : Option (Grid 12) := box27686_16_gram1092_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1092_run32_eq : (box27686_16_gram1092_run0.bind (run row27686Orientation.signs 8 0x61a5a2732173a621321061a5a2732173)) = box27686_16_gram1092_run32 := by decide +kernel

private theorem box27686_16_gram1092_run : box27686_16_gram1091_left.bind (run row27686Orientation.signs 40 0x61a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a52173a6213210a2732173321021733210217332108571403187a321739143a3715371437170312130) = box27686_16_gram1092_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a52173a6213210a2732173321021733210217332108571403187a321739143a3715371437170312130 box27686_16_gram1092_run0_eq (box27686_16_gram1092_run32_eq)

private def box27686_16_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1092_run32 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1092_left : Option (Grid 12) := box27686_16_gram1092_leftRows.map Grid.ofRows
private theorem box27686_16_gram1092_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1092_run32 0 0 1 10 (126057776740888) false = box27686_16_gram1092_left := by decide +kernel

private def box27686_16_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1092_run32 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1092_right : Option (Grid 12) := box27686_16_gram1092_rightRows.map Grid.ofRows
private theorem box27686_16_gram1092_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1092_run32 0 0 1 10 (126057776740888) true = box27686_16_gram1092_right := by decide +kernel

private def box27686_16_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1092_left.bind (run row27686Orientation.signs 29 0x86b996b898b696719731862176219840914084a761a587a382a380a38493a273827381732173a07380739853954387a154a1a471a371a6213210))).map Grid.toRows)
private def box27686_16_gram1093_run0 : Option (Grid 12) := box27686_16_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1093_run0_eq : (box27686_16_gram1092_left.bind (run row27686Orientation.signs 29 0x86b996b898b696719731862176219840914084a761a587a382a380a38493a273827381732173a07380739853954387a154a1a471a371a6213210)) = box27686_16_gram1093_run0 := by decide +kernel

private theorem box27686_16_gram1093_run : box27686_16_gram1092_left.bind (run row27686Orientation.signs 29 0x86b996b898b696719731862176219840914084a761a587a382a380a38493a273827381732173a07380739853954387a154a1a471a371a6213210) = box27686_16_gram1093_run0 :=
  box27686_16_gram1093_run0_eq

def box27686_16_gram1093 : Tree 12 := .close 29 0x86b996b898b696719731862176219840914084a761a587a382a380a38493a273827381732173a07380739853954387a154a1a471a371a6213210
private theorem box27686_16_gram1093_checked : box27686_16_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1092_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1093_run (by decide +kernel)

private def box27686_16_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1092_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967197419731862163219840914086b961a582a390a38493a98382738173807396718471a3419731a6217621a9409840914084a761a587a380a38493a273a07380739853954387a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_16_gram1094_run0 : Option (Grid 12) := box27686_16_gram1094_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1094_run0_eq : (box27686_16_gram1092_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967197419731862163219840914086b961a582a390a38493a98382738173807396718471a3419731a6217621a9409840914084a761a587a380a38493a273a07380739853954387a154a182a1a471a371a621)) = box27686_16_gram1094_run0 := by decide +kernel

private def box27686_16_gram1094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1094_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967197419731862163219840914086b961a5))).map Grid.toRows)
private def box27686_16_gram1094_run32 : Option (Grid 12) := box27686_16_gram1094_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1094_run32_eq : (box27686_16_gram1094_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967197419731862163219840914086b961a5)) = box27686_16_gram1094_run32 := by decide +kernel

private theorem box27686_16_gram1094_run : box27686_16_gram1092_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b6967197419731862163219840914086b961a582a390a38493a98382738173807396718471a3419731a6217621a9409840914084a761a587a380a38493a273a07380739853954387a154a182a1a471a371a621) = box27686_16_gram1094_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b6967197419731862163219840914086b961a582a390a38493a98382738173807396718471a3419731a6217621a9409840914084a761a587a380a38493a273a07380739853954387a154a182a1a471a371a621 box27686_16_gram1094_run0_eq (box27686_16_gram1094_run32_eq)

def box27686_16_gram1094 : Tree 12 := .close 45 0x63b996b8b39898b6967197419731862163219840914086b961a582a390a38493a98382738173807396718471a3419731a6217621a9409840914084a761a587a380a38493a273a07380739853954387a154a182a1a471a371a621
private theorem box27686_16_gram1094_checked : box27686_16_gram1094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1092_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1094_run (by decide +kernel)

def box27686_16_gram1092 : Tree 12 := .split 40 0x61a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a52173a6213210a2732173321021733210217332108571403187a321739143a3715371437170312130 1 10 (126057776740888) box27686_16_gram1093 box27686_16_gram1094
private theorem box27686_16_gram1092_checked : box27686_16_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1091_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1092_run box27686_16_gram1092_left_eq box27686_16_gram1092_right_eq box27686_16_gram1093_checked box27686_16_gram1094_checked

private def box27686_16_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1091_right.bind (run row27686Orientation.signs 32 0x98b661a5a27370329671a621862176212130321061a5a27382732173a6212130321061a5a27321739731a62191402130321061a58573217353714031a6212130321087a3a2732173a073914387a175a1a3714371))).map Grid.toRows)
private def box27686_16_gram1095_run0 : Option (Grid 12) := box27686_16_gram1095_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1095_run0_eq : (box27686_16_gram1091_right.bind (run row27686Orientation.signs 32 0x98b661a5a27370329671a621862176212130321061a5a27382732173a6212130321061a5a27321739731a62191402130321061a58573217353714031a6212130321087a3a2732173a073914387a175a1a3714371)) = box27686_16_gram1095_run0 := by decide +kernel

private def box27686_16_gram1095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1095_run0.bind (run row27686Orientation.signs 10 0x98b661a5a27370329671a6218621762121303210))).map Grid.toRows)
private def box27686_16_gram1095_run32 : Option (Grid 12) := box27686_16_gram1095_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1095_run32_eq : (box27686_16_gram1095_run0.bind (run row27686Orientation.signs 10 0x98b661a5a27370329671a6218621762121303210)) = box27686_16_gram1095_run32 := by decide +kernel

private theorem box27686_16_gram1095_run : box27686_16_gram1091_right.bind (run row27686Orientation.signs 42 0x98b661a5a27370329671a621862176212130321061a5a27382732173a6212130321061a5a27321739731a62191402130321061a58573217353714031a6212130321087a3a2732173a073914387a175a1a3714371) = box27686_16_gram1095_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b661a5a27370329671a621862176212130321061a5a27382732173a6212130321061a5a27321739731a62191402130321061a58573217353714031a6212130321087a3a2732173a073914387a175a1a3714371 box27686_16_gram1095_run0_eq (box27686_16_gram1095_run32_eq)

private def box27686_16_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1095_run32 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1095_left : Option (Grid 12) := box27686_16_gram1095_leftRows.map Grid.ofRows
private theorem box27686_16_gram1095_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1095_run32 0 0 1 10 (126057776740888) false = box27686_16_gram1095_left := by decide +kernel

private def box27686_16_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1095_run32 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1095_right : Option (Grid 12) := box27686_16_gram1095_rightRows.map Grid.ofRows
private theorem box27686_16_gram1095_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1095_run32 0 0 1 10 (126057776740888) true = box27686_16_gram1095_right := by decide +kernel

private def box27686_16_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1095_left.bind (run row27686Orientation.signs 25 0x96b898b6967186217621984084a761a587a382a380a38493a2738273a07380739853954387a154a1a471a3718261a621a021))).map Grid.toRows)
private def box27686_16_gram1096_run0 : Option (Grid 12) := box27686_16_gram1096_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1096_run0_eq : (box27686_16_gram1095_left.bind (run row27686Orientation.signs 25 0x96b898b6967186217621984084a761a587a382a380a38493a2738273a07380739853954387a154a1a471a3718261a621a021)) = box27686_16_gram1096_run0 := by decide +kernel

private theorem box27686_16_gram1096_run : box27686_16_gram1095_left.bind (run row27686Orientation.signs 25 0x96b898b6967186217621984084a761a587a382a380a38493a2738273a07380739853954387a154a1a471a3718261a621a021) = box27686_16_gram1096_run0 :=
  box27686_16_gram1096_run0_eq

def box27686_16_gram1096 : Tree 12 := .close 25 0x96b898b6967186217621984084a761a587a382a380a38493a2738273a07380739853954387a154a1a471a3718261a621a021
private theorem box27686_16_gram1096_checked : box27686_16_gram1096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1095_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1096_run (by decide +kernel)

private def box27686_16_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1095_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596a375a3a65398a2a382763282618621a94086b963b9b39898b692a390a3a9839853967163718261a0519731503186217621a940914086b998b661a590a38573827350739853954391439671547153714031a62186217621a94043a761a587a38573a273a07387a175a182a1a471a371a621a021))).map Grid.toRows)
private def box27686_16_gram1097_run0 : Option (Grid 12) := box27686_16_gram1097_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1097_run0_eq : (box27686_16_gram1095_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596a375a3a65398a2a382763282618621a94086b963b9b39898b692a390a3a9839853967163718261a0519731503186217621a940914086b998b661a590a38573827350739853954391439671547153714031a62186217621a94043a761a587a38573a273a07387a175a182a1a471a371a621a021)) = box27686_16_gram1097_run0 := by decide +kernel

private def box27686_16_gram1097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1097_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6637596a375a3a65398a2a382763282618621a94086b963b9b39898b692a390a3a9839853967163718261a0519731503186217621a940))).map Grid.toRows)
private def box27686_16_gram1097_run32 : Option (Grid 12) := box27686_16_gram1097_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1097_run32_eq : (box27686_16_gram1097_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6637596a375a3a65398a2a382763282618621a94086b963b9b39898b692a390a3a9839853967163718261a0519731503186217621a940)) = box27686_16_gram1097_run32 := by decide +kernel

private theorem box27686_16_gram1097_run : box27686_16_gram1095_right.bind (run row27686Orientation.signs 63 0x63b996b8b39898b6637596a375a3a65398a2a382763282618621a94086b963b9b39898b692a390a3a9839853967163718261a0519731503186217621a940914086b998b661a590a38573827350739853954391439671547153714031a62186217621a94043a761a587a38573a273a07387a175a182a1a471a371a621a021) = box27686_16_gram1097_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x63b996b8b39898b6637596a375a3a65398a2a382763282618621a94086b963b9b39898b692a390a3a9839853967163718261a0519731503186217621a940914086b998b661a590a38573827350739853954391439671547153714031a62186217621a94043a761a587a38573a273a07387a175a182a1a471a371a621a021 box27686_16_gram1097_run0_eq (box27686_16_gram1097_run32_eq)

def box27686_16_gram1097 : Tree 12 := .close 63 0x63b996b8b39898b6637596a375a3a65398a2a382763282618621a94086b963b9b39898b692a390a3a9839853967163718261a0519731503186217621a940914086b998b661a590a38573827350739853954391439671547153714031a62186217621a94043a761a587a38573a273a07387a175a182a1a471a371a621a021
private theorem box27686_16_gram1097_checked : box27686_16_gram1097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1095_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1097_run (by decide +kernel)

def box27686_16_gram1095 : Tree 12 := .split 42 0x98b661a5a27370329671a621862176212130321061a5a27382732173a6212130321061a5a27321739731a62191402130321061a58573217353714031a6212130321087a3a2732173a073914387a175a1a3714371 1 10 (126057776740888) box27686_16_gram1096 box27686_16_gram1097
private theorem box27686_16_gram1095_checked : box27686_16_gram1095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1091_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1095_run box27686_16_gram1095_left_eq box27686_16_gram1095_right_eq box27686_16_gram1096_checked box27686_16_gram1097_checked

def box27686_16_gram1091 : Tree 12 := .split 9 0x7653635261525273637232102173a9535371 1 7 (-56861732013596) box27686_16_gram1092 box27686_16_gram1095
private theorem box27686_16_gram1091_checked : box27686_16_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1090_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1091_run box27686_16_gram1091_left_eq box27686_16_gram1091_right_eq box27686_16_gram1092_checked box27686_16_gram1095_checked

private def box27686_16_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1090_right.bind (run row27686Orientation.signs 1 0x2173))).map Grid.toRows)
private def box27686_16_gram1098_run0 : Option (Grid 12) := box27686_16_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1098_run0_eq : (box27686_16_gram1090_right.bind (run row27686Orientation.signs 1 0x2173)) = box27686_16_gram1098_run0 := by decide +kernel

private theorem box27686_16_gram1098_run : box27686_16_gram1090_right.bind (run row27686Orientation.signs 1 0x2173) = box27686_16_gram1098_run0 :=
  box27686_16_gram1098_run0_eq

private def box27686_16_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1098_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1098_left : Option (Grid 12) := box27686_16_gram1098_leftRows.map Grid.ofRows
private theorem box27686_16_gram1098_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1098_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram1098_left := by decide +kernel

private def box27686_16_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1098_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1098_right : Option (Grid 12) := box27686_16_gram1098_rightRows.map Grid.ofRows
private theorem box27686_16_gram1098_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1098_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram1098_right := by decide +kernel

private def box27686_16_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1098_left.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5a62161a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5a273217332102173a653635297419140321084935273217398715371a34197314031321087a321739143637275a1a471a371437170313210))).map Grid.toRows)
private def box27686_16_gram1099_run0 : Option (Grid 12) := box27686_16_gram1099_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1099_run0_eq : (box27686_16_gram1098_left.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5a62161a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5a273217332102173a653635297419140321084935273217398715371a34197314031321087a321739143637275a1a471a371437170313210)) = box27686_16_gram1099_run0 := by decide +kernel

private def box27686_16_gram1099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1099_run0.bind (run row27686Orientation.signs 23 0x61a5a2732173a621321061a5a62161a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a273))).map Grid.toRows)
private def box27686_16_gram1099_run32 : Option (Grid 12) := box27686_16_gram1099_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1099_run32_eq : (box27686_16_gram1099_run0.bind (run row27686Orientation.signs 23 0x61a5a2732173a621321061a5a62161a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a273)) = box27686_16_gram1099_run32 := by decide +kernel

private theorem box27686_16_gram1099_run : box27686_16_gram1098_left.bind (run row27686Orientation.signs 55 0x61a5a2732173a621321061a5a62161a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5a273217332102173a653635297419140321084935273217398715371a34197314031321087a321739143637275a1a471a371437170313210) = box27686_16_gram1099_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x61a5a2732173a621321061a5a62161a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5a273217332102173a653635297419140321084935273217398715371a34197314031321087a321739143637275a1a471a371437170313210 box27686_16_gram1099_run0_eq (box27686_16_gram1099_run32_eq)

private def box27686_16_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1099_run32 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1099_left : Option (Grid 12) := box27686_16_gram1099_leftRows.map Grid.ofRows
private theorem box27686_16_gram1099_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1099_run32 0 0 1 10 (126057776740888) false = box27686_16_gram1099_left := by decide +kernel

private def box27686_16_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1099_run32 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1099_right : Option (Grid 12) := box27686_16_gram1099_rightRows.map Grid.ofRows
private theorem box27686_16_gram1099_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1099_run32 0 0 1 10 (126057776740888) true = box27686_16_gram1099_right := by decide +kernel

private def box27686_16_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1099_left.bind (run row27686Orientation.signs 31 0x862186b996b898b661a582738173984396718471a62186217621984084a761a587a382a380a3a273827381732173a07376a287a1a471a371a341a6213210))).map Grid.toRows)
private def box27686_16_gram1100_run0 : Option (Grid 12) := box27686_16_gram1100_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1100_run0_eq : (box27686_16_gram1099_left.bind (run row27686Orientation.signs 31 0x862186b996b898b661a582738173984396718471a62186217621984084a761a587a382a380a3a273827381732173a07376a287a1a471a371a341a6213210)) = box27686_16_gram1100_run0 := by decide +kernel

private theorem box27686_16_gram1100_run : box27686_16_gram1099_left.bind (run row27686Orientation.signs 31 0x862186b996b898b661a582738173984396718471a62186217621984084a761a587a382a380a3a273827381732173a07376a287a1a471a371a341a6213210) = box27686_16_gram1100_run0 :=
  box27686_16_gram1100_run0_eq

def box27686_16_gram1100 : Tree 12 := .close 31 0x862186b996b898b661a582738173984396718471a62186217621984084a761a587a382a380a3a273827381732173a07376a287a1a471a371a341a6213210
private theorem box27686_16_gram1100_checked : box27686_16_gram1100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1099_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1100_run (by decide +kernel)

private def box27686_16_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1099_right.bind (run row27686Orientation.signs 23 0x86b996b898b6967186217621984061a582a382738173807376a282a184719731a62184a761a587a3a27387a1a341))).map Grid.toRows)
private def box27686_16_gram1101_run0 : Option (Grid 12) := box27686_16_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1101_run0_eq : (box27686_16_gram1099_right.bind (run row27686Orientation.signs 23 0x86b996b898b6967186217621984061a582a382738173807376a282a184719731a62184a761a587a3a27387a1a341)) = box27686_16_gram1101_run0 := by decide +kernel

private theorem box27686_16_gram1101_run : box27686_16_gram1099_right.bind (run row27686Orientation.signs 23 0x86b996b898b6967186217621984061a582a382738173807376a282a184719731a62184a761a587a3a27387a1a341) = box27686_16_gram1101_run0 :=
  box27686_16_gram1101_run0_eq

def box27686_16_gram1101 : Tree 12 := .close 23 0x86b996b898b6967186217621984061a582a382738173807376a282a184719731a62184a761a587a3a27387a1a341
private theorem box27686_16_gram1101_checked : box27686_16_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1099_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1101_run (by decide +kernel)

def box27686_16_gram1099 : Tree 12 := .split 55 0x61a5a2732173a621321061a5a62161a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a621321061a5a273217332102173a653635297419140321084935273217398715371a34197314031321087a321739143637275a1a471a371437170313210 1 10 (126057776740888) box27686_16_gram1100 box27686_16_gram1101
private theorem box27686_16_gram1099_checked : box27686_16_gram1099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1098_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1099_run box27686_16_gram1099_left_eq box27686_16_gram1099_right_eq box27686_16_gram1100_checked box27686_16_gram1101_checked

private def box27686_16_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1098_right.bind (run row27686Orientation.signs 29 0x76212130321061a521739731a62191402130321061a5a273a6537653635240312130321087a35273217391436372a37153714371703121303210))).map Grid.toRows)
private def box27686_16_gram1102_run0 : Option (Grid 12) := box27686_16_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1102_run0_eq : (box27686_16_gram1098_right.bind (run row27686Orientation.signs 29 0x76212130321061a521739731a62191402130321061a5a273a6537653635240312130321087a35273217391436372a37153714371703121303210)) = box27686_16_gram1102_run0 := by decide +kernel

private theorem box27686_16_gram1102_run : box27686_16_gram1098_right.bind (run row27686Orientation.signs 29 0x76212130321061a521739731a62191402130321061a5a273a6537653635240312130321087a35273217391436372a37153714371703121303210) = box27686_16_gram1102_run0 :=
  box27686_16_gram1102_run0_eq

private def box27686_16_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1102_run0 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1102_left : Option (Grid 12) := box27686_16_gram1102_leftRows.map Grid.ofRows
private theorem box27686_16_gram1102_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1102_run0 0 0 1 10 (126057776740888) false = box27686_16_gram1102_left := by decide +kernel

private def box27686_16_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1102_run0 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1102_right : Option (Grid 12) := box27686_16_gram1102_rightRows.map Grid.ofRows
private theorem box27686_16_gram1102_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1102_run0 0 0 1 10 (126057776740888) true = box27686_16_gram1102_right := by decide +kernel

private def box27686_16_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1102_left.bind (run row27686Orientation.signs 19 0x86b996b898b696718621984084a7617587a382a380a3a27382738173a07387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram1103_run0 : Option (Grid 12) := box27686_16_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1103_run0_eq : (box27686_16_gram1102_left.bind (run row27686Orientation.signs 19 0x86b996b898b696718621984084a7617587a382a380a3a27382738173a07387a175a1a471a371)) = box27686_16_gram1103_run0 := by decide +kernel

private theorem box27686_16_gram1103_run : box27686_16_gram1102_left.bind (run row27686Orientation.signs 19 0x86b996b898b696718621984084a7617587a382a380a3a27382738173a07387a175a1a471a371) = box27686_16_gram1103_run0 :=
  box27686_16_gram1103_run0_eq

def box27686_16_gram1103 : Tree 12 := .close 19 0x86b996b898b696718621984084a7617587a382a380a3a27382738173a07387a175a1a471a371
private theorem box27686_16_gram1103_checked : box27686_16_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1102_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1103_run (by decide +kernel)

private def box27686_16_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1102_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371973186219840914086b998b661a582a390a3849382738173807391439671867170514031a621a940984084a743a76175a97487a380a3a273a0738073507387a175a182a1a471a371))).map Grid.toRows)
private def box27686_16_gram1104_run0 : Option (Grid 12) := box27686_16_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1104_run0_eq : (box27686_16_gram1102_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371973186219840914086b998b661a582a390a3849382738173807391439671867170514031a621a940984084a743a76175a97487a380a3a273a0738073507387a175a182a1a471a371)) = box27686_16_gram1104_run0 := by decide +kernel

private def box27686_16_gram1104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1104_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967163719731862198409140))).map Grid.toRows)
private def box27686_16_gram1104_run32 : Option (Grid 12) := box27686_16_gram1104_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1104_run32_eq : (box27686_16_gram1104_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967163719731862198409140)) = box27686_16_gram1104_run32 := by decide +kernel

private theorem box27686_16_gram1104_run : box27686_16_gram1102_right.bind (run row27686Orientation.signs 42 0x63b996b8b39898b696716371973186219840914086b998b661a582a390a3849382738173807391439671867170514031a621a940984084a743a76175a97487a380a3a273a0738073507387a175a182a1a471a371) = box27686_16_gram1104_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b696716371973186219840914086b998b661a582a390a3849382738173807391439671867170514031a621a940984084a743a76175a97487a380a3a273a0738073507387a175a182a1a471a371 box27686_16_gram1104_run0_eq (box27686_16_gram1104_run32_eq)

def box27686_16_gram1104 : Tree 12 := .close 42 0x63b996b8b39898b696716371973186219840914086b998b661a582a390a3849382738173807391439671867170514031a621a940984084a743a76175a97487a380a3a273a0738073507387a175a182a1a471a371
private theorem box27686_16_gram1104_checked : box27686_16_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1102_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1104_run (by decide +kernel)

def box27686_16_gram1102 : Tree 12 := .split 29 0x76212130321061a521739731a62191402130321061a5a273a6537653635240312130321087a35273217391436372a37153714371703121303210 1 10 (126057776740888) box27686_16_gram1103 box27686_16_gram1104
private theorem box27686_16_gram1102_checked : box27686_16_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1098_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1102_run box27686_16_gram1102_left_eq box27686_16_gram1102_right_eq box27686_16_gram1103_checked box27686_16_gram1104_checked

def box27686_16_gram1098 : Tree 12 := .split 1 0x2173 1 7 (-56861732013596) box27686_16_gram1099 box27686_16_gram1102
private theorem box27686_16_gram1098_checked : box27686_16_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1090_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1098_run box27686_16_gram1098_left_eq box27686_16_gram1098_right_eq box27686_16_gram1099_checked box27686_16_gram1102_checked

def box27686_16_gram1090 : Tree 12 := .split 5 0x9541437575a154a1a471 3 7 (27866141072741) box27686_16_gram1091 box27686_16_gram1098
theorem box27686_16_gram1090_checked : box27686_16_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1089_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1090_run box27686_16_gram1090_left_eq box27686_16_gram1090_right_eq box27686_16_gram1091_checked box27686_16_gram1098_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
