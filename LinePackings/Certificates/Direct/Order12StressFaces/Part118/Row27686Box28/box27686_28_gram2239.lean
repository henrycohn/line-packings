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
private def box27686_28_gram2239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2227_right.bind (run row27686Orientation.signs 2 0x61a575a1))).map Grid.toRows)
private def box27686_28_gram2239_run0 : Option (Grid 12) := box27686_28_gram2239_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2239_run0_eq : (box27686_28_gram2227_right.bind (run row27686Orientation.signs 2 0x61a575a1)) = box27686_28_gram2239_run0 := by decide +kernel

private theorem box27686_28_gram2239_run : box27686_28_gram2227_right.bind (run row27686Orientation.signs 2 0x61a575a1) = box27686_28_gram2239_run0 :=
  box27686_28_gram2239_run0_eq

private def box27686_28_gram2239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2239_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2239_left : Option (Grid 12) := box27686_28_gram2239_leftRows.map Grid.ofRows
private theorem box27686_28_gram2239_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2239_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2239_left := by decide +kernel

private def box27686_28_gram2239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2239_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2239_right : Option (Grid 12) := box27686_28_gram2239_rightRows.map Grid.ofRows
private theorem box27686_28_gram2239_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2239_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2239_right := by decide +kernel

private def box27686_28_gram2240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2239_left.bind (run row27686Orientation.signs 3 0x503143a75371))).map Grid.toRows)
private def box27686_28_gram2240_run0 : Option (Grid 12) := box27686_28_gram2240_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2240_run0_eq : (box27686_28_gram2239_left.bind (run row27686Orientation.signs 3 0x503143a75371)) = box27686_28_gram2240_run0 := by decide +kernel

private theorem box27686_28_gram2240_run : box27686_28_gram2239_left.bind (run row27686Orientation.signs 3 0x503143a75371) = box27686_28_gram2240_run0 :=
  box27686_28_gram2240_run0_eq

private def box27686_28_gram2240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2240_run0 0 0 3 7 (38598383364183) false).map Grid.toRows)
private def box27686_28_gram2240_left : Option (Grid 12) := box27686_28_gram2240_leftRows.map Grid.ofRows
private theorem box27686_28_gram2240_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2240_run0 0 0 3 7 (38598383364183) false = box27686_28_gram2240_left := by decide +kernel

private def box27686_28_gram2240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2240_run0 0 0 3 7 (38598383364183) true).map Grid.toRows)
private def box27686_28_gram2240_right : Option (Grid 12) := box27686_28_gram2240_rightRows.map Grid.ofRows
private theorem box27686_28_gram2240_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2240_run0 0 0 3 7 (38598383364183) true = box27686_28_gram2240_right := by decide +kernel

private def box27686_28_gram2241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2240_left.bind (run row27686Orientation.signs 9 0x217332102173321021733210217343717031))).map Grid.toRows)
private def box27686_28_gram2241_run0 : Option (Grid 12) := box27686_28_gram2241_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2241_run0_eq : (box27686_28_gram2240_left.bind (run row27686Orientation.signs 9 0x217332102173321021733210217343717031)) = box27686_28_gram2241_run0 := by decide +kernel

private theorem box27686_28_gram2241_run : box27686_28_gram2240_left.bind (run row27686Orientation.signs 9 0x217332102173321021733210217343717031) = box27686_28_gram2241_run0 :=
  box27686_28_gram2241_run0_eq

private def box27686_28_gram2241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2241_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2241_left : Option (Grid 12) := box27686_28_gram2241_leftRows.map Grid.ofRows
private theorem box27686_28_gram2241_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2241_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2241_left := by decide +kernel

private def box27686_28_gram2241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2241_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2241_right : Option (Grid 12) := box27686_28_gram2241_rightRows.map Grid.ofRows
private theorem box27686_28_gram2241_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2241_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2241_right := by decide +kernel

private def box27686_28_gram2242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2241_left.bind (run row27686Orientation.signs 24 0x86219140321061a58573827381739143904353714031a62143a761a5957487a3a27387a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_28_gram2242_run0 : Option (Grid 12) := box27686_28_gram2242_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2242_run0_eq : (box27686_28_gram2241_left.bind (run row27686Orientation.signs 24 0x86219140321061a58573827381739143904353714031a62143a761a5957487a3a27387a175a154a182a1a471a371a621)) = box27686_28_gram2242_run0 := by decide +kernel

private theorem box27686_28_gram2242_run : box27686_28_gram2241_left.bind (run row27686Orientation.signs 24 0x86219140321061a58573827381739143904353714031a62143a761a5957487a3a27387a175a154a182a1a471a371a621) = box27686_28_gram2242_run0 :=
  box27686_28_gram2242_run0_eq

private def box27686_28_gram2242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2242_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram2242_left : Option (Grid 12) := box27686_28_gram2242_leftRows.map Grid.ofRows
private theorem box27686_28_gram2242_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2242_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram2242_left := by decide +kernel

private def box27686_28_gram2242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2242_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram2242_right : Option (Grid 12) := box27686_28_gram2242_rightRows.map Grid.ofRows
private theorem box27686_28_gram2242_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2242_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram2242_right := by decide +kernel

private def box27686_28_gram2243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2242_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6987381739671973186217621984086b984a781a798b6617587a382a380a3b193a2732173a07398539543914375a196719571a4715471a3715371437197317621))).map Grid.toRows)
private def box27686_28_gram2243_run0 : Option (Grid 12) := box27686_28_gram2243_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2243_run0_eq : (box27686_28_gram2242_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6987381739671973186217621984086b984a781a798b6617587a382a380a3b193a2732173a07398539543914375a196719571a4715471a3715371437197317621)) = box27686_28_gram2243_run0 := by decide +kernel

private def box27686_28_gram2243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2243_run0.bind (run row27686Orientation.signs 3 0x61b8b19898b6))).map Grid.toRows)
private def box27686_28_gram2243_run32 : Option (Grid 12) := box27686_28_gram2243_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2243_run32_eq : (box27686_28_gram2243_run0.bind (run row27686Orientation.signs 3 0x61b8b19898b6)) = box27686_28_gram2243_run32 := by decide +kernel

private theorem box27686_28_gram2243_run : box27686_28_gram2242_left.bind (run row27686Orientation.signs 35 0x61b8b19898b6987381739671973186217621984086b984a781a798b6617587a382a380a3b193a2732173a07398539543914375a196719571a4715471a3715371437197317621) = box27686_28_gram2243_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x61b8b19898b6987381739671973186217621984086b984a781a798b6617587a382a380a3b193a2732173a07398539543914375a196719571a4715471a3715371437197317621 box27686_28_gram2243_run0_eq (box27686_28_gram2243_run32_eq)

def box27686_28_gram2243 : Tree 12 := .close 35 0x61b8b19898b6987381739671973186217621984086b984a781a798b6617587a382a380a3b193a2732173a07398539543914375a196719571a4715471a3715371437197317621
private theorem box27686_28_gram2243_checked : box27686_28_gram2243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2242_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2243_run (by decide +kernel)

private def box27686_28_gram2244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2242_right.bind (run row27686Orientation.signs 29 0x63b996b8b39898b6635296718671973176219840321084a7617587a380a3527381732173a07380739143904387a175a1a471a371537143717621))).map Grid.toRows)
private def box27686_28_gram2244_run0 : Option (Grid 12) := box27686_28_gram2244_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2244_run0_eq : (box27686_28_gram2242_right.bind (run row27686Orientation.signs 29 0x63b996b8b39898b6635296718671973176219840321084a7617587a380a3527381732173a07380739143904387a175a1a471a371537143717621)) = box27686_28_gram2244_run0 := by decide +kernel

private theorem box27686_28_gram2244_run : box27686_28_gram2242_right.bind (run row27686Orientation.signs 29 0x63b996b8b39898b6635296718671973176219840321084a7617587a380a3527381732173a07380739143904387a175a1a471a371537143717621) = box27686_28_gram2244_run0 :=
  box27686_28_gram2244_run0_eq

def box27686_28_gram2244 : Tree 12 := .close 29 0x63b996b8b39898b6635296718671973176219840321084a7617587a380a3527381732173a07380739143904387a175a1a471a371537143717621
private theorem box27686_28_gram2244_checked : box27686_28_gram2244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2242_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2244_run (by decide +kernel)

def box27686_28_gram2242 : Tree 12 := .split 24 0x86219140321061a58573827381739143904353714031a62143a761a5957487a3a27387a175a154a182a1a471a371a621 1 7 (-45441405010381) box27686_28_gram2243 box27686_28_gram2244
private theorem box27686_28_gram2242_checked : box27686_28_gram2242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2241_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2242_run box27686_28_gram2242_left_eq box27686_28_gram2242_right_eq box27686_28_gram2243_checked box27686_28_gram2244_checked

private def box27686_28_gram2245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2241_right.bind (run row27686Orientation.signs 32 0x914090a38621a94061a590a387a1a621a94090a38573a27382738173217387a1a940321061a590a38173217387a132108173217387a182a1a0515031a9403210817321735073914353714031a621321043a7957487a32173a07387a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_28_gram2245_run0 : Option (Grid 12) := box27686_28_gram2245_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2245_run0_eq : (box27686_28_gram2241_right.bind (run row27686Orientation.signs 32 0x914090a38621a94061a590a387a1a621a94090a38573a27382738173217387a1a940321061a590a38173217387a132108173217387a182a1a0515031a9403210817321735073914353714031a621321043a7957487a32173a07387a175a154a1a471a3713210)) = box27686_28_gram2245_run0 := by decide +kernel

private def box27686_28_gram2245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2245_run0.bind (run row27686Orientation.signs 19 0x914090a38621a94061a590a387a1a621a94090a38573a27382738173217387a1a940321061a5))).map Grid.toRows)
private def box27686_28_gram2245_run32 : Option (Grid 12) := box27686_28_gram2245_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2245_run32_eq : (box27686_28_gram2245_run0.bind (run row27686Orientation.signs 19 0x914090a38621a94061a590a387a1a621a94090a38573a27382738173217387a1a940321061a5)) = box27686_28_gram2245_run32 := by decide +kernel

private theorem box27686_28_gram2245_run : box27686_28_gram2241_right.bind (run row27686Orientation.signs 51 0x914090a38621a94061a590a387a1a621a94090a38573a27382738173217387a1a940321061a590a38173217387a132108173217387a182a1a0515031a9403210817321735073914353714031a621321043a7957487a32173a07387a175a154a1a471a3713210) = box27686_28_gram2245_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x914090a38621a94061a590a387a1a621a94090a38573a27382738173217387a1a940321061a590a38173217387a132108173217387a182a1a0515031a9403210817321735073914353714031a621321043a7957487a32173a07387a175a154a1a471a3713210 box27686_28_gram2245_run0_eq (box27686_28_gram2245_run32_eq)

private def box27686_28_gram2245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2245_run32 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram2245_left : Option (Grid 12) := box27686_28_gram2245_leftRows.map Grid.ofRows
private theorem box27686_28_gram2245_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2245_run32 0 0 1 7 (-45441405010381) false = box27686_28_gram2245_left := by decide +kernel

private def box27686_28_gram2245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2245_run32 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram2245_right : Option (Grid 12) := box27686_28_gram2245_rightRows.map Grid.ofRows
private theorem box27686_28_gram2245_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2245_run32 0 0 1 7 (-45441405010381) true = box27686_28_gram2245_right := by decide +kernel

private def box27686_28_gram2246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2245_left.bind (run row27686Orientation.signs 32 0x769197617631914063b996b8b39898b661a590a39671a051973150314031a62186217621a940984086b984a798b6617587a3a27381732173a07380735073985395439143904375a196719571a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_28_gram2246_run0 : Option (Grid 12) := box27686_28_gram2246_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2246_run0_eq : (box27686_28_gram2245_left.bind (run row27686Orientation.signs 32 0x769197617631914063b996b8b39898b661a590a39671a051973150314031a62186217621a940984086b984a798b6617587a3a27381732173a07380735073985395439143904375a196719571a4715471a37153714371973170317621)) = box27686_28_gram2246_run0 := by decide +kernel

private def box27686_28_gram2246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2246_run0.bind (run row27686Orientation.signs 14 0x769197617631914063b996b8b39898b661a590a39671a05197315031))).map Grid.toRows)
private def box27686_28_gram2246_run32 : Option (Grid 12) := box27686_28_gram2246_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2246_run32_eq : (box27686_28_gram2246_run0.bind (run row27686Orientation.signs 14 0x769197617631914063b996b8b39898b661a590a39671a05197315031)) = box27686_28_gram2246_run32 := by decide +kernel

private theorem box27686_28_gram2246_run : box27686_28_gram2245_left.bind (run row27686Orientation.signs 46 0x769197617631914063b996b8b39898b661a590a39671a051973150314031a62186217621a940984086b984a798b6617587a3a27381732173a07380735073985395439143904375a196719571a4715471a37153714371973170317621) = box27686_28_gram2246_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x769197617631914063b996b8b39898b661a590a39671a051973150314031a62186217621a940984086b984a798b6617587a3a27381732173a07380735073985395439143904375a196719571a4715471a37153714371973170317621 box27686_28_gram2246_run0_eq (box27686_28_gram2246_run32_eq)

def box27686_28_gram2246 : Tree 12 := .close 46 0x769197617631914063b996b8b39898b661a590a39671a051973150314031a62186217621a940984086b984a798b6617587a3a27381732173a07380735073985395439143904375a196719571a4715471a37153714371973170317621
private theorem box27686_28_gram2246_checked : box27686_28_gram2246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2245_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2246_run (by decide +kernel)

private def box27686_28_gram2247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2245_right.bind (run row27686Orientation.signs 32 0x81b6b17661a56175b794b1939731a621862176219140b39898b690a38273217398539543b162967154715371973140318621762132a0a94086b998b66175b7838573a27381732173a07398539543914387a175a154a196719571a471a37153714371973170317621))).map Grid.toRows)
private def box27686_28_gram2247_run0 : Option (Grid 12) := box27686_28_gram2247_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2247_run0_eq : (box27686_28_gram2245_right.bind (run row27686Orientation.signs 32 0x81b6b17661a56175b794b1939731a621862176219140b39898b690a38273217398539543b162967154715371973140318621762132a0a94086b998b66175b7838573a27381732173a07398539543914387a175a154a196719571a471a37153714371973170317621)) = box27686_28_gram2247_run0 := by decide +kernel

private def box27686_28_gram2247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2247_run0.bind (run row27686Orientation.signs 20 0x81b6b17661a56175b794b1939731a621862176219140b39898b690a38273217398539543b1629671))).map Grid.toRows)
private def box27686_28_gram2247_run32 : Option (Grid 12) := box27686_28_gram2247_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2247_run32_eq : (box27686_28_gram2247_run0.bind (run row27686Orientation.signs 20 0x81b6b17661a56175b794b1939731a621862176219140b39898b690a38273217398539543b1629671)) = box27686_28_gram2247_run32 := by decide +kernel

private theorem box27686_28_gram2247_run : box27686_28_gram2245_right.bind (run row27686Orientation.signs 52 0x81b6b17661a56175b794b1939731a621862176219140b39898b690a38273217398539543b162967154715371973140318621762132a0a94086b998b66175b7838573a27381732173a07398539543914387a175a154a196719571a471a37153714371973170317621) = box27686_28_gram2247_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x81b6b17661a56175b794b1939731a621862176219140b39898b690a38273217398539543b162967154715371973140318621762132a0a94086b998b66175b7838573a27381732173a07398539543914387a175a154a196719571a471a37153714371973170317621 box27686_28_gram2247_run0_eq (box27686_28_gram2247_run32_eq)

def box27686_28_gram2247 : Tree 12 := .close 52 0x81b6b17661a56175b794b1939731a621862176219140b39898b690a38273217398539543b162967154715371973140318621762132a0a94086b998b66175b7838573a27381732173a07398539543914387a175a154a196719571a471a37153714371973170317621
private theorem box27686_28_gram2247_checked : box27686_28_gram2247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2245_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2247_run (by decide +kernel)

def box27686_28_gram2245 : Tree 12 := .split 51 0x914090a38621a94061a590a387a1a621a94090a38573a27382738173217387a1a940321061a590a38173217387a132108173217387a182a1a0515031a9403210817321735073914353714031a621321043a7957487a32173a07387a175a154a1a471a3713210 1 7 (-45441405010381) box27686_28_gram2246 box27686_28_gram2247
private theorem box27686_28_gram2245_checked : box27686_28_gram2245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2241_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2245_run box27686_28_gram2245_left_eq box27686_28_gram2245_right_eq box27686_28_gram2246_checked box27686_28_gram2247_checked

def box27686_28_gram2241 : Tree 12 := .split 9 0x217332102173321021733210217343717031 1 10 (135870877542342) box27686_28_gram2242 box27686_28_gram2245
private theorem box27686_28_gram2241_checked : box27686_28_gram2241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2240_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2241_run box27686_28_gram2241_left_eq box27686_28_gram2241_right_eq box27686_28_gram2242_checked box27686_28_gram2245_checked

private def box27686_28_gram2248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2240_right.bind (run row27686Orientation.signs 16 0x2173321021733210217332102173321021734031321087a32173a37143717031))).map Grid.toRows)
private def box27686_28_gram2248_run0 : Option (Grid 12) := box27686_28_gram2248_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2248_run0_eq : (box27686_28_gram2240_right.bind (run row27686Orientation.signs 16 0x2173321021733210217332102173321021734031321087a32173a37143717031)) = box27686_28_gram2248_run0 := by decide +kernel

private theorem box27686_28_gram2248_run : box27686_28_gram2240_right.bind (run row27686Orientation.signs 16 0x2173321021733210217332102173321021734031321087a32173a37143717031) = box27686_28_gram2248_run0 :=
  box27686_28_gram2248_run0_eq

private def box27686_28_gram2248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2248_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2248_left : Option (Grid 12) := box27686_28_gram2248_leftRows.map Grid.ofRows
private theorem box27686_28_gram2248_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2248_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2248_left := by decide +kernel

private def box27686_28_gram2248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2248_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2248_right : Option (Grid 12) := box27686_28_gram2248_rightRows.map Grid.ofRows
private theorem box27686_28_gram2248_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2248_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2248_right := by decide +kernel

private def box27686_28_gram2249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2248_left.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b39898b696719731862176219840914086b996b884a798b661a582a390a3817321738073635287a196719731a62186217621a94098409140321086b984a798b661a582a390a3527381732173807387a19671a05197315031a62186217621a94098409140321084a761a582a390a3a27382738173217380735073914387a182a15371a0514031a621a940321043a7617587a3a27381732173a073507387a175a1a471a37176213210))).map Grid.toRows)
private def box27686_28_gram2249_run0 : Option (Grid 12) := box27686_28_gram2249_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2249_run0_eq : (box27686_28_gram2248_left.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b39898b696719731862176219840914086b996b884a798b661a582a390a3817321738073635287a196719731a62186217621a94098409140321086b984a798b661a582a390a3527381732173807387a19671a05197315031a62186217621a94098409140321084a761a582a390a3a27382738173217380735073914387a182a15371a0514031a621a940321043a7617587a3a27381732173a073507387a175a1a471a37176213210)) = box27686_28_gram2249_run0 := by decide +kernel

private def box27686_28_gram2249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2249_run0.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b39898b696719731862176219840914086b996b884a798b661a582a390a3817321738073635287a196719731a62186217621a94098409140321086b984a798b661a582a390a3527381732173807387a19671a05197315031a62186217621a94098409140321084a7))).map Grid.toRows)
private def box27686_28_gram2249_run32 : Option (Grid 12) := box27686_28_gram2249_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2249_run32_eq : (box27686_28_gram2249_run0.bind (run row27686Orientation.signs 32 0x76535362763263b996b8b39898b696719731862176219840914086b996b884a798b661a582a390a3817321738073635287a196719731a62186217621a94098409140321086b984a798b661a582a390a3527381732173807387a19671a05197315031a62186217621a94098409140321084a7)) = box27686_28_gram2249_run32 := by decide +kernel

private def box27686_28_gram2249_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2249_run32.bind (run row27686Orientation.signs 25 0x76535362763263b996b8b39898b696719731862176219840914086b996b884a798b661a582a390a3817321738073635287a1))).map Grid.toRows)
private def box27686_28_gram2249_run64 : Option (Grid 12) := box27686_28_gram2249_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2249_run64_eq : (box27686_28_gram2249_run32.bind (run row27686Orientation.signs 25 0x76535362763263b996b8b39898b696719731862176219840914086b996b884a798b661a582a390a3817321738073635287a1)) = box27686_28_gram2249_run64 := by decide +kernel

private theorem box27686_28_gram2249_run : box27686_28_gram2248_left.bind (run row27686Orientation.signs 89 0x76535362763263b996b8b39898b696719731862176219840914086b996b884a798b661a582a390a3817321738073635287a196719731a62186217621a94098409140321086b984a798b661a582a390a3527381732173807387a19671a05197315031a62186217621a94098409140321084a761a582a390a3a27382738173217380735073914387a182a15371a0514031a621a940321043a7617587a3a27381732173a073507387a175a1a471a37176213210) = box27686_28_gram2249_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x76535362763263b996b8b39898b696719731862176219840914086b996b884a798b661a582a390a3817321738073635287a196719731a62186217621a94098409140321086b984a798b661a582a390a3527381732173807387a19671a05197315031a62186217621a94098409140321084a761a582a390a3a27382738173217380735073914387a182a15371a0514031a621a940321043a7617587a3a27381732173a073507387a175a1a471a37176213210 box27686_28_gram2249_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x76535362763263b996b8b39898b696719731862176219840914086b996b884a798b661a582a390a3817321738073635287a196719731a62186217621a94098409140321086b984a798b661a582a390a3527381732173807387a19671a05197315031a62186217621a94098409140321084a7 box27686_28_gram2249_run32_eq (box27686_28_gram2249_run64_eq))

def box27686_28_gram2249 : Tree 12 := .close 89 0x76535362763263b996b8b39898b696719731862176219840914086b996b884a798b661a582a390a3817321738073635287a196719731a62186217621a94098409140321086b984a798b661a582a390a3527381732173807387a19671a05197315031a62186217621a94098409140321084a761a582a390a3a27382738173217380735073914387a182a15371a0514031a621a940321043a7617587a3a27381732173a073507387a175a1a471a37176213210
private theorem box27686_28_gram2249_checked : box27686_28_gram2249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2248_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2249_run (by decide +kernel)

private def box27686_28_gram2250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2248_right.bind (run row27686Orientation.signs 5 0x914061a5827387a1a621))).map Grid.toRows)
private def box27686_28_gram2250_run0 : Option (Grid 12) := box27686_28_gram2250_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2250_run0_eq : (box27686_28_gram2248_right.bind (run row27686Orientation.signs 5 0x914061a5827387a1a621)) = box27686_28_gram2250_run0 := by decide +kernel

private theorem box27686_28_gram2250_run : box27686_28_gram2248_right.bind (run row27686Orientation.signs 5 0x914061a5827387a1a621) = box27686_28_gram2250_run0 :=
  box27686_28_gram2250_run0_eq

private def box27686_28_gram2250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2250_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram2250_left : Option (Grid 12) := box27686_28_gram2250_leftRows.map Grid.ofRows
private theorem box27686_28_gram2250_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2250_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram2250_left := by decide +kernel

private def box27686_28_gram2250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2250_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram2250_right : Option (Grid 12) := box27686_28_gram2250_rightRows.map Grid.ofRows
private theorem box27686_28_gram2250_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2250_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram2250_right := by decide +kernel

private def box27686_28_gram2251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2250_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637598739671867197317621984084a7617587a380a381732173a07380739143904375a1a471a371437170317621))).map Grid.toRows)
private def box27686_28_gram2251_run0 : Option (Grid 12) := box27686_28_gram2251_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2251_run0_eq : (box27686_28_gram2250_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637598739671867197317621984084a7617587a380a381732173a07380739143904375a1a471a371437170317621)) = box27686_28_gram2251_run0 := by decide +kernel

private theorem box27686_28_gram2251_run : box27686_28_gram2250_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637598739671867197317621984084a7617587a380a381732173a07380739143904375a1a471a371437170317621) = box27686_28_gram2251_run0 :=
  box27686_28_gram2251_run0_eq

def box27686_28_gram2251 : Tree 12 := .close 27 0x63b996b8b39898b6637598739671867197317621984084a7617587a380a381732173a07380739143904375a1a471a371437170317621
private theorem box27686_28_gram2251_checked : box27686_28_gram2251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2250_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2251_run (by decide +kernel)

private def box27686_28_gram2252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2250_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a56175b794b193b162a621862176219840914086b984a798b661a56175b38490a382738173217380739853954387a182a1b78196715471537197314031a6218621762132a0a94084a76175957487a3b1938573a27381732173a07391439043a07287a175a154a1a471a37153714371973170317621))).map Grid.toRows)
private def box27686_28_gram2252_run0 : Option (Grid 12) := box27686_28_gram2252_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2252_run0_eq : (box27686_28_gram2250_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a56175b794b193b162a621862176219840914086b984a798b661a56175b38490a382738173217380739853954387a182a1b78196715471537197314031a6218621762132a0a94084a76175957487a3b1938573a27381732173a07391439043a07287a175a154a1a471a37153714371973170317621)) = box27686_28_gram2252_run0 := by decide +kernel

private def box27686_28_gram2252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2252_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a56175b794b193b162a621862176219840914086b984a798b661a56175b38490a382738173217380739853954387a182a1b7819671))).map Grid.toRows)
private def box27686_28_gram2252_run32 : Option (Grid 12) := box27686_28_gram2252_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2252_run32_eq : (box27686_28_gram2252_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a56175b794b193b162a621862176219840914086b984a798b661a56175b38490a382738173217380739853954387a182a1b7819671)) = box27686_28_gram2252_run32 := by decide +kernel

private theorem box27686_28_gram2252_run : box27686_28_gram2250_right.bind (run row27686Orientation.signs 64 0x61b8b19898b681b6b17661a56175b794b193b162a621862176219840914086b984a798b661a56175b38490a382738173217380739853954387a182a1b78196715471537197314031a6218621762132a0a94084a76175957487a3b1938573a27381732173a07391439043a07287a175a154a1a471a37153714371973170317621) = box27686_28_gram2252_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x61b8b19898b681b6b17661a56175b794b193b162a621862176219840914086b984a798b661a56175b38490a382738173217380739853954387a182a1b78196715471537197314031a6218621762132a0a94084a76175957487a3b1938573a27381732173a07391439043a07287a175a154a1a471a37153714371973170317621 box27686_28_gram2252_run0_eq (box27686_28_gram2252_run32_eq)

def box27686_28_gram2252 : Tree 12 := .close 64 0x61b8b19898b681b6b17661a56175b794b193b162a621862176219840914086b984a798b661a56175b38490a382738173217380739853954387a182a1b78196715471537197314031a6218621762132a0a94084a76175957487a3b1938573a27381732173a07391439043a07287a175a154a1a471a37153714371973170317621
private theorem box27686_28_gram2252_checked : box27686_28_gram2252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2250_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2252_run (by decide +kernel)

def box27686_28_gram2250 : Tree 12 := .split 5 0x914061a5827387a1a621 1 7 (-45441405010381) box27686_28_gram2251 box27686_28_gram2252
private theorem box27686_28_gram2250_checked : box27686_28_gram2250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2248_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2250_run box27686_28_gram2250_left_eq box27686_28_gram2250_right_eq box27686_28_gram2251_checked box27686_28_gram2252_checked

def box27686_28_gram2248 : Tree 12 := .split 16 0x2173321021733210217332102173321021734031321087a32173a37143717031 1 10 (135870877542342) box27686_28_gram2249 box27686_28_gram2250
private theorem box27686_28_gram2248_checked : box27686_28_gram2248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2240_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2248_run box27686_28_gram2248_left_eq box27686_28_gram2248_right_eq box27686_28_gram2249_checked box27686_28_gram2250_checked

def box27686_28_gram2240 : Tree 12 := .split 3 0x503143a75371 3 7 (38598383364183) box27686_28_gram2241 box27686_28_gram2248
private theorem box27686_28_gram2240_checked : box27686_28_gram2240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2239_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2240_run box27686_28_gram2240_left_eq box27686_28_gram2240_right_eq box27686_28_gram2241_checked box27686_28_gram2248_checked

private def box27686_28_gram2253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2239_right.bind (run row27686Orientation.signs 18 0x64a14031a62176212130321043a764a5a6756175217387a175a1a4715471a37143717621))).map Grid.toRows)
private def box27686_28_gram2253_run0 : Option (Grid 12) := box27686_28_gram2253_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2253_run0_eq : (box27686_28_gram2239_right.bind (run row27686Orientation.signs 18 0x64a14031a62176212130321043a764a5a6756175217387a175a1a4715471a37143717621)) = box27686_28_gram2253_run0 := by decide +kernel

private theorem box27686_28_gram2253_run : box27686_28_gram2239_right.bind (run row27686Orientation.signs 18 0x64a14031a62176212130321043a764a5a6756175217387a175a1a4715471a37143717621) = box27686_28_gram2253_run0 :=
  box27686_28_gram2253_run0_eq

private def box27686_28_gram2253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2253_run0 0 0 3 7 (38598383364183) false).map Grid.toRows)
private def box27686_28_gram2253_left : Option (Grid 12) := box27686_28_gram2253_leftRows.map Grid.ofRows
private theorem box27686_28_gram2253_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2253_run0 0 0 3 7 (38598383364183) false = box27686_28_gram2253_left := by decide +kernel

private def box27686_28_gram2253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2253_run0 0 0 3 7 (38598383364183) true).map Grid.toRows)
private def box27686_28_gram2253_right : Option (Grid 12) := box27686_28_gram2253_rightRows.map Grid.ofRows
private theorem box27686_28_gram2253_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2253_run0 0 0 3 7 (38598383364183) true = box27686_28_gram2253_right := by decide +kernel

private def box27686_28_gram2254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2253_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b17661a56175b794b193b783827352739543b1629731a621762191402130321061a56175b384957475a390a321739143537197314031a6217621a94091402130321084a743a7617587a375a32173a0737032a37153717031))).map Grid.toRows)
private def box27686_28_gram2254_run0 : Option (Grid 12) := box27686_28_gram2254_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2254_run0_eq : (box27686_28_gram2253_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b17661a56175b794b193b783827352739543b1629731a621762191402130321061a56175b384957475a390a321739143537197314031a6217621a94091402130321084a743a7617587a375a32173a0737032a37153717031)) = box27686_28_gram2254_run0 := by decide +kernel

private def box27686_28_gram2254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2254_run0.bind (run row27686Orientation.signs 18 0x21b6b265b593b193b283b371b17661a56175b794b193b783827352739543b1629731a621))).map Grid.toRows)
private def box27686_28_gram2254_run32 : Option (Grid 12) := box27686_28_gram2254_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2254_run32_eq : (box27686_28_gram2254_run0.bind (run row27686Orientation.signs 18 0x21b6b265b593b193b283b371b17661a56175b794b193b783827352739543b1629731a621)) = box27686_28_gram2254_run32 := by decide +kernel

private theorem box27686_28_gram2254_run : box27686_28_gram2253_left.bind (run row27686Orientation.signs 50 0x21b6b265b593b193b283b371b17661a56175b794b193b783827352739543b1629731a621762191402130321061a56175b384957475a390a321739143537197314031a6217621a94091402130321084a743a7617587a375a32173a0737032a37153717031) = box27686_28_gram2254_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x21b6b265b593b193b283b371b17661a56175b794b193b783827352739543b1629731a621762191402130321061a56175b384957475a390a321739143537197314031a6217621a94091402130321084a743a7617587a375a32173a0737032a37153717031 box27686_28_gram2254_run0_eq (box27686_28_gram2254_run32_eq)

def box27686_28_gram2254 : Tree 12 := .close 50 0x21b6b265b593b193b283b371b17661a56175b794b193b783827352739543b1629731a621762191402130321061a56175b384957475a390a321739143537197314031a6217621a94091402130321084a743a7617587a375a32173a0737032a37153717031
private theorem box27686_28_gram2254_checked : box27686_28_gram2254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2253_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2254_run (by decide +kernel)

private def box27686_28_gram2255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2253_right.bind (run row27686Orientation.signs 17 0xa2738273427381739731423140312130321043a787a321739143a072a37143717031))).map Grid.toRows)
private def box27686_28_gram2255_run0 : Option (Grid 12) := box27686_28_gram2255_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2255_run0_eq : (box27686_28_gram2253_right.bind (run row27686Orientation.signs 17 0xa2738273427381739731423140312130321043a787a321739143a072a37143717031)) = box27686_28_gram2255_run0 := by decide +kernel

private theorem box27686_28_gram2255_run : box27686_28_gram2253_right.bind (run row27686Orientation.signs 17 0xa2738273427381739731423140312130321043a787a321739143a072a37143717031) = box27686_28_gram2255_run0 :=
  box27686_28_gram2255_run0_eq

private def box27686_28_gram2255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2255_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2255_left : Option (Grid 12) := box27686_28_gram2255_leftRows.map Grid.ofRows
private theorem box27686_28_gram2255_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2255_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2255_left := by decide +kernel

private def box27686_28_gram2255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2255_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2255_right : Option (Grid 12) := box27686_28_gram2255_rightRows.map Grid.ofRows
private theorem box27686_28_gram2255_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2255_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2255_right := by decide +kernel

private def box27686_28_gram2256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2255_left.bind (run row27686Orientation.signs 7 0x87a1534161a5957475a154a1a621))).map Grid.toRows)
private def box27686_28_gram2256_run0 : Option (Grid 12) := box27686_28_gram2256_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2256_run0_eq : (box27686_28_gram2255_left.bind (run row27686Orientation.signs 7 0x87a1534161a5957475a154a1a621)) = box27686_28_gram2256_run0 := by decide +kernel

private theorem box27686_28_gram2256_run : box27686_28_gram2255_left.bind (run row27686Orientation.signs 7 0x87a1534161a5957475a154a1a621) = box27686_28_gram2256_run0 :=
  box27686_28_gram2256_run0_eq

private def box27686_28_gram2256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2256_run0 0 0 1 7 (-34332709842601) false).map Grid.toRows)
private def box27686_28_gram2256_left : Option (Grid 12) := box27686_28_gram2256_leftRows.map Grid.ofRows
private theorem box27686_28_gram2256_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2256_run0 0 0 1 7 (-34332709842601) false = box27686_28_gram2256_left := by decide +kernel

private def box27686_28_gram2256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2256_run0 0 0 1 7 (-34332709842601) true).map Grid.toRows)
private def box27686_28_gram2256_right : Option (Grid 12) := box27686_28_gram2256_rightRows.map Grid.ofRows
private theorem box27686_28_gram2256_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2256_run0 0 0 1 7 (-34332709842601) true = box27686_28_gram2256_right := by decide +kernel

private def box27686_28_gram2257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2256_left.bind (run row27686Orientation.signs 31 0x862186b996b898b6617582a3a27382738173217396718671973176219840321084a7617587a380a381732173a07380739143904375a1a371437170317621))).map Grid.toRows)
private def box27686_28_gram2257_run0 : Option (Grid 12) := box27686_28_gram2257_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2257_run0_eq : (box27686_28_gram2256_left.bind (run row27686Orientation.signs 31 0x862186b996b898b6617582a3a27382738173217396718671973176219840321084a7617587a380a381732173a07380739143904375a1a371437170317621)) = box27686_28_gram2257_run0 := by decide +kernel

private theorem box27686_28_gram2257_run : box27686_28_gram2256_left.bind (run row27686Orientation.signs 31 0x862186b996b898b6617582a3a27382738173217396718671973176219840321084a7617587a380a381732173a07380739143904375a1a371437170317621) = box27686_28_gram2257_run0 :=
  box27686_28_gram2257_run0_eq

def box27686_28_gram2257 : Tree 12 := .close 31 0x862186b996b898b6617582a3a27382738173217396718671973176219840321084a7617587a380a381732173a07380739143904375a1a371437170317621
private theorem box27686_28_gram2257_checked : box27686_28_gram2257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2256_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2257_run (by decide +kernel)

private def box27686_28_gram2258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2256_right.bind (run row27686Orientation.signs 21 0x5362321063b9b3769675b794b38484a3527321739753954375a1b781a4715471a3716371537143717621))).map Grid.toRows)
private def box27686_28_gram2258_run0 : Option (Grid 12) := box27686_28_gram2258_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2258_run0_eq : (box27686_28_gram2256_right.bind (run row27686Orientation.signs 21 0x5362321063b9b3769675b794b38484a3527321739753954375a1b781a4715471a3716371537143717621)) = box27686_28_gram2258_run0 := by decide +kernel

private theorem box27686_28_gram2258_run : box27686_28_gram2256_right.bind (run row27686Orientation.signs 21 0x5362321063b9b3769675b794b38484a3527321739753954375a1b781a4715471a3716371537143717621) = box27686_28_gram2258_run0 :=
  box27686_28_gram2258_run0_eq

def box27686_28_gram2258 : Tree 12 := .close 21 0x5362321063b9b3769675b794b38484a3527321739753954375a1b781a4715471a3716371537143717621
private theorem box27686_28_gram2258_checked : box27686_28_gram2258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2256_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2258_run (by decide +kernel)

def box27686_28_gram2256 : Tree 12 := .split 7 0x87a1534161a5957475a154a1a621 1 7 (-34332709842601) box27686_28_gram2257 box27686_28_gram2258
private theorem box27686_28_gram2256_checked : box27686_28_gram2256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2255_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2256_run box27686_28_gram2256_left_eq box27686_28_gram2256_right_eq box27686_28_gram2257_checked box27686_28_gram2258_checked

private def box27686_28_gram2259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2255_right.bind (run row27686Orientation.signs 32 0xb253b382b562b532b281b371b761b261b176b175b794b194b764b264b4906490964021306475b06590a3b493b083b5732173807350739753b16260527032b7815031762132a0a9406175b794b384957475a390a3b193827352738173507397539543914387a153715341a03140317621a94084a743a7b384957487a3817384a287a175a154a182a1a471a371a031))).map Grid.toRows)
private def box27686_28_gram2259_run0 : Option (Grid 12) := box27686_28_gram2259_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2259_run0_eq : (box27686_28_gram2255_right.bind (run row27686Orientation.signs 32 0xb253b382b562b532b281b371b761b261b176b175b794b194b764b264b4906490964021306475b06590a3b493b083b5732173807350739753b16260527032b7815031762132a0a9406175b794b384957475a390a3b193827352738173507397539543914387a153715341a03140317621a94084a743a7b384957487a3817384a287a175a154a182a1a471a371a031)) = box27686_28_gram2259_run0 := by decide +kernel

private def box27686_28_gram2259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2259_run0.bind (run row27686Orientation.signs 32 0xb253b382b562b532b281b371b761b261b176b175b794b194b764b264b4906490964021306475b06590a3b493b083b5732173807350739753b16260527032b7815031762132a0a9406175b794b384))).map Grid.toRows)
private def box27686_28_gram2259_run32 : Option (Grid 12) := box27686_28_gram2259_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2259_run32_eq : (box27686_28_gram2259_run0.bind (run row27686Orientation.signs 32 0xb253b382b562b532b281b371b761b261b176b175b794b194b764b264b4906490964021306475b06590a3b493b083b5732173807350739753b16260527032b7815031762132a0a9406175b794b384)) = box27686_28_gram2259_run32 := by decide +kernel

private def box27686_28_gram2259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2259_run32.bind (run row27686Orientation.signs 7 0xb253b382b562b532b281b371b761))).map Grid.toRows)
private def box27686_28_gram2259_run64 : Option (Grid 12) := box27686_28_gram2259_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2259_run64_eq : (box27686_28_gram2259_run32.bind (run row27686Orientation.signs 7 0xb253b382b562b532b281b371b761)) = box27686_28_gram2259_run64 := by decide +kernel

private theorem box27686_28_gram2259_run : box27686_28_gram2255_right.bind (run row27686Orientation.signs 71 0xb253b382b562b532b281b371b761b261b176b175b794b194b764b264b4906490964021306475b06590a3b493b083b5732173807350739753b16260527032b7815031762132a0a9406175b794b384957475a390a3b193827352738173507397539543914387a153715341a03140317621a94084a743a7b384957487a3817384a287a175a154a182a1a471a371a031) = box27686_28_gram2259_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xb253b382b562b532b281b371b761b261b176b175b794b194b764b264b4906490964021306475b06590a3b493b083b5732173807350739753b16260527032b7815031762132a0a9406175b794b384957475a390a3b193827352738173507397539543914387a153715341a03140317621a94084a743a7b384957487a3817384a287a175a154a182a1a471a371a031 box27686_28_gram2259_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xb253b382b562b532b281b371b761b261b176b175b794b194b764b264b4906490964021306475b06590a3b493b083b5732173807350739753b16260527032b7815031762132a0a9406175b794b384 box27686_28_gram2259_run32_eq (box27686_28_gram2259_run64_eq))

def box27686_28_gram2259 : Tree 12 := .close 71 0xb253b382b562b532b281b371b761b261b176b175b794b194b764b264b4906490964021306475b06590a3b493b083b5732173807350739753b16260527032b7815031762132a0a9406175b794b384957475a390a3b193827352738173507397539543914387a153715341a03140317621a94084a743a7b384957487a3817384a287a175a154a182a1a471a371a031
private theorem box27686_28_gram2259_checked : box27686_28_gram2259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2255_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2259_run (by decide +kernel)

def box27686_28_gram2255 : Tree 12 := .split 17 0xa2738273427381739731423140312130321043a787a321739143a072a37143717031 1 10 (135870877542342) box27686_28_gram2256 box27686_28_gram2259
private theorem box27686_28_gram2255_checked : box27686_28_gram2255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2253_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2255_run box27686_28_gram2255_left_eq box27686_28_gram2255_right_eq box27686_28_gram2256_checked box27686_28_gram2259_checked

def box27686_28_gram2253 : Tree 12 := .split 18 0x64a14031a62176212130321043a764a5a6756175217387a175a1a4715471a37143717621 3 7 (38598383364183) box27686_28_gram2254 box27686_28_gram2255
private theorem box27686_28_gram2253_checked : box27686_28_gram2253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2239_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2253_run box27686_28_gram2253_left_eq box27686_28_gram2253_right_eq box27686_28_gram2254_checked box27686_28_gram2255_checked

def box27686_28_gram2239 : Tree 12 := .split 2 0x61a575a1 1 7 (-39887057426491) box27686_28_gram2240 box27686_28_gram2253
theorem box27686_28_gram2239_checked : box27686_28_gram2239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2227_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2239_run box27686_28_gram2239_left_eq box27686_28_gram2239_right_eq box27686_28_gram2240_checked box27686_28_gram2253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
