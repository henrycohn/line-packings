module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2201_right.bind (run row27686Orientation.signs 11 0x61a5a6537653635252735371321043a775a1a471a371))).map Grid.toRows)
private def box27686_27_gram2213_run0 : Option (Grid 12) := box27686_27_gram2213_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2213_run0_eq : (box27686_27_gram2201_right.bind (run row27686Orientation.signs 11 0x61a5a6537653635252735371321043a775a1a471a371)) = box27686_27_gram2213_run0 := by decide +kernel

private theorem box27686_27_gram2213_run : box27686_27_gram2201_right.bind (run row27686Orientation.signs 11 0x61a5a6537653635252735371321043a775a1a471a371) = box27686_27_gram2213_run0 :=
  box27686_27_gram2213_run0_eq

private def box27686_27_gram2213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2213_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2213_left : Option (Grid 12) := box27686_27_gram2213_leftRows.map Grid.ofRows
private theorem box27686_27_gram2213_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2213_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2213_left := by decide +kernel

private def box27686_27_gram2213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2213_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2213_right : Option (Grid 12) := box27686_27_gram2213_rightRows.map Grid.ofRows
private theorem box27686_27_gram2213_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2213_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2213_right := by decide +kernel

private def box27686_27_gram2214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2213_left.bind (run row27686Orientation.signs 8 0x7653537161a5a653635275a1a3715371))).map Grid.toRows)
private def box27686_27_gram2214_run0 : Option (Grid 12) := box27686_27_gram2214_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2214_run0_eq : (box27686_27_gram2213_left.bind (run row27686Orientation.signs 8 0x7653537161a5a653635275a1a3715371)) = box27686_27_gram2214_run0 := by decide +kernel

private theorem box27686_27_gram2214_run : box27686_27_gram2213_left.bind (run row27686Orientation.signs 8 0x7653537161a5a653635275a1a3715371) = box27686_27_gram2214_run0 :=
  box27686_27_gram2214_run0_eq

private def box27686_27_gram2214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2214_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram2214_left : Option (Grid 12) := box27686_27_gram2214_leftRows.map Grid.ofRows
private theorem box27686_27_gram2214_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2214_run0 0 0 3 7 (49972887551607) false = box27686_27_gram2214_left := by decide +kernel

private def box27686_27_gram2214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2214_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram2214_right : Option (Grid 12) := box27686_27_gram2214_rightRows.map Grid.ofRows
private theorem box27686_27_gram2214_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2214_run0 0 0 3 7 (49972887551607) true = box27686_27_gram2214_right := by decide +kernel

private def box27686_27_gram2215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2214_left.bind (run row27686Orientation.signs 12 0x61a52173a6213210217332a0a273a073a072a37143717031))).map Grid.toRows)
private def box27686_27_gram2215_run0 : Option (Grid 12) := box27686_27_gram2215_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2215_run0_eq : (box27686_27_gram2214_left.bind (run row27686Orientation.signs 12 0x61a52173a6213210217332a0a273a073a072a37143717031)) = box27686_27_gram2215_run0 := by decide +kernel

private theorem box27686_27_gram2215_run : box27686_27_gram2214_left.bind (run row27686Orientation.signs 12 0x61a52173a6213210217332a0a273a073a072a37143717031) = box27686_27_gram2215_run0 :=
  box27686_27_gram2215_run0_eq

private def box27686_27_gram2215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2215_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2215_left : Option (Grid 12) := box27686_27_gram2215_leftRows.map Grid.ofRows
private theorem box27686_27_gram2215_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2215_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2215_left := by decide +kernel

private def box27686_27_gram2215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2215_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2215_right : Option (Grid 12) := box27686_27_gram2215_rightRows.map Grid.ofRows
private theorem box27686_27_gram2215_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2215_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2215_right := by decide +kernel

private def box27686_27_gram2216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2215_left.bind (run row27686Orientation.signs 32 0x218661a5a685617585a375a382a381a38573a27381732173a38287328261321086b996b898b685a196719731862176219840914084a761a582a382738173217380739143904387a182a14031a621321043a7617587a3a2732173a471a37176213210))).map Grid.toRows)
private def box27686_27_gram2216_run0 : Option (Grid 12) := box27686_27_gram2216_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2216_run0_eq : (box27686_27_gram2215_left.bind (run row27686Orientation.signs 32 0x218661a5a685617585a375a382a381a38573a27381732173a38287328261321086b996b898b685a196719731862176219840914084a761a582a382738173217380739143904387a182a14031a621321043a7617587a3a2732173a471a37176213210)) = box27686_27_gram2216_run0 := by decide +kernel

private def box27686_27_gram2216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2216_run0.bind (run row27686Orientation.signs 17 0x218661a5a685617585a375a382a381a38573a27381732173a38287328261321086b9))).map Grid.toRows)
private def box27686_27_gram2216_run32 : Option (Grid 12) := box27686_27_gram2216_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2216_run32_eq : (box27686_27_gram2216_run0.bind (run row27686Orientation.signs 17 0x218661a5a685617585a375a382a381a38573a27381732173a38287328261321086b9)) = box27686_27_gram2216_run32 := by decide +kernel

private theorem box27686_27_gram2216_run : box27686_27_gram2215_left.bind (run row27686Orientation.signs 49 0x218661a5a685617585a375a382a381a38573a27381732173a38287328261321086b996b898b685a196719731862176219840914084a761a582a382738173217380739143904387a182a14031a621321043a7617587a3a2732173a471a37176213210) = box27686_27_gram2216_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x218661a5a685617585a375a382a381a38573a27381732173a38287328261321086b996b898b685a196719731862176219840914084a761a582a382738173217380739143904387a182a14031a621321043a7617587a3a2732173a471a37176213210 box27686_27_gram2216_run0_eq (box27686_27_gram2216_run32_eq)

def box27686_27_gram2216 : Tree 12 := .close 49 0x218661a5a685617585a375a382a381a38573a27381732173a38287328261321086b996b898b685a196719731862176219840914084a761a582a382738173217380739143904387a182a14031a621321043a7617587a3a2732173a471a37176213210
private theorem box27686_27_gram2216_checked : box27686_27_gram2216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2215_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2216_run (by decide +kernel)

private def box27686_27_gram2217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2215_right.bind (run row27686Orientation.signs 32 0x61a5a621a2738273217332a09540914061a590a3a27382a1a05132a0a94090a3a27321735073a051705132a0a9405031a6218573a2738173507391435371a0517051403143a7957487a3507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2217_run0 : Option (Grid 12) := box27686_27_gram2217_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2217_run0_eq : (box27686_27_gram2215_right.bind (run row27686Orientation.signs 32 0x61a5a621a2738273217332a09540914061a590a3a27382a1a05132a0a94090a3a27321735073a051705132a0a9405031a6218573a2738173507391435371a0517051403143a7957487a3507387a175a154a1a471a371)) = box27686_27_gram2217_run0 := by decide +kernel

private def box27686_27_gram2217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2217_run0.bind (run row27686Orientation.signs 11 0x61a5a621a2738273217332a09540914061a590a3a273))).map Grid.toRows)
private def box27686_27_gram2217_run32 : Option (Grid 12) := box27686_27_gram2217_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2217_run32_eq : (box27686_27_gram2217_run0.bind (run row27686Orientation.signs 11 0x61a5a621a2738273217332a09540914061a590a3a273)) = box27686_27_gram2217_run32 := by decide +kernel

private theorem box27686_27_gram2217_run : box27686_27_gram2215_right.bind (run row27686Orientation.signs 43 0x61a5a621a2738273217332a09540914061a590a3a27382a1a05132a0a94090a3a27321735073a051705132a0a9405031a6218573a2738173507391435371a0517051403143a7957487a3507387a175a154a1a471a371) = box27686_27_gram2217_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a5a621a2738273217332a09540914061a590a3a27382a1a05132a0a94090a3a27321735073a051705132a0a9405031a6218573a2738173507391435371a0517051403143a7957487a3507387a175a154a1a471a371 box27686_27_gram2217_run0_eq (box27686_27_gram2217_run32_eq)

private def box27686_27_gram2217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2217_run32 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram2217_left : Option (Grid 12) := box27686_27_gram2217_leftRows.map Grid.ofRows
private theorem box27686_27_gram2217_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2217_run32 0 0 1 7 (-45009775797126) false = box27686_27_gram2217_left := by decide +kernel

private def box27686_27_gram2217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2217_run32 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram2217_right : Option (Grid 12) := box27686_27_gram2217_rightRows.map Grid.ofRows
private theorem box27686_27_gram2217_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2217_run32 0 0 1 7 (-45009775797126) true = box27686_27_gram2217_right := by decide +kernel

private def box27686_27_gram2218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2217_left.bind (run row27686Orientation.signs 32 0x21b8b19898b6b29682a39873a27382738173217387a1967186719731762192a032a0a940984086b984a781a798b69675617587a3b193a2732173a07380739853975395439143904375a19671a4715471a371537143719731703186217621))).map Grid.toRows)
private def box27686_27_gram2218_run0 : Option (Grid 12) := box27686_27_gram2218_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2218_run0_eq : (box27686_27_gram2217_left.bind (run row27686Orientation.signs 32 0x21b8b19898b6b29682a39873a27382738173217387a1967186719731762192a032a0a940984086b984a781a798b69675617587a3b193a2732173a07380739853975395439143904375a19671a4715471a371537143719731703186217621)) = box27686_27_gram2218_run0 := by decide +kernel

private def box27686_27_gram2218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2218_run0.bind (run row27686Orientation.signs 15 0x21b8b19898b6b29682a39873a27382738173217387a19671867197317621))).map Grid.toRows)
private def box27686_27_gram2218_run32 : Option (Grid 12) := box27686_27_gram2218_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2218_run32_eq : (box27686_27_gram2218_run0.bind (run row27686Orientation.signs 15 0x21b8b19898b6b29682a39873a27382738173217387a19671867197317621)) = box27686_27_gram2218_run32 := by decide +kernel

private theorem box27686_27_gram2218_run : box27686_27_gram2217_left.bind (run row27686Orientation.signs 47 0x21b8b19898b6b29682a39873a27382738173217387a1967186719731762192a032a0a940984086b984a781a798b69675617587a3b193a2732173a07380739853975395439143904375a19671a4715471a371537143719731703186217621) = box27686_27_gram2218_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x21b8b19898b6b29682a39873a27382738173217387a1967186719731762192a032a0a940984086b984a781a798b69675617587a3b193a2732173a07380739853975395439143904375a19671a4715471a371537143719731703186217621 box27686_27_gram2218_run0_eq (box27686_27_gram2218_run32_eq)

def box27686_27_gram2218 : Tree 12 := .close 47 0x21b8b19898b6b29682a39873a27382738173217387a1967186719731762192a032a0a940984086b984a781a798b69675617587a3b193a2732173a07380739853975395439143904375a19671a4715471a371537143719731703186217621
private theorem box27686_27_gram2218_checked : box27686_27_gram2218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2217_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2218_run (by decide +kernel)

private def box27686_27_gram2219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2217_right.bind (run row27686Orientation.signs 24 0x63b996b8b39898b663759671867153719731984084a7617587a390a380a39143a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_27_gram2219_run0 : Option (Grid 12) := box27686_27_gram2219_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2219_run0_eq : (box27686_27_gram2217_right.bind (run row27686Orientation.signs 24 0x63b996b8b39898b663759671867153719731984084a7617587a390a380a39143a07287a175a1a471a371437170317621)) = box27686_27_gram2219_run0 := by decide +kernel

private theorem box27686_27_gram2219_run : box27686_27_gram2217_right.bind (run row27686Orientation.signs 24 0x63b996b8b39898b663759671867153719731984084a7617587a390a380a39143a07287a175a1a471a371437170317621) = box27686_27_gram2219_run0 :=
  box27686_27_gram2219_run0_eq

def box27686_27_gram2219 : Tree 12 := .close 24 0x63b996b8b39898b663759671867153719731984084a7617587a390a380a39143a07287a175a1a471a371437170317621
private theorem box27686_27_gram2219_checked : box27686_27_gram2219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2217_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2219_run (by decide +kernel)

def box27686_27_gram2217 : Tree 12 := .split 43 0x61a5a621a2738273217332a09540914061a590a3a27382a1a05132a0a94090a3a27321735073a051705132a0a9405031a6218573a2738173507391435371a0517051403143a7957487a3507387a175a154a1a471a371 1 7 (-45009775797126) box27686_27_gram2218 box27686_27_gram2219
private theorem box27686_27_gram2217_checked : box27686_27_gram2217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2215_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2217_run box27686_27_gram2217_left_eq box27686_27_gram2217_right_eq box27686_27_gram2218_checked box27686_27_gram2219_checked

def box27686_27_gram2215 : Tree 12 := .split 12 0x61a52173a6213210217332a0a273a073a072a37143717031 1 10 (135538463514766) box27686_27_gram2216 box27686_27_gram2217
private theorem box27686_27_gram2215_checked : box27686_27_gram2215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2214_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2215_run box27686_27_gram2215_left_eq box27686_27_gram2215_right_eq box27686_27_gram2216_checked box27686_27_gram2217_checked

private def box27686_27_gram2220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2214_right.bind (run row27686Orientation.signs 19 0x762161757621217332a0a27332a0a273973132a0a27332a0a273a0739143a072a37143717031))).map Grid.toRows)
private def box27686_27_gram2220_run0 : Option (Grid 12) := box27686_27_gram2220_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2220_run0_eq : (box27686_27_gram2214_right.bind (run row27686Orientation.signs 19 0x762161757621217332a0a27332a0a273973132a0a27332a0a273a0739143a072a37143717031)) = box27686_27_gram2220_run0 := by decide +kernel

private theorem box27686_27_gram2220_run : box27686_27_gram2214_right.bind (run row27686Orientation.signs 19 0x762161757621217332a0a27332a0a273973132a0a27332a0a273a0739143a072a37143717031) = box27686_27_gram2220_run0 :=
  box27686_27_gram2220_run0_eq

private def box27686_27_gram2220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2220_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2220_left : Option (Grid 12) := box27686_27_gram2220_leftRows.map Grid.ofRows
private theorem box27686_27_gram2220_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2220_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2220_left := by decide +kernel

private def box27686_27_gram2220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2220_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2220_right : Option (Grid 12) := box27686_27_gram2220_rightRows.map Grid.ofRows
private theorem box27686_27_gram2220_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2220_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2220_right := by decide +kernel

private def box27686_27_gram2221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2220_left.bind (run row27686Orientation.signs 23 0x8162826186b996b898b6967197318621984082738173807391439043403184a743a7617587a387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram2221_run0 : Option (Grid 12) := box27686_27_gram2221_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2221_run0_eq : (box27686_27_gram2220_left.bind (run row27686Orientation.signs 23 0x8162826186b996b898b6967197318621984082738173807391439043403184a743a7617587a387a175a1a471a371)) = box27686_27_gram2221_run0 := by decide +kernel

private theorem box27686_27_gram2221_run : box27686_27_gram2220_left.bind (run row27686Orientation.signs 23 0x8162826186b996b898b6967197318621984082738173807391439043403184a743a7617587a387a175a1a471a371) = box27686_27_gram2221_run0 :=
  box27686_27_gram2221_run0_eq

def box27686_27_gram2221 : Tree 12 := .close 23 0x8162826186b996b898b6967197318621984082738173807391439043403184a743a7617587a387a175a1a471a371
private theorem box27686_27_gram2221_checked : box27686_27_gram2221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2220_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2221_run (by decide +kernel)

private def box27686_27_gram2222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2220_right.bind (run row27686Orientation.signs 32 0x862161a582732173a62132a0a273217382a1a05132a0a27321735073a051705132a08573a2738173507387a132a0a0517051a27381735073914387a153717051403132a043a76175957487a3a273a073507375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2222_run0 : Option (Grid 12) := box27686_27_gram2222_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2222_run0_eq : (box27686_27_gram2220_right.bind (run row27686Orientation.signs 32 0x862161a582732173a62132a0a273217382a1a05132a0a27321735073a051705132a08573a2738173507387a132a0a0517051a27381735073914387a153717051403132a043a76175957487a3a273a073507375a154a1a471a371)) = box27686_27_gram2222_run0 := by decide +kernel

private def box27686_27_gram2222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2222_run0.bind (run row27686Orientation.signs 13 0x862161a582732173a62132a0a273217382a1a05132a0a2732173))).map Grid.toRows)
private def box27686_27_gram2222_run32 : Option (Grid 12) := box27686_27_gram2222_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2222_run32_eq : (box27686_27_gram2222_run0.bind (run row27686Orientation.signs 13 0x862161a582732173a62132a0a273217382a1a05132a0a2732173)) = box27686_27_gram2222_run32 := by decide +kernel

private theorem box27686_27_gram2222_run : box27686_27_gram2220_right.bind (run row27686Orientation.signs 45 0x862161a582732173a62132a0a273217382a1a05132a0a27321735073a051705132a08573a2738173507387a132a0a0517051a27381735073914387a153717051403132a043a76175957487a3a273a073507375a154a1a471a371) = box27686_27_gram2222_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862161a582732173a62132a0a273217382a1a05132a0a27321735073a051705132a08573a2738173507387a132a0a0517051a27381735073914387a153717051403132a043a76175957487a3a273a073507375a154a1a471a371 box27686_27_gram2222_run0_eq (box27686_27_gram2222_run32_eq)

private def box27686_27_gram2222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2222_run32 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram2222_left : Option (Grid 12) := box27686_27_gram2222_leftRows.map Grid.ofRows
private theorem box27686_27_gram2222_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2222_run32 0 0 1 7 (-45009775797126) false = box27686_27_gram2222_left := by decide +kernel

private def box27686_27_gram2222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2222_run32 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram2222_right : Option (Grid 12) := box27686_27_gram2222_rightRows.map Grid.ofRows
private theorem box27686_27_gram2222_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2222_run32 0 0 1 7 (-45009775797126) true = box27686_27_gram2222_right := by decide +kernel

private def box27686_27_gram2223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2222_left.bind (run row27686Orientation.signs 28 0x819798b687a1967197318621762186b981a798b69675617587a382a3a2732173985397539543914375a196715471a3715371437197317621))).map Grid.toRows)
private def box27686_27_gram2223_run0 : Option (Grid 12) := box27686_27_gram2223_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2223_run0_eq : (box27686_27_gram2222_left.bind (run row27686Orientation.signs 28 0x819798b687a1967197318621762186b981a798b69675617587a382a3a2732173985397539543914375a196715471a3715371437197317621)) = box27686_27_gram2223_run0 := by decide +kernel

private theorem box27686_27_gram2223_run : box27686_27_gram2222_left.bind (run row27686Orientation.signs 28 0x819798b687a1967197318621762186b981a798b69675617587a382a3a2732173985397539543914375a196715471a3715371437197317621) = box27686_27_gram2223_run0 :=
  box27686_27_gram2223_run0_eq

def box27686_27_gram2223 : Tree 12 := .close 28 0x819798b687a1967197318621762186b981a798b69675617587a382a3a2732173985397539543914375a196715471a3715371437197317621
private theorem box27686_27_gram2223_checked : box27686_27_gram2223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2222_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2223_run (by decide +kernel)

private def box27686_27_gram2224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2222_right.bind (run row27686Orientation.signs 20 0x96b898b6967186719731984084a781a7617587a380a391439043a07287a175a1a371437170317621))).map Grid.toRows)
private def box27686_27_gram2224_run0 : Option (Grid 12) := box27686_27_gram2224_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2224_run0_eq : (box27686_27_gram2222_right.bind (run row27686Orientation.signs 20 0x96b898b6967186719731984084a781a7617587a380a391439043a07287a175a1a371437170317621)) = box27686_27_gram2224_run0 := by decide +kernel

private theorem box27686_27_gram2224_run : box27686_27_gram2222_right.bind (run row27686Orientation.signs 20 0x96b898b6967186719731984084a781a7617587a380a391439043a07287a175a1a371437170317621) = box27686_27_gram2224_run0 :=
  box27686_27_gram2224_run0_eq

def box27686_27_gram2224 : Tree 12 := .close 20 0x96b898b6967186719731984084a781a7617587a380a391439043a07287a175a1a371437170317621
private theorem box27686_27_gram2224_checked : box27686_27_gram2224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2222_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2224_run (by decide +kernel)

def box27686_27_gram2222 : Tree 12 := .split 45 0x862161a582732173a62132a0a273217382a1a05132a0a27321735073a051705132a08573a2738173507387a132a0a0517051a27381735073914387a153717051403132a043a76175957487a3a273a073507375a154a1a471a371 1 7 (-45009775797126) box27686_27_gram2223 box27686_27_gram2224
private theorem box27686_27_gram2222_checked : box27686_27_gram2222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2220_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2222_run box27686_27_gram2222_left_eq box27686_27_gram2222_right_eq box27686_27_gram2223_checked box27686_27_gram2224_checked

def box27686_27_gram2220 : Tree 12 := .split 19 0x762161757621217332a0a27332a0a273973132a0a27332a0a273a0739143a072a37143717031 1 10 (135538463514766) box27686_27_gram2221 box27686_27_gram2222
private theorem box27686_27_gram2220_checked : box27686_27_gram2220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2214_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2220_run box27686_27_gram2220_left_eq box27686_27_gram2220_right_eq box27686_27_gram2221_checked box27686_27_gram2222_checked

def box27686_27_gram2214 : Tree 12 := .split 8 0x7653537161a5a653635275a1a3715371 3 7 (49972887551607) box27686_27_gram2215 box27686_27_gram2220
private theorem box27686_27_gram2214_checked : box27686_27_gram2214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2213_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2214_run box27686_27_gram2214_left_eq box27686_27_gram2214_right_eq box27686_27_gram2215_checked box27686_27_gram2220_checked

private def box27686_27_gram2225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2213_right.bind (run row27686Orientation.signs 7 0x7621213032102130321021734371))).map Grid.toRows)
private def box27686_27_gram2225_run0 : Option (Grid 12) := box27686_27_gram2225_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2225_run0_eq : (box27686_27_gram2213_right.bind (run row27686Orientation.signs 7 0x7621213032102130321021734371)) = box27686_27_gram2225_run0 := by decide +kernel

private theorem box27686_27_gram2225_run : box27686_27_gram2213_right.bind (run row27686Orientation.signs 7 0x7621213032102130321021734371) = box27686_27_gram2225_run0 :=
  box27686_27_gram2225_run0_eq

private def box27686_27_gram2225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2225_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram2225_left : Option (Grid 12) := box27686_27_gram2225_leftRows.map Grid.ofRows
private theorem box27686_27_gram2225_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2225_run0 0 0 3 7 (49972887551607) false = box27686_27_gram2225_left := by decide +kernel

private def box27686_27_gram2225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2225_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram2225_right : Option (Grid 12) := box27686_27_gram2225_rightRows.map Grid.ofRows
private theorem box27686_27_gram2225_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2225_run0 0 0 3 7 (49972887551607) true = box27686_27_gram2225_right := by decide +kernel

private def box27686_27_gram2226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2225_left.bind (run row27686Orientation.signs 18 0x21303210914364a164714231a6212130321043a7617575a3a2732173a072a37153717031))).map Grid.toRows)
private def box27686_27_gram2226_run0 : Option (Grid 12) := box27686_27_gram2226_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2226_run0_eq : (box27686_27_gram2225_left.bind (run row27686Orientation.signs 18 0x21303210914364a164714231a6212130321043a7617575a3a2732173a072a37153717031)) = box27686_27_gram2226_run0 := by decide +kernel

private theorem box27686_27_gram2226_run : box27686_27_gram2225_left.bind (run row27686Orientation.signs 18 0x21303210914364a164714231a6212130321043a7617575a3a2732173a072a37153717031) = box27686_27_gram2226_run0 :=
  box27686_27_gram2226_run0_eq

private def box27686_27_gram2226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2226_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2226_left : Option (Grid 12) := box27686_27_gram2226_leftRows.map Grid.ofRows
private theorem box27686_27_gram2226_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2226_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2226_left := by decide +kernel

private def box27686_27_gram2226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2226_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2226_right : Option (Grid 12) := box27686_27_gram2226_rightRows.map Grid.ofRows
private theorem box27686_27_gram2226_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2226_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2226_right := by decide +kernel

private def box27686_27_gram2227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2226_left.bind (run row27686Orientation.signs 12 0xb193b38484a787a18273817387a3a27387a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2227_run0 : Option (Grid 12) := box27686_27_gram2227_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2227_run0_eq : (box27686_27_gram2226_left.bind (run row27686Orientation.signs 12 0xb193b38484a787a18273817387a3a27387a182a1a471a371)) = box27686_27_gram2227_run0 := by decide +kernel

private theorem box27686_27_gram2227_run : box27686_27_gram2226_left.bind (run row27686Orientation.signs 12 0xb193b38484a787a18273817387a3a27387a182a1a471a371) = box27686_27_gram2227_run0 :=
  box27686_27_gram2227_run0_eq

private def box27686_27_gram2227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2227_run0 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram2227_left : Option (Grid 12) := box27686_27_gram2227_leftRows.map Grid.ofRows
private theorem box27686_27_gram2227_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2227_run0 0 0 1 7 (-33823315091178) false = box27686_27_gram2227_left := by decide +kernel

private def box27686_27_gram2227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2227_run0 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram2227_right : Option (Grid 12) := box27686_27_gram2227_rightRows.map Grid.ofRows
private theorem box27686_27_gram2227_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2227_run0 0 0 1 7 (-33823315091178) true = box27686_27_gram2227_right := by decide +kernel

private def box27686_27_gram2228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2227_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a32173a0738073914375a1a371437170317621))).map Grid.toRows)
private def box27686_27_gram2228_run0 : Option (Grid 12) := box27686_27_gram2228_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2228_run0_eq : (box27686_27_gram2227_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a32173a0738073914375a1a371437170317621)) = box27686_27_gram2228_run0 := by decide +kernel

private theorem box27686_27_gram2228_run : box27686_27_gram2227_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a32173a0738073914375a1a371437170317621) = box27686_27_gram2228_run0 :=
  box27686_27_gram2228_run0_eq

def box27686_27_gram2228 : Tree 12 := .close 26 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a32173a0738073914375a1a371437170317621
private theorem box27686_27_gram2228_checked : box27686_27_gram2228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2227_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2228_run (by decide +kernel)

private def box27686_27_gram2229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2227_right.bind (run row27686Orientation.signs 28 0xb265b283b57382735273b791b781b571b371b1766175b794b18487a384a3b1939743914384a287a175a1b781a471a3714371427197317621))).map Grid.toRows)
private def box27686_27_gram2229_run0 : Option (Grid 12) := box27686_27_gram2229_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2229_run0_eq : (box27686_27_gram2227_right.bind (run row27686Orientation.signs 28 0xb265b283b57382735273b791b781b571b371b1766175b794b18487a384a3b1939743914384a287a175a1b781a471a3714371427197317621)) = box27686_27_gram2229_run0 := by decide +kernel

private theorem box27686_27_gram2229_run : box27686_27_gram2227_right.bind (run row27686Orientation.signs 28 0xb265b283b57382735273b791b781b571b371b1766175b794b18487a384a3b1939743914384a287a175a1b781a471a3714371427197317621) = box27686_27_gram2229_run0 :=
  box27686_27_gram2229_run0_eq

def box27686_27_gram2229 : Tree 12 := .close 28 0xb265b283b57382735273b791b781b571b371b1766175b794b18487a384a3b1939743914384a287a175a1b781a471a3714371427197317621
private theorem box27686_27_gram2229_checked : box27686_27_gram2229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2227_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2229_run (by decide +kernel)

def box27686_27_gram2227 : Tree 12 := .split 12 0xb193b38484a787a18273817387a3a27387a182a1a471a371 1 7 (-33823315091178) box27686_27_gram2228 box27686_27_gram2229
private theorem box27686_27_gram2227_checked : box27686_27_gram2227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2226_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2227_run box27686_27_gram2227_left_eq box27686_27_gram2227_right_eq box27686_27_gram2228_checked box27686_27_gram2229_checked

private def box27686_27_gram2230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2226_right.bind (run row27686Orientation.signs 32 0xb1626052b78161a5b38484a7b794b193217387a19731503132a0a940b3849574a2735273817350739753954391435371a031403184a743a7957487a387a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2230_run0 : Option (Grid 12) := box27686_27_gram2230_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2230_run0_eq : (box27686_27_gram2226_right.bind (run row27686Orientation.signs 32 0xb1626052b78161a5b38484a7b794b193217387a19731503132a0a940b3849574a2735273817350739753954391435371a031403184a743a7957487a387a175a154a1a471a371)) = box27686_27_gram2230_run0 := by decide +kernel

private def box27686_27_gram2230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2230_run0.bind (run row27686Orientation.signs 3 0xb1626052b781))).map Grid.toRows)
private def box27686_27_gram2230_run32 : Option (Grid 12) := box27686_27_gram2230_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2230_run32_eq : (box27686_27_gram2230_run0.bind (run row27686Orientation.signs 3 0xb1626052b781)) = box27686_27_gram2230_run32 := by decide +kernel

private theorem box27686_27_gram2230_run : box27686_27_gram2226_right.bind (run row27686Orientation.signs 35 0xb1626052b78161a5b38484a7b794b193217387a19731503132a0a940b3849574a2735273817350739753954391435371a031403184a743a7957487a387a175a154a1a471a371) = box27686_27_gram2230_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb1626052b78161a5b38484a7b794b193217387a19731503132a0a940b3849574a2735273817350739753954391435371a031403184a743a7957487a387a175a154a1a471a371 box27686_27_gram2230_run0_eq (box27686_27_gram2230_run32_eq)

private def box27686_27_gram2230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2230_run32 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram2230_left : Option (Grid 12) := box27686_27_gram2230_leftRows.map Grid.ofRows
private theorem box27686_27_gram2230_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2230_run32 0 0 1 7 (-33823315091178) false = box27686_27_gram2230_left := by decide +kernel

private def box27686_27_gram2230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2230_run32 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram2230_right : Option (Grid 12) := box27686_27_gram2230_rightRows.map Grid.ofRows
private theorem box27686_27_gram2230_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2230_run32 0 0 1 7 (-33823315091178) true = box27686_27_gram2230_right := by decide +kernel

private def box27686_27_gram2231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2230_left.bind (run row27686Orientation.signs 32 0x21b6b1766175b794b294b194b764b26492a3a2734273217364719731762132a0b490a94042a76475b06590a3b493b083a2732173a073807350739143a072607275a1b571a471a3715371437170317621))).map Grid.toRows)
private def box27686_27_gram2231_run0 : Option (Grid 12) := box27686_27_gram2231_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2231_run0_eq : (box27686_27_gram2230_left.bind (run row27686Orientation.signs 32 0x21b6b1766175b794b294b194b764b26492a3a2734273217364719731762132a0b490a94042a76475b06590a3b493b083a2732173a073807350739143a072607275a1b571a471a3715371437170317621)) = box27686_27_gram2231_run0 := by decide +kernel

private def box27686_27_gram2231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2231_run0.bind (run row27686Orientation.signs 8 0x21b6b1766175b794b294b194b764b264))).map Grid.toRows)
private def box27686_27_gram2231_run32 : Option (Grid 12) := box27686_27_gram2231_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2231_run32_eq : (box27686_27_gram2231_run0.bind (run row27686Orientation.signs 8 0x21b6b1766175b794b294b194b764b264)) = box27686_27_gram2231_run32 := by decide +kernel

private theorem box27686_27_gram2231_run : box27686_27_gram2230_left.bind (run row27686Orientation.signs 40 0x21b6b1766175b794b294b194b764b26492a3a2734273217364719731762132a0b490a94042a76475b06590a3b493b083a2732173a073807350739143a072607275a1b571a471a3715371437170317621) = box27686_27_gram2231_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x21b6b1766175b794b294b194b764b26492a3a2734273217364719731762132a0b490a94042a76475b06590a3b493b083a2732173a073807350739143a072607275a1b571a471a3715371437170317621 box27686_27_gram2231_run0_eq (box27686_27_gram2231_run32_eq)

def box27686_27_gram2231 : Tree 12 := .close 40 0x21b6b1766175b794b294b194b764b26492a3a2734273217364719731762132a0b490a94042a76475b06590a3b493b083a2732173a073807350739143a072607275a1b571a471a3715371437170317621
private theorem box27686_27_gram2231_checked : box27686_27_gram2231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2230_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2231_run (by decide +kernel)

private def box27686_27_gram2232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2230_right.bind (run row27686Orientation.signs 32 0xb432b261b43132a0b49043a742a7b1766175b265b065b794b593b493b193b0835273217380735073975395439143a072b571a4715471a37153714371754170317621))).map Grid.toRows)
private def box27686_27_gram2232_run0 : Option (Grid 12) := box27686_27_gram2232_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2232_run0_eq : (box27686_27_gram2230_right.bind (run row27686Orientation.signs 32 0xb432b261b43132a0b49043a742a7b1766175b265b065b794b593b493b193b0835273217380735073975395439143a072b571a4715471a37153714371754170317621)) = box27686_27_gram2232_run0 := by decide +kernel

private def box27686_27_gram2232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2232_run0.bind (run row27686Orientation.signs 1 0xb432))).map Grid.toRows)
private def box27686_27_gram2232_run32 : Option (Grid 12) := box27686_27_gram2232_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2232_run32_eq : (box27686_27_gram2232_run0.bind (run row27686Orientation.signs 1 0xb432)) = box27686_27_gram2232_run32 := by decide +kernel

private theorem box27686_27_gram2232_run : box27686_27_gram2230_right.bind (run row27686Orientation.signs 33 0xb432b261b43132a0b49043a742a7b1766175b265b065b794b593b493b193b0835273217380735073975395439143a072b571a4715471a37153714371754170317621) = box27686_27_gram2232_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb432b261b43132a0b49043a742a7b1766175b265b065b794b593b493b193b0835273217380735073975395439143a072b571a4715471a37153714371754170317621 box27686_27_gram2232_run0_eq (box27686_27_gram2232_run32_eq)

def box27686_27_gram2232 : Tree 12 := .close 33 0xb432b261b43132a0b49043a742a7b1766175b265b065b794b593b493b193b0835273217380735073975395439143a072b571a4715471a37153714371754170317621
private theorem box27686_27_gram2232_checked : box27686_27_gram2232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2230_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2232_run (by decide +kernel)

def box27686_27_gram2230 : Tree 12 := .split 35 0xb1626052b78161a5b38484a7b794b193217387a19731503132a0a940b3849574a2735273817350739753954391435371a031403184a743a7957487a387a175a154a1a471a371 1 7 (-33823315091178) box27686_27_gram2231 box27686_27_gram2232
private theorem box27686_27_gram2230_checked : box27686_27_gram2230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2226_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2230_run box27686_27_gram2230_left_eq box27686_27_gram2230_right_eq box27686_27_gram2231_checked box27686_27_gram2232_checked

def box27686_27_gram2226 : Tree 12 := .split 18 0x21303210914364a164714231a6212130321043a7617575a3a2732173a072a37153717031 1 10 (135538463514766) box27686_27_gram2227 box27686_27_gram2230
private theorem box27686_27_gram2226_checked : box27686_27_gram2226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2225_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2226_run box27686_27_gram2226_left_eq box27686_27_gram2226_right_eq box27686_27_gram2227_checked box27686_27_gram2230_checked

private def box27686_27_gram2233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2225_right.bind (run row27686Orientation.signs 9 0xb7949731403143a79143a072a37143717031))).map Grid.toRows)
private def box27686_27_gram2233_run0 : Option (Grid 12) := box27686_27_gram2233_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2233_run0_eq : (box27686_27_gram2225_right.bind (run row27686Orientation.signs 9 0xb7949731403143a79143a072a37143717031)) = box27686_27_gram2233_run0 := by decide +kernel

private theorem box27686_27_gram2233_run : box27686_27_gram2225_right.bind (run row27686Orientation.signs 9 0xb7949731403143a79143a072a37143717031) = box27686_27_gram2233_run0 :=
  box27686_27_gram2233_run0_eq

private def box27686_27_gram2233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2233_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2233_left : Option (Grid 12) := box27686_27_gram2233_leftRows.map Grid.ofRows
private theorem box27686_27_gram2233_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2233_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2233_left := by decide +kernel

private def box27686_27_gram2233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2233_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2233_right : Option (Grid 12) := box27686_27_gram2233_rightRows.map Grid.ofRows
private theorem box27686_27_gram2233_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2233_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2233_right := by decide +kernel

private def box27686_27_gram2234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2233_left.bind (run row27686Orientation.signs 32 0xb162617586217621a9406175b38482a390a3a273217387a1762132a084a761758573a2738173217387a1a05182738173507387a153719541534132a0a94087a3a273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2234_run0 : Option (Grid 12) := box27686_27_gram2234_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2234_run0_eq : (box27686_27_gram2233_left.bind (run row27686Orientation.signs 32 0xb162617586217621a9406175b38482a390a3a273217387a1762132a084a761758573a2738173217387a1a05182738173507387a153719541534132a0a94087a3a273a07375a154a182a1a471a371)) = box27686_27_gram2234_run0 := by decide +kernel

private def box27686_27_gram2234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2234_run0.bind (run row27686Orientation.signs 7 0xb162617586217621a9406175b384))).map Grid.toRows)
private def box27686_27_gram2234_run32 : Option (Grid 12) := box27686_27_gram2234_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2234_run32_eq : (box27686_27_gram2234_run0.bind (run row27686Orientation.signs 7 0xb162617586217621a9406175b384)) = box27686_27_gram2234_run32 := by decide +kernel

private theorem box27686_27_gram2234_run : box27686_27_gram2233_left.bind (run row27686Orientation.signs 39 0xb162617586217621a9406175b38482a390a3a273217387a1762132a084a761758573a2738173217387a1a05182738173507387a153719541534132a0a94087a3a273a07375a154a182a1a471a371) = box27686_27_gram2234_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb162617586217621a9406175b38482a390a3a273217387a1762132a084a761758573a2738173217387a1a05182738173507387a153719541534132a0a94087a3a273a07375a154a182a1a471a371 box27686_27_gram2234_run0_eq (box27686_27_gram2234_run32_eq)

private def box27686_27_gram2234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2234_run32 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram2234_left : Option (Grid 12) := box27686_27_gram2234_leftRows.map Grid.ofRows
private theorem box27686_27_gram2234_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2234_run32 0 0 1 7 (-33823315091178) false = box27686_27_gram2234_left := by decide +kernel

private def box27686_27_gram2234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2234_run32 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram2234_right : Option (Grid 12) := box27686_27_gram2234_rightRows.map Grid.ofRows
private theorem box27686_27_gram2234_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2234_run32 0 0 1 7 (-33823315091178) true = box27686_27_gram2234_right := by decide +kernel

private def box27686_27_gram2235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2234_left.bind (run row27686Orientation.signs 32 0xb19898b6b1766175b1938173b7819671973186217621984086b996b884a798b696756175b384957487a382a390a380a3b193a27381732173a07380739853975395439143a07275a15471a3715371437170317621))).map Grid.toRows)
private def box27686_27_gram2235_run0 : Option (Grid 12) := box27686_27_gram2235_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2235_run0_eq : (box27686_27_gram2234_left.bind (run row27686Orientation.signs 32 0xb19898b6b1766175b1938173b7819671973186217621984086b996b884a798b696756175b384957487a382a390a380a3b193a27381732173a07380739853975395439143a07275a15471a3715371437170317621)) = box27686_27_gram2235_run0 := by decide +kernel

private def box27686_27_gram2235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2235_run0.bind (run row27686Orientation.signs 10 0xb19898b6b1766175b1938173b781967197318621))).map Grid.toRows)
private def box27686_27_gram2235_run32 : Option (Grid 12) := box27686_27_gram2235_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2235_run32_eq : (box27686_27_gram2235_run0.bind (run row27686Orientation.signs 10 0xb19898b6b1766175b1938173b781967197318621)) = box27686_27_gram2235_run32 := by decide +kernel

private theorem box27686_27_gram2235_run : box27686_27_gram2234_left.bind (run row27686Orientation.signs 42 0xb19898b6b1766175b1938173b7819671973186217621984086b996b884a798b696756175b384957487a382a390a380a3b193a27381732173a07380739853975395439143a07275a15471a3715371437170317621) = box27686_27_gram2235_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb19898b6b1766175b1938173b7819671973186217621984086b996b884a798b696756175b384957487a382a390a380a3b193a27381732173a07380739853975395439143a07275a15471a3715371437170317621 box27686_27_gram2235_run0_eq (box27686_27_gram2235_run32_eq)

def box27686_27_gram2235 : Tree 12 := .close 42 0xb19898b6b1766175b1938173b7819671973186217621984086b996b884a798b696756175b384957487a382a390a380a3b193a27381732173a07380739853975395439143a07275a15471a3715371437170317621
private theorem box27686_27_gram2235_checked : box27686_27_gram2235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2234_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2235_run (by decide +kernel)

private def box27686_27_gram2236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2234_right.bind (run row27686Orientation.signs 22 0xb265b593b2835273b571b371b1766175b794b184b19397439543914375a184a1b781a4715471537143717621))).map Grid.toRows)
private def box27686_27_gram2236_run0 : Option (Grid 12) := box27686_27_gram2236_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2236_run0_eq : (box27686_27_gram2234_right.bind (run row27686Orientation.signs 22 0xb265b593b2835273b571b371b1766175b794b184b19397439543914375a184a1b781a4715471537143717621)) = box27686_27_gram2236_run0 := by decide +kernel

private theorem box27686_27_gram2236_run : box27686_27_gram2234_right.bind (run row27686Orientation.signs 22 0xb265b593b2835273b571b371b1766175b794b184b19397439543914375a184a1b781a4715471537143717621) = box27686_27_gram2236_run0 :=
  box27686_27_gram2236_run0_eq

def box27686_27_gram2236 : Tree 12 := .close 22 0xb265b593b2835273b571b371b1766175b794b184b19397439543914375a184a1b781a4715471537143717621
private theorem box27686_27_gram2236_checked : box27686_27_gram2236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2234_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2236_run (by decide +kernel)

def box27686_27_gram2234 : Tree 12 := .split 39 0xb162617586217621a9406175b38482a390a3a273217387a1762132a084a761758573a2738173217387a1a05182738173507387a153719541534132a0a94087a3a273a07375a154a182a1a471a371 1 7 (-33823315091178) box27686_27_gram2235 box27686_27_gram2236
private theorem box27686_27_gram2234_checked : box27686_27_gram2234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2233_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2234_run box27686_27_gram2234_left_eq box27686_27_gram2234_right_eq box27686_27_gram2235_checked box27686_27_gram2236_checked

private def box27686_27_gram2237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2233_right.bind (run row27686Orientation.signs 14 0x217332a0a94043a76175a974957487a3a273a07387a175a154a1a371))).map Grid.toRows)
private def box27686_27_gram2237_run0 : Option (Grid 12) := box27686_27_gram2237_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2237_run0_eq : (box27686_27_gram2233_right.bind (run row27686Orientation.signs 14 0x217332a0a94043a76175a974957487a3a273a07387a175a154a1a371)) = box27686_27_gram2237_run0 := by decide +kernel

private theorem box27686_27_gram2237_run : box27686_27_gram2233_right.bind (run row27686Orientation.signs 14 0x217332a0a94043a76175a974957487a3a273a07387a175a154a1a371) = box27686_27_gram2237_run0 :=
  box27686_27_gram2237_run0_eq

private def box27686_27_gram2237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2237_run0 0 0 1 7 (-33823315091178) false).map Grid.toRows)
private def box27686_27_gram2237_left : Option (Grid 12) := box27686_27_gram2237_leftRows.map Grid.ofRows
private theorem box27686_27_gram2237_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2237_run0 0 0 1 7 (-33823315091178) false = box27686_27_gram2237_left := by decide +kernel

private def box27686_27_gram2237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2237_run0 0 0 1 7 (-33823315091178) true).map Grid.toRows)
private def box27686_27_gram2237_right : Option (Grid 12) := box27686_27_gram2237_rightRows.map Grid.ofRows
private theorem box27686_27_gram2237_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2237_run0 0 0 1 7 (-33823315091178) true = box27686_27_gram2237_right := by decide +kernel

private def box27686_27_gram2238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2237_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596718671537197317621984084a7617587a390a380a381732173a0738073914375a1a371437170317621))).map Grid.toRows)
private def box27686_27_gram2238_run0 : Option (Grid 12) := box27686_27_gram2238_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2238_run0_eq : (box27686_27_gram2237_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596718671537197317621984084a7617587a390a380a381732173a0738073914375a1a371437170317621)) = box27686_27_gram2238_run0 := by decide +kernel

private theorem box27686_27_gram2238_run : box27686_27_gram2237_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596718671537197317621984084a7617587a390a380a381732173a0738073914375a1a371437170317621) = box27686_27_gram2238_run0 :=
  box27686_27_gram2238_run0_eq

def box27686_27_gram2238 : Tree 12 := .close 26 0x63b996b8b39898b6637596718671537197317621984084a7617587a390a380a381732173a0738073914375a1a371437170317621
private theorem box27686_27_gram2238_checked : box27686_27_gram2238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2237_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2238_run (by decide +kernel)

private def box27686_27_gram2239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2237_right.bind (run row27686Orientation.signs 25 0x7632763132a063b9b376967563756175b794b38484a3a273a07397539543a072b781a4715471a37153714371754170317621))).map Grid.toRows)
private def box27686_27_gram2239_run0 : Option (Grid 12) := box27686_27_gram2239_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2239_run0_eq : (box27686_27_gram2237_right.bind (run row27686Orientation.signs 25 0x7632763132a063b9b376967563756175b794b38484a3a273a07397539543a072b781a4715471a37153714371754170317621)) = box27686_27_gram2239_run0 := by decide +kernel

private theorem box27686_27_gram2239_run : box27686_27_gram2237_right.bind (run row27686Orientation.signs 25 0x7632763132a063b9b376967563756175b794b38484a3a273a07397539543a072b781a4715471a37153714371754170317621) = box27686_27_gram2239_run0 :=
  box27686_27_gram2239_run0_eq

def box27686_27_gram2239 : Tree 12 := .close 25 0x7632763132a063b9b376967563756175b794b38484a3a273a07397539543a072b781a4715471a37153714371754170317621
private theorem box27686_27_gram2239_checked : box27686_27_gram2239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2237_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2239_run (by decide +kernel)

def box27686_27_gram2237 : Tree 12 := .split 14 0x217332a0a94043a76175a974957487a3a273a07387a175a154a1a371 1 7 (-33823315091178) box27686_27_gram2238 box27686_27_gram2239
private theorem box27686_27_gram2237_checked : box27686_27_gram2237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2233_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2237_run box27686_27_gram2237_left_eq box27686_27_gram2237_right_eq box27686_27_gram2238_checked box27686_27_gram2239_checked

def box27686_27_gram2233 : Tree 12 := .split 9 0xb7949731403143a79143a072a37143717031 1 10 (135538463514766) box27686_27_gram2234 box27686_27_gram2237
private theorem box27686_27_gram2233_checked : box27686_27_gram2233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2225_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2233_run box27686_27_gram2233_left_eq box27686_27_gram2233_right_eq box27686_27_gram2234_checked box27686_27_gram2237_checked

def box27686_27_gram2225 : Tree 12 := .split 7 0x7621213032102130321021734371 3 7 (49972887551607) box27686_27_gram2226 box27686_27_gram2233
private theorem box27686_27_gram2225_checked : box27686_27_gram2225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2213_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2225_run box27686_27_gram2225_left_eq box27686_27_gram2225_right_eq box27686_27_gram2226_checked box27686_27_gram2233_checked

def box27686_27_gram2213 : Tree 12 := .split 11 0x61a5a6537653635252735371321043a775a1a471a371 1 7 (-39416545444152) box27686_27_gram2214 box27686_27_gram2225
theorem box27686_27_gram2213_checked : box27686_27_gram2213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2201_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2213_run box27686_27_gram2213_left_eq box27686_27_gram2213_right_eq box27686_27_gram2214_checked box27686_27_gram2225_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
