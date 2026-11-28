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
private def box27686_28_gram2479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2463_right.bind (run row27686Orientation.signs 10 0x32a06372a03132a0a27376536372a072a3717031))).map Grid.toRows)
private def box27686_28_gram2479_run0 : Option (Grid 12) := box27686_28_gram2479_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2479_run0_eq : (box27686_28_gram2463_right.bind (run row27686Orientation.signs 10 0x32a06372a03132a0a27376536372a072a3717031)) = box27686_28_gram2479_run0 := by decide +kernel

private theorem box27686_28_gram2479_run : box27686_28_gram2463_right.bind (run row27686Orientation.signs 10 0x32a06372a03132a0a27376536372a072a3717031) = box27686_28_gram2479_run0 :=
  box27686_28_gram2479_run0_eq

private def box27686_28_gram2479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2479_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram2479_left : Option (Grid 12) := box27686_28_gram2479_leftRows.map Grid.ofRows
private theorem box27686_28_gram2479_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2479_run0 0 0 1 10 (152780222060810) false = box27686_28_gram2479_left := by decide +kernel

private def box27686_28_gram2479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2479_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram2479_right : Option (Grid 12) := box27686_28_gram2479_rightRows.map Grid.ofRows
private theorem box27686_28_gram2479_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2479_run0 0 0 1 10 (152780222060810) true = box27686_28_gram2479_right := by decide +kernel

private def box27686_28_gram2480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2479_left.bind (run row27686Orientation.signs 16 0x61a5a65376536352527332a0a27332a0a2735371534143a775a154a1a471a031))).map Grid.toRows)
private def box27686_28_gram2480_run0 : Option (Grid 12) := box27686_28_gram2480_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2480_run0_eq : (box27686_28_gram2479_left.bind (run row27686Orientation.signs 16 0x61a5a65376536352527332a0a27332a0a2735371534143a775a154a1a471a031)) = box27686_28_gram2480_run0 := by decide +kernel

private theorem box27686_28_gram2480_run : box27686_28_gram2479_left.bind (run row27686Orientation.signs 16 0x61a5a65376536352527332a0a27332a0a2735371534143a775a154a1a471a031) = box27686_28_gram2480_run0 :=
  box27686_28_gram2480_run0_eq

private def box27686_28_gram2480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2480_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2480_left : Option (Grid 12) := box27686_28_gram2480_leftRows.map Grid.ofRows
private theorem box27686_28_gram2480_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2480_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2480_left := by decide +kernel

private def box27686_28_gram2480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2480_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2480_right : Option (Grid 12) := box27686_28_gram2480_rightRows.map Grid.ofRows
private theorem box27686_28_gram2480_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2480_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2480_right := by decide +kernel

private def box27686_28_gram2481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2480_left.bind (run row27686Orientation.signs 19 0x32a0a273a0517051503132a09574a273a0735073537197319143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram2481_run0 : Option (Grid 12) := box27686_28_gram2481_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2481_run0_eq : (box27686_28_gram2480_left.bind (run row27686Orientation.signs 19 0x32a0a273a0517051503132a09574a273a0735073537197319143a07275a1a471a37143717031)) = box27686_28_gram2481_run0 := by decide +kernel

private theorem box27686_28_gram2481_run : box27686_28_gram2480_left.bind (run row27686Orientation.signs 19 0x32a0a273a0517051503132a09574a273a0735073537197319143a07275a1a471a37143717031) = box27686_28_gram2481_run0 :=
  box27686_28_gram2481_run0_eq

private def box27686_28_gram2481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2481_run0 0 0 3 7 (62122013767611) false).map Grid.toRows)
private def box27686_28_gram2481_left : Option (Grid 12) := box27686_28_gram2481_leftRows.map Grid.ofRows
private theorem box27686_28_gram2481_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2481_run0 0 0 3 7 (62122013767611) false = box27686_28_gram2481_left := by decide +kernel

private def box27686_28_gram2481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2481_run0 0 0 3 7 (62122013767611) true).map Grid.toRows)
private def box27686_28_gram2481_right : Option (Grid 12) := box27686_28_gram2481_rightRows.map Grid.ofRows
private theorem box27686_28_gram2481_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2481_run0 0 0 3 7 (62122013767611) true = box27686_28_gram2481_right := by decide +kernel

private def box27686_28_gram2482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2481_left.bind (run row27686Orientation.signs 12 0x7051403132a0a2732173a0735073a072a371537143717031))).map Grid.toRows)
private def box27686_28_gram2482_run0 : Option (Grid 12) := box27686_28_gram2482_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2482_run0_eq : (box27686_28_gram2481_left.bind (run row27686Orientation.signs 12 0x7051403132a0a2732173a0735073a072a371537143717031)) = box27686_28_gram2482_run0 := by decide +kernel

private theorem box27686_28_gram2482_run : box27686_28_gram2481_left.bind (run row27686Orientation.signs 12 0x7051403132a0a2732173a0735073a072a371537143717031) = box27686_28_gram2482_run0 :=
  box27686_28_gram2482_run0_eq

private def box27686_28_gram2482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2482_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2482_left : Option (Grid 12) := box27686_28_gram2482_leftRows.map Grid.ofRows
private theorem box27686_28_gram2482_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2482_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2482_left := by decide +kernel

private def box27686_28_gram2482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2482_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2482_right : Option (Grid 12) := box27686_28_gram2482_rightRows.map Grid.ofRows
private theorem box27686_28_gram2482_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2482_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2482_right := by decide +kernel

private def box27686_28_gram2483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2482_left.bind (run row27686Orientation.signs 26 0x862132a0a94084a721a761a58573a273827381732173a372a62132a087a3a273217387a1a05170515031537161a575a182a1a621))).map Grid.toRows)
private def box27686_28_gram2483_run0 : Option (Grid 12) := box27686_28_gram2483_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2483_run0_eq : (box27686_28_gram2482_left.bind (run row27686Orientation.signs 26 0x862132a0a94084a721a761a58573a273827381732173a372a62132a087a3a273217387a1a05170515031537161a575a182a1a621)) = box27686_28_gram2483_run0 := by decide +kernel

private theorem box27686_28_gram2483_run : box27686_28_gram2482_left.bind (run row27686Orientation.signs 26 0x862132a0a94084a721a761a58573a273827381732173a372a62132a087a3a273217387a1a05170515031537161a575a182a1a621) = box27686_28_gram2483_run0 :=
  box27686_28_gram2483_run0_eq

private def box27686_28_gram2483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2483_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram2483_left : Option (Grid 12) := box27686_28_gram2483_leftRows.map Grid.ofRows
private theorem box27686_28_gram2483_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2483_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram2483_left := by decide +kernel

private def box27686_28_gram2483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2483_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram2483_right : Option (Grid 12) := box27686_28_gram2483_rightRows.map Grid.ofRows
private theorem box27686_28_gram2483_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2483_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram2483_right := by decide +kernel

private def box27686_28_gram2484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2483_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b176b175b794b1938173b792b162967197318621762198a092a082a0a94086b998b6b29696756175b38487a392a380a3a2732173a073807398539753954391439043a07275a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_28_gram2484_run0 : Option (Grid 12) := box27686_28_gram2484_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2484_run0_eq : (box27686_28_gram2483_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b176b175b794b1938173b792b162967197318621762198a092a082a0a94086b998b6b29696756175b38487a392a380a3a2732173a073807398539753954391439043a07275a1a4715471a3715371437170317621)) = box27686_28_gram2484_run0 := by decide +kernel

private def box27686_28_gram2484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2484_run0.bind (run row27686Orientation.signs 13 0x61b8b19898b6b176b175b794b1938173b792b162967197318621))).map Grid.toRows)
private def box27686_28_gram2484_run32 : Option (Grid 12) := box27686_28_gram2484_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2484_run32_eq : (box27686_28_gram2484_run0.bind (run row27686Orientation.signs 13 0x61b8b19898b6b176b175b794b1938173b792b162967197318621)) = box27686_28_gram2484_run32 := by decide +kernel

private theorem box27686_28_gram2484_run : box27686_28_gram2483_left.bind (run row27686Orientation.signs 45 0x61b8b19898b6b176b175b794b1938173b792b162967197318621762198a092a082a0a94086b998b6b29696756175b38487a392a380a3a2732173a073807398539753954391439043a07275a1a4715471a3715371437170317621) = box27686_28_gram2484_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61b8b19898b6b176b175b794b1938173b792b162967197318621762198a092a082a0a94086b998b6b29696756175b38487a392a380a3a2732173a073807398539753954391439043a07275a1a4715471a3715371437170317621 box27686_28_gram2484_run0_eq (box27686_28_gram2484_run32_eq)

def box27686_28_gram2484 : Tree 12 := .close 45 0x61b8b19898b6b176b175b794b1938173b792b162967197318621762198a092a082a0a94086b998b6b29696756175b38487a392a380a3a2732173a073807398539753954391439043a07275a1a4715471a3715371437170317621
private theorem box27686_28_gram2484_checked : box27686_28_gram2484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2483_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2484_run (by decide +kernel)

private def box27686_28_gram2485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2483_right.bind (run row27686Orientation.signs 32 0xa680861086b996b898b69875867587a380a38573a0739543a372a072607287a180a1a67196719571857154715371705197315031a6217621602132a086b932a721a798b69675617587a3a27381732173a0739853975395439143a07287a175a154a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_28_gram2485_run0 : Option (Grid 12) := box27686_28_gram2485_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2485_run0_eq : (box27686_28_gram2483_right.bind (run row27686Orientation.signs 32 0xa680861086b996b898b69875867587a380a38573a0739543a372a072607287a180a1a67196719571857154715371705197315031a6217621602132a086b932a721a798b69675617587a3a27381732173a0739853975395439143a07287a175a154a1a4715471a3715371437170317621)) = box27686_28_gram2485_run0 := by decide +kernel

private def box27686_28_gram2485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2485_run0.bind (run row27686Orientation.signs 24 0xa680861086b996b898b69875867587a380a38573a0739543a372a072607287a180a1a671967195718571547153717051))).map Grid.toRows)
private def box27686_28_gram2485_run32 : Option (Grid 12) := box27686_28_gram2485_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2485_run32_eq : (box27686_28_gram2485_run0.bind (run row27686Orientation.signs 24 0xa680861086b996b898b69875867587a380a38573a0739543a372a072607287a180a1a671967195718571547153717051)) = box27686_28_gram2485_run32 := by decide +kernel

private theorem box27686_28_gram2485_run : box27686_28_gram2483_right.bind (run row27686Orientation.signs 56 0xa680861086b996b898b69875867587a380a38573a0739543a372a072607287a180a1a67196719571857154715371705197315031a6217621602132a086b932a721a798b69675617587a3a27381732173a0739853975395439143a07287a175a154a1a4715471a3715371437170317621) = box27686_28_gram2485_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa680861086b996b898b69875867587a380a38573a0739543a372a072607287a180a1a67196719571857154715371705197315031a6217621602132a086b932a721a798b69675617587a3a27381732173a0739853975395439143a07287a175a154a1a4715471a3715371437170317621 box27686_28_gram2485_run0_eq (box27686_28_gram2485_run32_eq)

def box27686_28_gram2485 : Tree 12 := .close 56 0xa680861086b996b898b69875867587a380a38573a0739543a372a072607287a180a1a67196719571857154715371705197315031a6217621602132a086b932a721a798b69675617587a3a27381732173a0739853975395439143a07287a175a154a1a4715471a3715371437170317621
private theorem box27686_28_gram2485_checked : box27686_28_gram2485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2483_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2485_run (by decide +kernel)

def box27686_28_gram2483 : Tree 12 := .split 26 0x862132a0a94084a721a761a58573a273827381732173a372a62132a087a3a273217387a1a05170515031537161a575a182a1a621 1 7 (-45441405010381) box27686_28_gram2484 box27686_28_gram2485
private theorem box27686_28_gram2483_checked : box27686_28_gram2483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2482_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2483_run box27686_28_gram2483_left_eq box27686_28_gram2483_right_eq box27686_28_gram2484_checked box27686_28_gram2485_checked

private def box27686_28_gram2486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2482_right.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b898b661a596a382a3a27382738173a3726371a6218621632132a0a940984084a781a721a761a587a390a380a3a27382732173a073a3727051a62132a0a940213032a721a761a587a3a273a073507387a175a180a1a371a621))).map Grid.toRows)
private def box27686_28_gram2486_run0 : Option (Grid 12) := box27686_28_gram2486_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2486_run0_eq : (box27686_28_gram2482_right.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b898b661a596a382a3a27382738173a3726371a6218621632132a0a940984084a781a721a761a587a390a380a3a27382732173a073a3727051a62132a0a940213032a721a761a587a3a273a073507387a175a180a1a371a621)) = box27686_28_gram2486_run0 := by decide +kernel

private def box27686_28_gram2486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2486_run0.bind (run row27686Orientation.signs 18 0x81628132826132a086b996b898b661a596a382a3a27382738173a3726371a62186216321))).map Grid.toRows)
private def box27686_28_gram2486_run32 : Option (Grid 12) := box27686_28_gram2486_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2486_run32_eq : (box27686_28_gram2486_run0.bind (run row27686Orientation.signs 18 0x81628132826132a086b996b898b661a596a382a3a27382738173a3726371a62186216321)) = box27686_28_gram2486_run32 := by decide +kernel

private theorem box27686_28_gram2486_run : box27686_28_gram2482_right.bind (run row27686Orientation.signs 50 0x81628132826132a086b996b898b661a596a382a3a27382738173a3726371a6218621632132a0a940984084a781a721a761a587a390a380a3a27382732173a073a3727051a62132a0a940213032a721a761a587a3a273a073507387a175a180a1a371a621) = box27686_28_gram2486_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x81628132826132a086b996b898b661a596a382a3a27382738173a3726371a6218621632132a0a940984084a781a721a761a587a390a380a3a27382732173a073a3727051a62132a0a940213032a721a761a587a3a273a073507387a175a180a1a371a621 box27686_28_gram2486_run0_eq (box27686_28_gram2486_run32_eq)

def box27686_28_gram2486 : Tree 12 := .close 50 0x81628132826132a086b996b898b661a596a382a3a27382738173a3726371a6218621632132a0a940984084a781a721a761a587a390a380a3a27382732173a073a3727051a62132a0a940213032a721a761a587a3a273a073507387a175a180a1a371a621
private theorem box27686_28_gram2486_checked : box27686_28_gram2486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2482_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2486_run (by decide +kernel)

def box27686_28_gram2482 : Tree 12 := .split 12 0x7051403132a0a2732173a0735073a072a371537143717031 1 10 (147143773887987) box27686_28_gram2483 box27686_28_gram2486
private theorem box27686_28_gram2482_checked : box27686_28_gram2482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2481_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2482_run box27686_28_gram2482_left_eq box27686_28_gram2482_right_eq box27686_28_gram2483_checked box27686_28_gram2486_checked

private def box27686_28_gram2487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2481_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b661a587a382a390a3a2738273817321738073975395439143a37287a182a196714031a6218621762132a0a940984084a743a721a761a587a390a380a3a273827381732173a073a37287a182a1a62132a0a94021a7617587a3a2732173a073a37280a17051973150314031762132a032a7a2732173a073975395439143a372a072a371537143717031))).map Grid.toRows)
private def box27686_28_gram2487_run0 : Option (Grid 12) := box27686_28_gram2487_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2487_run0_eq : (box27686_28_gram2481_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b661a587a382a390a3a2738273817321738073975395439143a37287a182a196714031a6218621762132a0a940984084a743a721a761a587a390a380a3a273827381732173a073a37287a182a1a62132a0a94021a7617587a3a2732173a073a37280a17051973150314031762132a032a7a2732173a073975395439143a372a072a371537143717031)) = box27686_28_gram2487_run0 := by decide +kernel

private def box27686_28_gram2487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2487_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b661a587a382a390a3a2738273817321738073975395439143a37287a182a196714031a6218621762132a0a940984084a743a721a761a587a390a380a3a273827381732173a073a372))).map Grid.toRows)
private def box27686_28_gram2487_run32 : Option (Grid 12) := box27686_28_gram2487_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2487_run32_eq : (box27686_28_gram2487_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b661a587a382a390a3a2738273817321738073975395439143a37287a182a196714031a6218621762132a0a940984084a743a721a761a587a390a380a3a273827381732173a073a372)) = box27686_28_gram2487_run32 := by decide +kernel

private def box27686_28_gram2487_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2487_run32.bind (run row27686Orientation.signs 19 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b661a587a382a390a3))).map Grid.toRows)
private def box27686_28_gram2487_run64 : Option (Grid 12) := box27686_28_gram2487_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2487_run64_eq : (box27686_28_gram2487_run32.bind (run row27686Orientation.signs 19 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b661a587a382a390a3)) = box27686_28_gram2487_run64 := by decide +kernel

private theorem box27686_28_gram2487_run : box27686_28_gram2481_right.bind (run row27686Orientation.signs 83 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b661a587a382a390a3a2738273817321738073975395439143a37287a182a196714031a6218621762132a0a940984084a743a721a761a587a390a380a3a273827381732173a073a37287a182a1a62132a0a94021a7617587a3a2732173a073a37280a17051973150314031762132a032a7a2732173a073975395439143a372a072a371537143717031) = box27686_28_gram2487_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b661a587a382a390a3a2738273817321738073975395439143a37287a182a196714031a6218621762132a0a940984084a743a721a761a587a390a380a3a273827381732173a073a37287a182a1a62132a0a94021a7617587a3a2732173a073a37280a17051973150314031762132a032a7a2732173a073975395439143a372a072a371537143717031 box27686_28_gram2487_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b661a587a382a390a3a2738273817321738073975395439143a37287a182a196714031a6218621762132a0a940984084a743a721a761a587a390a380a3a273827381732173a073a372 box27686_28_gram2487_run32_eq (box27686_28_gram2487_run64_eq))

def box27686_28_gram2487 : Tree 12 := .close 83 0x63b996b8b39898b69671973186217621632132a0984086b984a721a798b661a587a382a390a3a2738273817321738073975395439143a37287a182a196714031a6218621762132a0a940984084a743a721a761a587a390a380a3a273827381732173a073a37287a182a1a62132a0a94021a7617587a3a2732173a073a37280a17051973150314031762132a032a7a2732173a073975395439143a372a072a371537143717031
private theorem box27686_28_gram2487_checked : box27686_28_gram2487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2481_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2487_run (by decide +kernel)

def box27686_28_gram2481 : Tree 12 := .split 19 0x32a0a273a0517051503132a09574a273a0735073537197319143a07275a1a471a37143717031 3 7 (62122013767611) box27686_28_gram2482 box27686_28_gram2487
private theorem box27686_28_gram2481_checked : box27686_28_gram2481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2480_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2481_run box27686_28_gram2481_left_eq box27686_28_gram2481_right_eq box27686_28_gram2482_checked box27686_28_gram2487_checked

private def box27686_28_gram2488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2480_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a28621632192a0a940964086b998b66475617582a390a3827381732173a372607287a182a16471a03186217621602182a032a0a9409840964084a781a721a76475617587a390a380a3a273217370a2a37282a164717621602132a0a9406175a2732173a3726451a05150314031762132a043a721a76175a2732173a3725341a031762132a0a273217380735073a07287a175a1a4715471a37143717031))).map Grid.toRows)
private def box27686_28_gram2488_run0 : Option (Grid 12) := box27686_28_gram2488_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2488_run0_eq : (box27686_28_gram2480_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a28621632192a0a940964086b998b66475617582a390a3827381732173a372607287a182a16471a03186217621602182a032a0a9409840964084a781a721a76475617587a390a380a3a273217370a2a37282a164717621602132a0a9406175a2732173a3726451a05150314031762132a043a721a76175a2732173a3725341a031762132a0a273217380735073a07287a175a1a4715471a37143717031)) = box27686_28_gram2488_run0 := by decide +kernel

private def box27686_28_gram2488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2488_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a28621632192a0a940964086b998b66475617582a390a3827381732173a372607287a182a16471a03186217621602182a032a0a9409840964084a781a721a76475617587a390a380a3a273217370a2a37282a164717621602132a0a940))).map Grid.toRows)
private def box27686_28_gram2488_run32 : Option (Grid 12) := box27686_28_gram2488_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2488_run32_eq : (box27686_28_gram2488_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a28621632192a0a940964086b998b66475617582a390a3827381732173a372607287a182a16471a03186217621602182a032a0a9409840964084a781a721a76475617587a390a380a3a273217370a2a37282a164717621602132a0a940)) = box27686_28_gram2488_run32 := by decide +kernel

private def box27686_28_gram2488_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2488_run32.bind (run row27686Orientation.signs 19 0x63b996b8b39898b698a28621632192a0a940964086b998b66475617582a390a3827381732173))).map Grid.toRows)
private def box27686_28_gram2488_run64 : Option (Grid 12) := box27686_28_gram2488_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2488_run64_eq : (box27686_28_gram2488_run32.bind (run row27686Orientation.signs 19 0x63b996b8b39898b698a28621632192a0a940964086b998b66475617582a390a3827381732173)) = box27686_28_gram2488_run64 := by decide +kernel

private theorem box27686_28_gram2488_run : box27686_28_gram2480_right.bind (run row27686Orientation.signs 83 0x63b996b8b39898b698a28621632192a0a940964086b998b66475617582a390a3827381732173a372607287a182a16471a03186217621602182a032a0a9409840964084a781a721a76475617587a390a380a3a273217370a2a37282a164717621602132a0a9406175a2732173a3726451a05150314031762132a043a721a76175a2732173a3725341a031762132a0a273217380735073a07287a175a1a4715471a37143717031) = box27686_28_gram2488_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x63b996b8b39898b698a28621632192a0a940964086b998b66475617582a390a3827381732173a372607287a182a16471a03186217621602182a032a0a9409840964084a781a721a76475617587a390a380a3a273217370a2a37282a164717621602132a0a9406175a2732173a3726451a05150314031762132a043a721a76175a2732173a3725341a031762132a0a273217380735073a07287a175a1a4715471a37143717031 box27686_28_gram2488_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b698a28621632192a0a940964086b998b66475617582a390a3827381732173a372607287a182a16471a03186217621602182a032a0a9409840964084a781a721a76475617587a390a380a3a273217370a2a37282a164717621602132a0a940 box27686_28_gram2488_run32_eq (box27686_28_gram2488_run64_eq))

def box27686_28_gram2488 : Tree 12 := .close 83 0x63b996b8b39898b698a28621632192a0a940964086b998b66475617582a390a3827381732173a372607287a182a16471a03186217621602182a032a0a9409840964084a781a721a76475617587a390a380a3a273217370a2a37282a164717621602132a0a9406175a2732173a3726451a05150314031762132a043a721a76175a2732173a3725341a031762132a0a273217380735073a07287a175a1a4715471a37143717031
private theorem box27686_28_gram2488_checked : box27686_28_gram2488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2480_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2488_run (by decide +kernel)

def box27686_28_gram2480 : Tree 12 := .split 16 0x61a5a65376536352527332a0a27332a0a2735371534143a775a154a1a471a031 1 7 (-39887057426491) box27686_28_gram2481 box27686_28_gram2488
private theorem box27686_28_gram2480_checked : box27686_28_gram2480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2479_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2480_run box27686_28_gram2480_left_eq box27686_28_gram2480_right_eq box27686_28_gram2481_checked box27686_28_gram2488_checked

private def box27686_28_gram2489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2479_right.bind (run row27686Orientation.signs 32 0x312032a721a7a273a372a3212130321032a721a7a273a3212130321032a721a721a3a273a321321032a721a721a3a273a321321021a721a3a273321021a721a3a27332a0a273a371a031))).map Grid.toRows)
private def box27686_28_gram2489_run0 : Option (Grid 12) := box27686_28_gram2489_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2489_run0_eq : (box27686_28_gram2479_right.bind (run row27686Orientation.signs 32 0x312032a721a7a273a372a3212130321032a721a7a273a3212130321032a721a721a3a273a321321032a721a721a3a273a321321021a721a3a273321021a721a3a27332a0a273a371a031)) = box27686_28_gram2489_run0 := by decide +kernel

private def box27686_28_gram2489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2489_run0.bind (run row27686Orientation.signs 5 0x312032a721a7a273a372))).map Grid.toRows)
private def box27686_28_gram2489_run32 : Option (Grid 12) := box27686_28_gram2489_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2489_run32_eq : (box27686_28_gram2489_run0.bind (run row27686Orientation.signs 5 0x312032a721a7a273a372)) = box27686_28_gram2489_run32 := by decide +kernel

private theorem box27686_28_gram2489_run : box27686_28_gram2479_right.bind (run row27686Orientation.signs 37 0x312032a721a7a273a372a3212130321032a721a7a273a3212130321032a721a721a3a273a321321032a721a721a3a273a321321021a721a3a273321021a721a3a27332a0a273a371a031) = box27686_28_gram2489_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x312032a721a7a273a372a3212130321032a721a7a273a3212130321032a721a721a3a273a321321032a721a721a3a273a321321021a721a3a273321021a721a3a27332a0a273a371a031 box27686_28_gram2489_run0_eq (box27686_28_gram2489_run32_eq)

def box27686_28_gram2489 : Tree 12 := .close 37 0x312032a721a7a273a372a3212130321032a721a7a273a3212130321032a721a721a3a273a321321032a721a721a3a273a321321021a721a3a273321021a721a3a27332a0a273a371a031
private theorem box27686_28_gram2489_checked : box27686_28_gram2489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2479_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2489_run (by decide +kernel)

def box27686_28_gram2479 : Tree 12 := .split 10 0x32a06372a03132a0a27376536372a072a3717031 1 10 (152780222060810) box27686_28_gram2480 box27686_28_gram2489
theorem box27686_28_gram2479_checked : box27686_28_gram2479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2463_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2479_run box27686_28_gram2479_left_eq box27686_28_gram2479_right_eq box27686_28_gram2480_checked box27686_28_gram2489_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
