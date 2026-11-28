module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram530_right.bind (run row36647Orientation.signs 2 0x6194a964))).map Grid.toRows)
private def box36647_8_gram554_run0 : Option (Grid 11) := box36647_8_gram554_run0Rows.map Grid.ofRows
private theorem box36647_8_gram554_run0_eq : (box36647_8_gram530_right.bind (run row36647Orientation.signs 2 0x6194a964)) = box36647_8_gram554_run0 := by decide +kernel

private theorem box36647_8_gram554_run : box36647_8_gram530_right.bind (run row36647Orientation.signs 2 0x6194a964) = box36647_8_gram554_run0 :=
  box36647_8_gram554_run0_eq

private def box36647_8_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram554_run0 0 0 5 6 (46612339976207) false).map Grid.toRows)
private def box36647_8_gram554_left : Option (Grid 11) := box36647_8_gram554_leftRows.map Grid.ofRows
private theorem box36647_8_gram554_left_eq : splitChild? row36647Orientation.signs box36647_8_gram554_run0 0 0 5 6 (46612339976207) false = box36647_8_gram554_left := by decide +kernel

private def box36647_8_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram554_run0 0 0 5 6 (46612339976207) true).map Grid.toRows)
private def box36647_8_gram554_right : Option (Grid 11) := box36647_8_gram554_rightRows.map Grid.ofRows
private theorem box36647_8_gram554_right_eq : splitChild? row36647Orientation.signs box36647_8_gram554_run0 0 0 5 6 (46612339976207) true = box36647_8_gram554_right := by decide +kernel

private def box36647_8_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram554_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265))).map Grid.toRows)
private def box36647_8_gram555_run0 : Option (Grid 11) := box36647_8_gram555_run0Rows.map Grid.ofRows
private theorem box36647_8_gram555_run0_eq : (box36647_8_gram554_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265)) = box36647_8_gram555_run0 := by decide +kernel

private theorem box36647_8_gram555_run : box36647_8_gram554_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265) = box36647_8_gram555_run0 :=
  box36647_8_gram555_run0_eq

private def box36647_8_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram555_run0 0 0 4 5 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram555_left : Option (Grid 11) := box36647_8_gram555_leftRows.map Grid.ofRows
private theorem box36647_8_gram555_left_eq : splitChild? row36647Orientation.signs box36647_8_gram555_run0 0 0 4 5 (172840822932959) false = box36647_8_gram555_left := by decide +kernel

private def box36647_8_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram555_run0 0 0 4 5 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram555_right : Option (Grid 11) := box36647_8_gram555_rightRows.map Grid.ofRows
private theorem box36647_8_gram555_right_eq : splitChild? row36647Orientation.signs box36647_8_gram555_run0 0 0 4 5 (172840822932959) true = box36647_8_gram555_right := by decide +kernel

private def box36647_8_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram555_left.bind (run row36647Orientation.signs 4 0x61949164615465a2))).map Grid.toRows)
private def box36647_8_gram556_run0 : Option (Grid 11) := box36647_8_gram556_run0Rows.map Grid.ofRows
private theorem box36647_8_gram556_run0_eq : (box36647_8_gram555_left.bind (run row36647Orientation.signs 4 0x61949164615465a2)) = box36647_8_gram556_run0 := by decide +kernel

private theorem box36647_8_gram556_run : box36647_8_gram555_left.bind (run row36647Orientation.signs 4 0x61949164615465a2) = box36647_8_gram556_run0 :=
  box36647_8_gram556_run0_eq

def box36647_8_gram556 : Tree 11 := .close 4 0x61949164615465a2
private theorem box36647_8_gram556_checked : box36647_8_gram556.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram555_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram556_run (by decide +kernel)

private def box36647_8_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram555_right.bind (run row36647Orientation.signs 7 0x5164645161a4619491a465a2a451))).map Grid.toRows)
private def box36647_8_gram557_run0 : Option (Grid 11) := box36647_8_gram557_run0Rows.map Grid.ofRows
private theorem box36647_8_gram557_run0_eq : (box36647_8_gram555_right.bind (run row36647Orientation.signs 7 0x5164645161a4619491a465a2a451)) = box36647_8_gram557_run0 := by decide +kernel

private theorem box36647_8_gram557_run : box36647_8_gram555_right.bind (run row36647Orientation.signs 7 0x5164645161a4619491a465a2a451) = box36647_8_gram557_run0 :=
  box36647_8_gram557_run0_eq

def box36647_8_gram557 : Tree 11 := .close 7 0x5164645161a4619491a465a2a451
private theorem box36647_8_gram557_checked : box36647_8_gram557.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram555_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram557_run (by decide +kernel)

def box36647_8_gram555 : Tree 11 := .split 4 0xa26565a261a5a265 4 5 (172840822932959) box36647_8_gram556 box36647_8_gram557
private theorem box36647_8_gram555_checked : box36647_8_gram555.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram554_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram555_run box36647_8_gram555_left_eq box36647_8_gram555_right_eq box36647_8_gram556_checked box36647_8_gram557_checked

private def box36647_8_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram554_right.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_8_gram558_run0 : Option (Grid 11) := box36647_8_gram558_run0Rows.map Grid.ofRows
private theorem box36647_8_gram558_run0_eq : (box36647_8_gram554_right.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_8_gram558_run0 := by decide +kernel

private theorem box36647_8_gram558_run : box36647_8_gram554_right.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_8_gram558_run0 :=
  box36647_8_gram558_run0_eq

private def box36647_8_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram558_run0 0 0 4 5 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram558_left : Option (Grid 11) := box36647_8_gram558_leftRows.map Grid.ofRows
private theorem box36647_8_gram558_left_eq : splitChild? row36647Orientation.signs box36647_8_gram558_run0 0 0 4 5 (172840822932959) false = box36647_8_gram558_left := by decide +kernel

private def box36647_8_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram558_run0 0 0 4 5 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram558_right : Option (Grid 11) := box36647_8_gram558_rightRows.map Grid.ofRows
private theorem box36647_8_gram558_right_eq : splitChild? row36647Orientation.signs box36647_8_gram558_run0 0 0 4 5 (172840822932959) true = box36647_8_gram558_right := by decide +kernel

private def box36647_8_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram558_left.bind (run row36647Orientation.signs 8 0x619471546152a96191a42154a961425121a676946194615221a691a4619491547451))).map Grid.toRows)
private def box36647_8_gram559_run0 : Option (Grid 11) := box36647_8_gram559_run0Rows.map Grid.ofRows
private theorem box36647_8_gram559_run0_eq : (box36647_8_gram558_left.bind (run row36647Orientation.signs 8 0x619471546152a96191a42154a961425121a676946194615221a691a4619491547451)) = box36647_8_gram559_run0 := by decide +kernel

private def box36647_8_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram559_run0.bind (run row36647Orientation.signs 8 0x619471546152a96191a42154a961425121a6))).map Grid.toRows)
private def box36647_8_gram559_run8 : Option (Grid 11) := box36647_8_gram559_run8Rows.map Grid.ofRows
private theorem box36647_8_gram559_run8_eq : (box36647_8_gram559_run0.bind (run row36647Orientation.signs 8 0x619471546152a96191a42154a961425121a6)) = box36647_8_gram559_run8 := by decide +kernel

private def box36647_8_gram559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram559_run8.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_8_gram559_run16 : Option (Grid 11) := box36647_8_gram559_run16Rows.map Grid.ofRows
private theorem box36647_8_gram559_run16_eq : (box36647_8_gram559_run8.bind (run row36647Orientation.signs 1 0x6194)) = box36647_8_gram559_run16 := by decide +kernel

private theorem box36647_8_gram559_run : box36647_8_gram558_left.bind (run row36647Orientation.signs 17 0x619471546152a96191a42154a961425121a676946194615221a691a4619491547451) = box36647_8_gram559_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x619471546152a96191a42154a961425121a676946194615221a691a4619491547451 box36647_8_gram559_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x619471546152a96191a42154a961425121a6 box36647_8_gram559_run8_eq (box36647_8_gram559_run16_eq))

private def box36647_8_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram559_run16 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram559_left : Option (Grid 11) := box36647_8_gram559_leftRows.map Grid.ofRows
private theorem box36647_8_gram559_left_eq : splitChild? row36647Orientation.signs box36647_8_gram559_run16 0 0 4 6 (-122349429750259) false = box36647_8_gram559_left := by decide +kernel

private def box36647_8_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram559_run16 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram559_right : Option (Grid 11) := box36647_8_gram559_rightRows.map Grid.ofRows
private theorem box36647_8_gram559_right_eq : splitChild? row36647Orientation.signs box36647_8_gram559_run16 0 0 4 6 (-122349429750259) true = box36647_8_gram559_right := by decide +kernel

private def box36647_8_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram559_left.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a9614251405165413120321021a64296716592a491a461a47691a961a4614251312021a692766184916481a9619498649164))).map Grid.toRows)
private def box36647_8_gram560_run0 : Option (Grid 11) := box36647_8_gram560_run0Rows.map Grid.ofRows
private theorem box36647_8_gram560_run0_eq : (box36647_8_gram559_left.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a9614251405165413120321021a64296716592a491a461a47691a961a4614251312021a692766184916481a9619498649164)) = box36647_8_gram560_run0 := by decide +kernel

private def box36647_8_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram560_run0.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a9614251405165413120321021a64296716592a491a461a47691a961a46142513120))).map Grid.toRows)
private def box36647_8_gram560_run8 : Option (Grid 11) := box36647_8_gram560_run8Rows.map Grid.ofRows
private theorem box36647_8_gram560_run8_eq : (box36647_8_gram560_run0.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a9614251405165413120321021a64296716592a491a461a47691a961a46142513120)) = box36647_8_gram560_run8 := by decide +kernel

private def box36647_8_gram560_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram560_run8.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a9614251405165413120321021a642967165))).map Grid.toRows)
private def box36647_8_gram560_run16 : Option (Grid 11) := box36647_8_gram560_run16Rows.map Grid.ofRows
private theorem box36647_8_gram560_run16_eq : (box36647_8_gram560_run8.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a9614251405165413120321021a642967165)) = box36647_8_gram560_run16 := by decide +kernel

private def box36647_8_gram560_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram560_run16.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a961))).map Grid.toRows)
private def box36647_8_gram560_run24 : Option (Grid 11) := box36647_8_gram560_run24Rows.map Grid.ofRows
private theorem box36647_8_gram560_run24_eq : (box36647_8_gram560_run16.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a961)) = box36647_8_gram560_run24 := by decide +kernel

private def box36647_8_gram560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram560_run24.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a2657165))).map Grid.toRows)
private def box36647_8_gram560_run32 : Option (Grid 11) := box36647_8_gram560_run32Rows.map Grid.ofRows
private theorem box36647_8_gram560_run32_eq : (box36647_8_gram560_run24.bind (run row36647Orientation.signs 8 0x403143214021312032103297319742962196927672a5a2657165)) = box36647_8_gram560_run32 := by decide +kernel

private def box36647_8_gram560_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram560_run32.bind (run row36647Orientation.signs 5 0x40314321402131203210))).map Grid.toRows)
private def box36647_8_gram560_run40 : Option (Grid 11) := box36647_8_gram560_run40Rows.map Grid.ofRows
private theorem box36647_8_gram560_run40_eq : (box36647_8_gram560_run32.bind (run row36647Orientation.signs 5 0x40314321402131203210)) = box36647_8_gram560_run40 := by decide +kernel

private theorem box36647_8_gram560_run : box36647_8_gram559_left.bind (run row36647Orientation.signs 45 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a9614251405165413120321021a64296716592a491a461a47691a961a4614251312021a692766184916481a9619498649164) = box36647_8_gram560_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a9614251405165413120321021a64296716592a491a461a47691a961a4614251312021a692766184916481a9619498649164 box36647_8_gram560_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a9614251405165413120321021a64296716592a491a461a47691a961a46142513120 box36647_8_gram560_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a9614251405165413120321021a642967165 box36647_8_gram560_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a961 box36647_8_gram560_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x403143214021312032103297319742962196927672a5a2657165 box36647_8_gram560_run32_eq (box36647_8_gram560_run40_eq)))))

def box36647_8_gram560 : Tree 11 := .close 45 0x403143214021312032103297319742962196927672a5a2657165a26492646152654293a1a7917691a9614251405165413120321021a64296716592a491a461a47691a961a4614251312021a692766184916481a9619498649164
private theorem box36647_8_gram560_checked : box36647_8_gram560.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram559_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram560_run (by decide +kernel)

private def box36647_8_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram559_right.bind (run row36647Orientation.signs 4 0xa164a46261526541))).map Grid.toRows)
private def box36647_8_gram561_run0 : Option (Grid 11) := box36647_8_gram561_run0Rows.map Grid.ofRows
private theorem box36647_8_gram561_run0_eq : (box36647_8_gram559_right.bind (run row36647Orientation.signs 4 0xa164a46261526541)) = box36647_8_gram561_run0 := by decide +kernel

private theorem box36647_8_gram561_run : box36647_8_gram559_right.bind (run row36647Orientation.signs 4 0xa164a46261526541) = box36647_8_gram561_run0 :=
  box36647_8_gram561_run0_eq

def box36647_8_gram561 : Tree 11 := .close 4 0xa164a46261526541
private theorem box36647_8_gram561_checked : box36647_8_gram561.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram559_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram561_run (by decide +kernel)

def box36647_8_gram559 : Tree 11 := .split 17 0x619471546152a96191a42154a961425121a676946194615221a691a4619491547451 4 6 (-122349429750259) box36647_8_gram560 box36647_8_gram561
private theorem box36647_8_gram559_checked : box36647_8_gram559.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram558_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram559_run box36647_8_gram559_left_eq box36647_8_gram559_right_eq box36647_8_gram560_checked box36647_8_gram561_checked

private def box36647_8_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram558_right.bind (run row36647Orientation.signs 8 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a4613120321021a6716591a461a461527691a961a461312021a661a46194715461527451425121a9927691a47694a9647154a4517451))).map Grid.toRows)
private def box36647_8_gram562_run0 : Option (Grid 11) := box36647_8_gram562_run0Rows.map Grid.ofRows
private theorem box36647_8_gram562_run0_eq : (box36647_8_gram558_right.bind (run row36647Orientation.signs 8 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a4613120321021a6716591a461a461527691a961a461312021a661a46194715461527451425121a9927691a47694a9647154a4517451)) = box36647_8_gram562_run0 := by decide +kernel

private def box36647_8_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram562_run0.bind (run row36647Orientation.signs 8 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a4613120321021a6716591a461a461527691a961a461312021a661a461947154615274514251))).map Grid.toRows)
private def box36647_8_gram562_run8 : Option (Grid 11) := box36647_8_gram562_run8Rows.map Grid.ofRows
private theorem box36647_8_gram562_run8_eq : (box36647_8_gram562_run0.bind (run row36647Orientation.signs 8 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a4613120321021a6716591a461a461527691a961a461312021a661a461947154615274514251)) = box36647_8_gram562_run8 := by decide +kernel

private def box36647_8_gram562_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram562_run8.bind (run row36647Orientation.signs 8 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a4613120321021a6716591a461a461527691a961a461))).map Grid.toRows)
private def box36647_8_gram562_run16 : Option (Grid 11) := box36647_8_gram562_run16Rows.map Grid.ofRows
private theorem box36647_8_gram562_run16_eq : (box36647_8_gram562_run8.bind (run row36647Orientation.signs 8 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a4613120321021a6716591a461a461527691a961a461)) = box36647_8_gram562_run16 := by decide +kernel

private def box36647_8_gram562_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram562_run16.bind (run row36647Orientation.signs 8 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a46131203210))).map Grid.toRows)
private def box36647_8_gram562_run24 : Option (Grid 11) := box36647_8_gram562_run24Rows.map Grid.ofRows
private theorem box36647_8_gram562_run24_eq : (box36647_8_gram562_run16.bind (run row36647Orientation.signs 8 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a46131203210)) = box36647_8_gram562_run24 := by decide +kernel

private def box36647_8_gram562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram562_run24.bind (run row36647Orientation.signs 8 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a4859482546372))).map Grid.toRows)
private def box36647_8_gram562_run32 : Option (Grid 11) := box36647_8_gram562_run32Rows.map Grid.ofRows
private theorem box36647_8_gram562_run32_eq : (box36647_8_gram562_run24.bind (run row36647Orientation.signs 8 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a4859482546372)) = box36647_8_gram562_run32 := by decide +kernel

private def box36647_8_gram562_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram562_run32.bind (run row36647Orientation.signs 8 0x7632769163919361321063a8317686758765716587327691a391321063a83197))).map Grid.toRows)
private def box36647_8_gram562_run40 : Option (Grid 11) := box36647_8_gram562_run40Rows.map Grid.ofRows
private theorem box36647_8_gram562_run40_eq : (box36647_8_gram562_run32.bind (run row36647Orientation.signs 8 0x7632769163919361321063a8317686758765716587327691a391321063a83197)) = box36647_8_gram562_run40 := by decide +kernel

private def box36647_8_gram562_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram562_run40.bind (run row36647Orientation.signs 8 0x7632769163919361321063a831768675))).map Grid.toRows)
private def box36647_8_gram562_run48 : Option (Grid 11) := box36647_8_gram562_run48Rows.map Grid.ofRows
private theorem box36647_8_gram562_run48_eq : (box36647_8_gram562_run40.bind (run row36647Orientation.signs 8 0x7632769163919361321063a831768675)) = box36647_8_gram562_run48 := by decide +kernel

private theorem box36647_8_gram562_run : box36647_8_gram558_right.bind (run row36647Orientation.signs 56 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a4613120321021a6716591a461a461527691a961a461312021a661a46194715461527451425121a9927691a47694a9647154a4517451) = box36647_8_gram562_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a4613120321021a6716591a461a461527691a961a461312021a661a46194715461527451425121a9927691a47694a9647154a4517451 box36647_8_gram562_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a4613120321021a6716591a461a461527691a961a461312021a661a461947154615274514251 box36647_8_gram562_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a4613120321021a6716591a461a461527691a961a461 box36647_8_gram562_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a46131203210 box36647_8_gram562_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a4859482546372 box36647_8_gram562_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x7632769163919361321063a8317686758765716587327691a391321063a83197 box36647_8_gram562_run40_eq (box36647_8_gram562_run48_eq))))))

def box36647_8_gram562 : Tree 11 := .close 56 0x7632769163919361321063a8317686758765716587327691a391321063a8319782a6716586a491a461a485948254637293a17691a391a9619561a4613120321021a6716591a461a461527691a961a461312021a661a46194715461527451425121a9927691a47694a9647154a4517451
private theorem box36647_8_gram562_checked : box36647_8_gram562.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram558_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram562_run (by decide +kernel)

def box36647_8_gram558 : Tree 11 := .split 2 0x42a6a265 4 5 (172840822932959) box36647_8_gram559 box36647_8_gram562
private theorem box36647_8_gram558_checked : box36647_8_gram558.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram554_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram558_run box36647_8_gram558_left_eq box36647_8_gram558_right_eq box36647_8_gram559_checked box36647_8_gram562_checked

def box36647_8_gram554 : Tree 11 := .split 2 0x6194a964 5 6 (46612339976207) box36647_8_gram555 box36647_8_gram558
theorem box36647_8_gram554_checked : box36647_8_gram554.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram530_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram554_run box36647_8_gram554_left_eq box36647_8_gram554_right_eq box36647_8_gram555_checked box36647_8_gram558_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
