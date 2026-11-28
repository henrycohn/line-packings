module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box09.Bounds

/-! # Gram checks for row 22007 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram2_left.bind (run row22007Orientation.signs 2 0x60727420))).map Grid.toRows)
private def box22007_9_gram3_run0 : Option (Grid 12) := box22007_9_gram3_run0Rows.map Grid.ofRows
private theorem box22007_9_gram3_run0_eq : (box22007_9_gram2_left.bind (run row22007Orientation.signs 2 0x60727420)) = box22007_9_gram3_run0 := by decide +kernel

private theorem box22007_9_gram3_run : box22007_9_gram2_left.bind (run row22007Orientation.signs 2 0x60727420) = box22007_9_gram3_run0 :=
  box22007_9_gram3_run0_eq

private def box22007_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram3_run0 0 0 1 2 (83508573126456) false).map Grid.toRows)
private def box22007_9_gram3_left : Option (Grid 12) := box22007_9_gram3_leftRows.map Grid.ofRows
private theorem box22007_9_gram3_left_eq : splitChild? row22007Orientation.signs box22007_9_gram3_run0 0 0 1 2 (83508573126456) false = box22007_9_gram3_left := by decide +kernel

private def box22007_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram3_run0 0 0 1 2 (83508573126456) true).map Grid.toRows)
private def box22007_9_gram3_right : Option (Grid 12) := box22007_9_gram3_rightRows.map Grid.ofRows
private theorem box22007_9_gram3_right_eq : splitChild? row22007Orientation.signs box22007_9_gram3_run0 0 0 1 2 (83508573126456) true = box22007_9_gram3_right := by decide +kernel

private def box22007_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram3_left.bind (run row22007Orientation.signs 23 0x40515432321042762153532150217460321021534051543253214321321042762153532150217460321021533210))).map Grid.toRows)
private def box22007_9_gram4_run0 : Option (Grid 12) := box22007_9_gram4_run0Rows.map Grid.ofRows
private theorem box22007_9_gram4_run0_eq : (box22007_9_gram3_left.bind (run row22007Orientation.signs 23 0x40515432321042762153532150217460321021534051543253214321321042762153532150217460321021533210)) = box22007_9_gram4_run0 := by decide +kernel

private theorem box22007_9_gram4_run : box22007_9_gram3_left.bind (run row22007Orientation.signs 23 0x40515432321042762153532150217460321021534051543253214321321042762153532150217460321021533210) = box22007_9_gram4_run0 :=
  box22007_9_gram4_run0_eq

private def box22007_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram4_run0 0 0 0 7 (149047275862378) false).map Grid.toRows)
private def box22007_9_gram4_left : Option (Grid 12) := box22007_9_gram4_leftRows.map Grid.ofRows
private theorem box22007_9_gram4_left_eq : splitChild? row22007Orientation.signs box22007_9_gram4_run0 0 0 0 7 (149047275862378) false = box22007_9_gram4_left := by decide +kernel

private def box22007_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram4_run0 0 0 0 7 (149047275862378) true).map Grid.toRows)
private def box22007_9_gram4_right : Option (Grid 12) := box22007_9_gram4_rightRows.map Grid.ofRows
private theorem box22007_9_gram4_right_eq : splitChild? row22007Orientation.signs box22007_9_gram4_run0 0 0 0 7 (149047275862378) true = box22007_9_gram4_right := by decide +kernel

private def box22007_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram4_left.bind (run row22007Orientation.signs 17 0x60746054506265425432325140515421746021406520541043104276407660727460))).map Grid.toRows)
private def box22007_9_gram5_run0 : Option (Grid 12) := box22007_9_gram5_run0Rows.map Grid.ofRows
private theorem box22007_9_gram5_run0_eq : (box22007_9_gram4_left.bind (run row22007Orientation.signs 17 0x60746054506265425432325140515421746021406520541043104276407660727460)) = box22007_9_gram5_run0 := by decide +kernel

private theorem box22007_9_gram5_run : box22007_9_gram4_left.bind (run row22007Orientation.signs 17 0x60746054506265425432325140515421746021406520541043104276407660727460) = box22007_9_gram5_run0 :=
  box22007_9_gram5_run0_eq

def box22007_9_gram5 : Tree 12 := .close 17 0x60746054506265425432325140515421746021406520541043104276407660727460
private theorem box22007_9_gram5_checked : box22007_9_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box22007_9_gram5_run (by decide +kernel)

private def box22007_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram4_right.bind (run row22007Orientation.signs 4 0x6520865360726540))).map Grid.toRows)
private def box22007_9_gram6_run0 : Option (Grid 12) := box22007_9_gram6_run0Rows.map Grid.ofRows
private theorem box22007_9_gram6_run0_eq : (box22007_9_gram4_right.bind (run row22007Orientation.signs 4 0x6520865360726540)) = box22007_9_gram6_run0 := by decide +kernel

private theorem box22007_9_gram6_run : box22007_9_gram4_right.bind (run row22007Orientation.signs 4 0x6520865360726540) = box22007_9_gram6_run0 :=
  box22007_9_gram6_run0_eq

private def box22007_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram6_run0 0 0 1 2 (68257064537602) false).map Grid.toRows)
private def box22007_9_gram6_left : Option (Grid 12) := box22007_9_gram6_leftRows.map Grid.ofRows
private theorem box22007_9_gram6_left_eq : splitChild? row22007Orientation.signs box22007_9_gram6_run0 0 0 1 2 (68257064537602) false = box22007_9_gram6_left := by decide +kernel

private def box22007_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram6_run0 0 0 1 2 (68257064537602) true).map Grid.toRows)
private def box22007_9_gram6_right : Option (Grid 12) := box22007_9_gram6_rightRows.map Grid.ofRows
private theorem box22007_9_gram6_right_eq : splitChild? row22007Orientation.signs box22007_9_gram6_run0 0 0 1 2 (68257064537602) true = box22007_9_gram6_right := by decide +kernel

private def box22007_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram6_left.bind (run row22007Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box22007_9_gram7_run0 : Option (Grid 12) := box22007_9_gram7_run0Rows.map Grid.ofRows
private theorem box22007_9_gram7_run0_eq : (box22007_9_gram6_left.bind (run row22007Orientation.signs 2 0x31203251)) = box22007_9_gram7_run0 := by decide +kernel

private theorem box22007_9_gram7_run : box22007_9_gram6_left.bind (run row22007Orientation.signs 2 0x31203251) = box22007_9_gram7_run0 :=
  box22007_9_gram7_run0_eq

def box22007_9_gram7 : Tree 12 := .close 2 0x31203251
private theorem box22007_9_gram7_checked : box22007_9_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_9_gram7_run (by decide +kernel)

private def box22007_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram6_right.bind (run row22007Orientation.signs 32 0x427671649043617294607460716461724051542142767164904361729460746071646172405154214276716461727460716461724051542142767460867575328571405154217321532143215021712061203210))).map Grid.toRows)
private def box22007_9_gram8_run0 : Option (Grid 12) := box22007_9_gram8_run0Rows.map Grid.ofRows
private theorem box22007_9_gram8_run0_eq : (box22007_9_gram6_right.bind (run row22007Orientation.signs 32 0x427671649043617294607460716461724051542142767164904361729460746071646172405154214276716461727460716461724051542142767460867575328571405154217321532143215021712061203210)) = box22007_9_gram8_run0 := by decide +kernel

private def box22007_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram8_run0.bind (run row22007Orientation.signs 10 0x4276716490436172946074607164617240515421))).map Grid.toRows)
private def box22007_9_gram8_run32 : Option (Grid 12) := box22007_9_gram8_run32Rows.map Grid.ofRows
private theorem box22007_9_gram8_run32_eq : (box22007_9_gram8_run0.bind (run row22007Orientation.signs 10 0x4276716490436172946074607164617240515421)) = box22007_9_gram8_run32 := by decide +kernel

private theorem box22007_9_gram8_run : box22007_9_gram6_right.bind (run row22007Orientation.signs 42 0x427671649043617294607460716461724051542142767164904361729460746071646172405154214276716461727460716461724051542142767460867575328571405154217321532143215021712061203210) = box22007_9_gram8_run32 :=
  run_from_eq row22007Orientation.signs 32 10 0x427671649043617294607460716461724051542142767164904361729460746071646172405154214276716461727460716461724051542142767460867575328571405154217321532143215021712061203210 box22007_9_gram8_run0_eq (box22007_9_gram8_run32_eq)

private def box22007_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram8_run32 0 0 0 7 (158786436919955) false).map Grid.toRows)
private def box22007_9_gram8_left : Option (Grid 12) := box22007_9_gram8_leftRows.map Grid.ofRows
private theorem box22007_9_gram8_left_eq : splitChild? row22007Orientation.signs box22007_9_gram8_run32 0 0 0 7 (158786436919955) false = box22007_9_gram8_left := by decide +kernel

private def box22007_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram8_run32 0 0 0 7 (158786436919955) true).map Grid.toRows)
private def box22007_9_gram8_right : Option (Grid 12) := box22007_9_gram8_rightRows.map Grid.ofRows
private theorem box22007_9_gram8_right_eq : splitChild? row22007Orientation.signs box22007_9_gram8_run32 0 0 0 7 (158786436919955) true = box22007_9_gram8_right := by decide +kernel

private def box22007_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram8_left.bind (run row22007Orientation.signs 6 0x406240515410421040766072))).map Grid.toRows)
private def box22007_9_gram9_run0 : Option (Grid 12) := box22007_9_gram9_run0Rows.map Grid.ofRows
private theorem box22007_9_gram9_run0_eq : (box22007_9_gram8_left.bind (run row22007Orientation.signs 6 0x406240515410421040766072)) = box22007_9_gram9_run0 := by decide +kernel

private theorem box22007_9_gram9_run : box22007_9_gram8_left.bind (run row22007Orientation.signs 6 0x406240515410421040766072) = box22007_9_gram9_run0 :=
  box22007_9_gram9_run0_eq

def box22007_9_gram9 : Tree 12 := .close 6 0x406240515410421040766072
private theorem box22007_9_gram9_checked : box22007_9_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box22007_9_gram9_run (by decide +kernel)

private def box22007_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram8_right.bind (run row22007Orientation.signs 32 0xa385a36585a4549384a26352a342a2516590a640a24095baa5b9a586a186a086a9b58675a1545421432195609460a940a64095baa5b985a6a586a0864276a9b5a0659043956094607460a940a64095baa5b9a586a086a9b5a0659043843240515421432195609460a940a6409510a5b9a586a0864276a0659043956094607460a940a6409510a586a0869143904385328032867182714051542143219460a640a0864276a674a76471649043a04286719460746065206120a287a7647164904361726072803282714051542143219460))).map Grid.toRows)
private def box22007_9_gram10_run0 : Option (Grid 12) := box22007_9_gram10_run0Rows.map Grid.ofRows
private theorem box22007_9_gram10_run0_eq : (box22007_9_gram8_right.bind (run row22007Orientation.signs 32 0xa385a36585a4549384a26352a342a2516590a640a24095baa5b9a586a186a086a9b58675a1545421432195609460a940a64095baa5b985a6a586a0864276a9b5a0659043956094607460a940a64095baa5b9a586a086a9b5a0659043843240515421432195609460a940a6409510a5b9a586a0864276a0659043956094607460a940a6409510a586a0869143904385328032867182714051542143219460a640a0864276a674a76471649043a04286719460746065206120a287a7647164904361726072803282714051542143219460)) = box22007_9_gram10_run0 := by decide +kernel

private def box22007_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram10_run0.bind (run row22007Orientation.signs 32 0xa385a36585a4549384a26352a342a2516590a640a24095baa5b9a586a186a086a9b58675a1545421432195609460a940a64095baa5b985a6a586a0864276a9b5a0659043956094607460a940a64095baa5b9a586a086a9b5a0659043843240515421432195609460a940a6409510a5b9a586a0864276a0659043956094607460a940a6409510a586a086914390438532))).map Grid.toRows)
private def box22007_9_gram10_run32 : Option (Grid 12) := box22007_9_gram10_run32Rows.map Grid.ofRows
private theorem box22007_9_gram10_run32_eq : (box22007_9_gram10_run0.bind (run row22007Orientation.signs 32 0xa385a36585a4549384a26352a342a2516590a640a24095baa5b9a586a186a086a9b58675a1545421432195609460a940a64095baa5b985a6a586a0864276a9b5a0659043956094607460a940a64095baa5b9a586a086a9b5a0659043843240515421432195609460a940a6409510a5b9a586a0864276a0659043956094607460a940a6409510a586a086914390438532)) = box22007_9_gram10_run32 := by decide +kernel

private def box22007_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram10_run32.bind (run row22007Orientation.signs 32 0xa385a36585a4549384a26352a342a2516590a640a24095baa5b9a586a186a086a9b58675a1545421432195609460a940a64095baa5b985a6a586a0864276a9b5a0659043956094607460a940a64095ba))).map Grid.toRows)
private def box22007_9_gram10_run64 : Option (Grid 12) := box22007_9_gram10_run64Rows.map Grid.ofRows
private theorem box22007_9_gram10_run64_eq : (box22007_9_gram10_run32.bind (run row22007Orientation.signs 32 0xa385a36585a4549384a26352a342a2516590a640a24095baa5b9a586a186a086a9b58675a1545421432195609460a940a64095baa5b985a6a586a0864276a9b5a0659043956094607460a940a64095ba)) = box22007_9_gram10_run64 := by decide +kernel

private def box22007_9_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram10_run64.bind (run row22007Orientation.signs 8 0xa385a36585a4549384a26352a342a251))).map Grid.toRows)
private def box22007_9_gram10_run96 : Option (Grid 12) := box22007_9_gram10_run96Rows.map Grid.ofRows
private theorem box22007_9_gram10_run96_eq : (box22007_9_gram10_run64.bind (run row22007Orientation.signs 8 0xa385a36585a4549384a26352a342a251)) = box22007_9_gram10_run96 := by decide +kernel

private theorem box22007_9_gram10_run : box22007_9_gram8_right.bind (run row22007Orientation.signs 104 0xa385a36585a4549384a26352a342a2516590a640a24095baa5b9a586a186a086a9b58675a1545421432195609460a940a64095baa5b985a6a586a0864276a9b5a0659043956094607460a940a64095baa5b9a586a086a9b5a0659043843240515421432195609460a940a6409510a5b9a586a0864276a0659043956094607460a940a6409510a586a0869143904385328032867182714051542143219460a640a0864276a674a76471649043a04286719460746065206120a287a7647164904361726072803282714051542143219460) = box22007_9_gram10_run96 :=
  run_from_eq row22007Orientation.signs 32 72 0xa385a36585a4549384a26352a342a2516590a640a24095baa5b9a586a186a086a9b58675a1545421432195609460a940a64095baa5b985a6a586a0864276a9b5a0659043956094607460a940a64095baa5b9a586a086a9b5a0659043843240515421432195609460a940a6409510a5b9a586a0864276a0659043956094607460a940a6409510a586a0869143904385328032867182714051542143219460a640a0864276a674a76471649043a04286719460746065206120a287a7647164904361726072803282714051542143219460 box22007_9_gram10_run0_eq (run_from_eq row22007Orientation.signs 32 40 0xa385a36585a4549384a26352a342a2516590a640a24095baa5b9a586a186a086a9b58675a1545421432195609460a940a64095baa5b985a6a586a0864276a9b5a0659043956094607460a940a64095baa5b9a586a086a9b5a0659043843240515421432195609460a940a6409510a5b9a586a0864276a0659043956094607460a940a6409510a586a086914390438532 box22007_9_gram10_run32_eq (run_from_eq row22007Orientation.signs 32 8 0xa385a36585a4549384a26352a342a2516590a640a24095baa5b9a586a186a086a9b58675a1545421432195609460a940a64095baa5b985a6a586a0864276a9b5a0659043956094607460a940a64095ba box22007_9_gram10_run64_eq (box22007_9_gram10_run96_eq)))

def box22007_9_gram10 : Tree 12 := .close 104 0xa385a36585a4549384a26352a342a2516590a640a24095baa5b9a586a186a086a9b58675a1545421432195609460a940a64095baa5b985a6a586a0864276a9b5a0659043956094607460a940a64095baa5b9a586a086a9b5a0659043843240515421432195609460a940a6409510a5b9a586a0864276a0659043956094607460a940a6409510a586a0869143904385328032867182714051542143219460a640a0864276a674a76471649043a04286719460746065206120a287a7647164904361726072803282714051542143219460
private theorem box22007_9_gram10_checked : box22007_9_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box22007_9_gram10_run (by decide +kernel)

def box22007_9_gram8 : Tree 12 := .split 42 0x427671649043617294607460716461724051542142767164904361729460746071646172405154214276716461727460716461724051542142767460867575328571405154217321532143215021712061203210 0 7 (158786436919955) box22007_9_gram9 box22007_9_gram10
private theorem box22007_9_gram8_checked : box22007_9_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box22007_9_gram8_run box22007_9_gram8_left_eq box22007_9_gram8_right_eq box22007_9_gram9_checked box22007_9_gram10_checked

def box22007_9_gram6 : Tree 12 := .split 4 0x6520865360726540 1 2 (68257064537602) box22007_9_gram7 box22007_9_gram8
private theorem box22007_9_gram6_checked : box22007_9_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_9_gram6_run box22007_9_gram6_left_eq box22007_9_gram6_right_eq box22007_9_gram7_checked box22007_9_gram8_checked

def box22007_9_gram4 : Tree 12 := .split 23 0x40515432321042762153532150217460321021534051543253214321321042762153532150217460321021533210 0 7 (149047275862378) box22007_9_gram5 box22007_9_gram6
private theorem box22007_9_gram4_checked : box22007_9_gram4.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box22007_9_gram4_run box22007_9_gram4_left_eq box22007_9_gram4_right_eq box22007_9_gram5_checked box22007_9_gram6_checked

private def box22007_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram3_right.bind (run row22007Orientation.signs 20 0x82315021321042767460213032104051542150212130321042767460213032105432432121303210))).map Grid.toRows)
private def box22007_9_gram11_run0 : Option (Grid 12) := box22007_9_gram11_run0Rows.map Grid.ofRows
private theorem box22007_9_gram11_run0_eq : (box22007_9_gram3_right.bind (run row22007Orientation.signs 20 0x82315021321042767460213032104051542150212130321042767460213032105432432121303210)) = box22007_9_gram11_run0 := by decide +kernel

private theorem box22007_9_gram11_run : box22007_9_gram3_right.bind (run row22007Orientation.signs 20 0x82315021321042767460213032104051542150212130321042767460213032105432432121303210) = box22007_9_gram11_run0 :=
  box22007_9_gram11_run0_eq

private def box22007_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram11_run0 0 0 0 7 (150002037177233) false).map Grid.toRows)
private def box22007_9_gram11_left : Option (Grid 12) := box22007_9_gram11_leftRows.map Grid.ofRows
private theorem box22007_9_gram11_left_eq : splitChild? row22007Orientation.signs box22007_9_gram11_run0 0 0 0 7 (150002037177233) false = box22007_9_gram11_left := by decide +kernel

private def box22007_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram11_run0 0 0 0 7 (150002037177233) true).map Grid.toRows)
private def box22007_9_gram11_right : Option (Grid 12) := box22007_9_gram11_rightRows.map Grid.ofRows
private theorem box22007_9_gram11_right_eq : splitChild? row22007Orientation.signs box22007_9_gram11_run0 0 0 0 7 (150002037177233) true = box22007_9_gram11_right := by decide +kernel

private def box22007_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram11_left.bind (run row22007Orientation.signs 3 0x421040766072))).map Grid.toRows)
private def box22007_9_gram12_run0 : Option (Grid 12) := box22007_9_gram12_run0Rows.map Grid.ofRows
private theorem box22007_9_gram12_run0_eq : (box22007_9_gram11_left.bind (run row22007Orientation.signs 3 0x421040766072)) = box22007_9_gram12_run0 := by decide +kernel

private theorem box22007_9_gram12_run : box22007_9_gram11_left.bind (run row22007Orientation.signs 3 0x421040766072) = box22007_9_gram12_run0 :=
  box22007_9_gram12_run0_eq

def box22007_9_gram12 : Tree 12 := .close 3 0x421040766072
private theorem box22007_9_gram12_checked : box22007_9_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box22007_9_gram12_run (by decide +kernel)

private def box22007_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram11_right.bind (run row22007Orientation.signs 32 0xa086a640a086904340515421a640a08642767460a640a086405154214321a640a08680328671716461424276827194607460405154214276a674a764a042813282717460a2874276a7648132827140515421746042606120867263726172607281328271405154217120))).map Grid.toRows)
private def box22007_9_gram13_run0 : Option (Grid 12) := box22007_9_gram13_run0Rows.map Grid.ofRows
private theorem box22007_9_gram13_run0_eq : (box22007_9_gram11_right.bind (run row22007Orientation.signs 32 0xa086a640a086904340515421a640a08642767460a640a086405154214321a640a08680328671716461424276827194607460405154214276a674a764a042813282717460a2874276a7648132827140515421746042606120867263726172607281328271405154217120)) = box22007_9_gram13_run0 := by decide +kernel

private def box22007_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram13_run0.bind (run row22007Orientation.signs 21 0xa086a640a086904340515421a640a08642767460a640a086405154214321a640a0868032867171646142))).map Grid.toRows)
private def box22007_9_gram13_run32 : Option (Grid 12) := box22007_9_gram13_run32Rows.map Grid.ofRows
private theorem box22007_9_gram13_run32_eq : (box22007_9_gram13_run0.bind (run row22007Orientation.signs 21 0xa086a640a086904340515421a640a08642767460a640a086405154214321a640a0868032867171646142)) = box22007_9_gram13_run32 := by decide +kernel

private theorem box22007_9_gram13_run : box22007_9_gram11_right.bind (run row22007Orientation.signs 53 0xa086a640a086904340515421a640a08642767460a640a086405154214321a640a08680328671716461424276827194607460405154214276a674a764a042813282717460a2874276a7648132827140515421746042606120867263726172607281328271405154217120) = box22007_9_gram13_run32 :=
  run_from_eq row22007Orientation.signs 32 21 0xa086a640a086904340515421a640a08642767460a640a086405154214321a640a08680328671716461424276827194607460405154214276a674a764a042813282717460a2874276a7648132827140515421746042606120867263726172607281328271405154217120 box22007_9_gram13_run0_eq (box22007_9_gram13_run32_eq)

private def box22007_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram13_run32 0 0 1 2 (93633564978275) false).map Grid.toRows)
private def box22007_9_gram13_left : Option (Grid 12) := box22007_9_gram13_leftRows.map Grid.ofRows
private theorem box22007_9_gram13_left_eq : splitChild? row22007Orientation.signs box22007_9_gram13_run32 0 0 1 2 (93633564978275) false = box22007_9_gram13_left := by decide +kernel

private def box22007_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram13_run32 0 0 1 2 (93633564978275) true).map Grid.toRows)
private def box22007_9_gram13_right : Option (Grid 12) := box22007_9_gram13_rightRows.map Grid.ofRows
private theorem box22007_9_gram13_right_eq : splitChild? row22007Orientation.signs box22007_9_gram13_run32 0 0 1 2 (93633564978275) true = box22007_9_gram13_right := by decide +kernel

private def box22007_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram13_left.bind (run row22007Orientation.signs 32 0x206565935062659095baa5b9a586a9b5957390438532867185718271432197604260a940a640a540654095baa5b9a586a0867164957390436172614285328132803286718271405154214321976094604260a940a640654065209510a086867571649143904365726372853275328132803282714051654185318231542173215321432150219460a640712061203210))).map Grid.toRows)
private def box22007_9_gram14_run0 : Option (Grid 12) := box22007_9_gram14_run0Rows.map Grid.ofRows
private theorem box22007_9_gram14_run0_eq : (box22007_9_gram13_left.bind (run row22007Orientation.signs 32 0x206565935062659095baa5b9a586a9b5957390438532867185718271432197604260a940a640a540654095baa5b9a586a0867164957390436172614285328132803286718271405154214321976094604260a940a640654065209510a086867571649143904365726372853275328132803282714051654185318231542173215321432150219460a640712061203210)) = box22007_9_gram14_run0 := by decide +kernel

private def box22007_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram14_run0.bind (run row22007Orientation.signs 32 0x206565935062659095baa5b9a586a9b5957390438532867185718271432197604260a940a640a540654095baa5b9a586a086716495739043617261428532813280328671827140515421432197609460))).map Grid.toRows)
private def box22007_9_gram14_run32 : Option (Grid 12) := box22007_9_gram14_run32Rows.map Grid.ofRows
private theorem box22007_9_gram14_run32_eq : (box22007_9_gram14_run0.bind (run row22007Orientation.signs 32 0x206565935062659095baa5b9a586a9b5957390438532867185718271432197604260a940a640a540654095baa5b9a586a086716495739043617261428532813280328671827140515421432197609460)) = box22007_9_gram14_run32 := by decide +kernel

private def box22007_9_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram14_run32.bind (run row22007Orientation.signs 8 0x206565935062659095baa5b9a586a9b5))).map Grid.toRows)
private def box22007_9_gram14_run64 : Option (Grid 12) := box22007_9_gram14_run64Rows.map Grid.ofRows
private theorem box22007_9_gram14_run64_eq : (box22007_9_gram14_run32.bind (run row22007Orientation.signs 8 0x206565935062659095baa5b9a586a9b5)) = box22007_9_gram14_run64 := by decide +kernel

private theorem box22007_9_gram14_run : box22007_9_gram13_left.bind (run row22007Orientation.signs 72 0x206565935062659095baa5b9a586a9b5957390438532867185718271432197604260a940a640a540654095baa5b9a586a0867164957390436172614285328132803286718271405154214321976094604260a940a640654065209510a086867571649143904365726372853275328132803282714051654185318231542173215321432150219460a640712061203210) = box22007_9_gram14_run64 :=
  run_from_eq row22007Orientation.signs 32 40 0x206565935062659095baa5b9a586a9b5957390438532867185718271432197604260a940a640a540654095baa5b9a586a0867164957390436172614285328132803286718271405154214321976094604260a940a640654065209510a086867571649143904365726372853275328132803282714051654185318231542173215321432150219460a640712061203210 box22007_9_gram14_run0_eq (run_from_eq row22007Orientation.signs 32 8 0x206565935062659095baa5b9a586a9b5957390438532867185718271432197604260a940a640a540654095baa5b9a586a086716495739043617261428532813280328671827140515421432197609460 box22007_9_gram14_run32_eq (box22007_9_gram14_run64_eq))

def box22007_9_gram14 : Tree 12 := .close 72 0x206565935062659095baa5b9a586a9b5957390438532867185718271432197604260a940a640a540654095baa5b9a586a0867164957390436172614285328132803286718271405154214321976094604260a940a640654065209510a086867571649143904365726372853275328132803282714051654185318231542173215321432150219460a640712061203210
private theorem box22007_9_gram14_checked : box22007_9_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box22007_9_gram14_run (by decide +kernel)

private def box22007_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram13_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5867595738532753282718531732153219760a560a940a64065402130652071203210a0867385867570648073904365728532753265328132827140516541853182315421732153214321502194602130632071203210))).map Grid.toRows)
private def box22007_9_gram15_run0 : Option (Grid 12) := box22007_9_gram15_run0Rows.map Grid.ofRows
private theorem box22007_9_gram15_run0_eq : (box22007_9_gram13_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5867595738532753282718531732153219760a560a940a64065402130652071203210a0867385867570648073904365728532753265328132827140516541853182315421732153214321502194602130632071203210)) = box22007_9_gram15_run0 := by decide +kernel

private def box22007_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram15_run0.bind (run row22007Orientation.signs 14 0xa5b9a586a9b5867595738532753282718531732153219760a560a940))).map Grid.toRows)
private def box22007_9_gram15_run32 : Option (Grid 12) := box22007_9_gram15_run32Rows.map Grid.ofRows
private theorem box22007_9_gram15_run32_eq : (box22007_9_gram15_run0.bind (run row22007Orientation.signs 14 0xa5b9a586a9b5867595738532753282718531732153219760a560a940)) = box22007_9_gram15_run32 := by decide +kernel

private theorem box22007_9_gram15_run : box22007_9_gram13_right.bind (run row22007Orientation.signs 46 0xa5b9a586a9b5867595738532753282718531732153219760a560a940a64065402130652071203210a0867385867570648073904365728532753265328132827140516541853182315421732153214321502194602130632071203210) = box22007_9_gram15_run32 :=
  run_from_eq row22007Orientation.signs 32 14 0xa5b9a586a9b5867595738532753282718531732153219760a560a940a64065402130652071203210a0867385867570648073904365728532753265328132827140516541853182315421732153214321502194602130632071203210 box22007_9_gram15_run0_eq (box22007_9_gram15_run32_eq)

def box22007_9_gram15 : Tree 12 := .close 46 0xa5b9a586a9b5867595738532753282718531732153219760a560a940a64065402130652071203210a0867385867570648073904365728532753265328132827140516541853182315421732153214321502194602130632071203210
private theorem box22007_9_gram15_checked : box22007_9_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box22007_9_gram15_run (by decide +kernel)

def box22007_9_gram13 : Tree 12 := .split 53 0xa086a640a086904340515421a640a08642767460a640a086405154214321a640a08680328671716461424276827194607460405154214276a674a764a042813282717460a2874276a7648132827140515421746042606120867263726172607281328271405154217120 1 2 (93633564978275) box22007_9_gram14 box22007_9_gram15
private theorem box22007_9_gram13_checked : box22007_9_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box22007_9_gram13_run box22007_9_gram13_left_eq box22007_9_gram13_right_eq box22007_9_gram14_checked box22007_9_gram15_checked

def box22007_9_gram11 : Tree 12 := .split 20 0x82315021321042767460213032104051542150212130321042767460213032105432432121303210 0 7 (150002037177233) box22007_9_gram12 box22007_9_gram13
private theorem box22007_9_gram11_checked : box22007_9_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box22007_9_gram11_run box22007_9_gram11_left_eq box22007_9_gram11_right_eq box22007_9_gram12_checked box22007_9_gram13_checked

def box22007_9_gram3 : Tree 12 := .split 2 0x60727420 1 2 (83508573126456) box22007_9_gram4 box22007_9_gram11
theorem box22007_9_gram3_checked : box22007_9_gram3.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box22007_9_gram3_run box22007_9_gram3_left_eq box22007_9_gram3_right_eq box22007_9_gram4_checked box22007_9_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
