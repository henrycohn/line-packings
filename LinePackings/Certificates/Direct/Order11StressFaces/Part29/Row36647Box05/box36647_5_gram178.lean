module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_5_gram178_run : box36647_5_gram130_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram130_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram130_right

private def box36647_5_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram130_right 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram178_left : Option (Grid 11) := box36647_5_gram178_leftRows.map Grid.ofRows
private theorem box36647_5_gram178_left_eq : splitChild? row36647Orientation.signs box36647_5_gram130_right 0 0 4 6 (-171261116067001) false = box36647_5_gram178_left := by decide +kernel

private def box36647_5_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram130_right 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram178_right : Option (Grid 11) := box36647_5_gram178_rightRows.map Grid.ofRows
private theorem box36647_5_gram178_right_eq : splitChild? row36647Orientation.signs box36647_5_gram130_right 0 0 4 6 (-171261116067001) true = box36647_5_gram178_right := by decide +kernel

private def box36647_5_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram178_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694))).map Grid.toRows)
private def box36647_5_gram179_run0 : Option (Grid 11) := box36647_5_gram179_run0Rows.map Grid.ofRows
private theorem box36647_5_gram179_run0_eq : (box36647_5_gram178_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694)) = box36647_5_gram179_run0 := by decide +kernel

private theorem box36647_5_gram179_run : box36647_5_gram178_left.bind (run row36647Orientation.signs 4 0xa9649864a4968694) = box36647_5_gram179_run0 :=
  box36647_5_gram179_run0_eq

private def box36647_5_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram179_run0 0 0 5 6 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram179_left : Option (Grid 11) := box36647_5_gram179_leftRows.map Grid.ofRows
private theorem box36647_5_gram179_left_eq : splitChild? row36647Orientation.signs box36647_5_gram179_run0 0 0 5 6 (171261116067000) false = box36647_5_gram179_left := by decide +kernel

private def box36647_5_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram179_run0 0 0 5 6 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram179_right : Option (Grid 11) := box36647_5_gram179_rightRows.map Grid.ofRows
private theorem box36647_5_gram179_right_eq : splitChild? row36647Orientation.signs box36647_5_gram179_run0 0 0 5 6 (171261116067000) true = box36647_5_gram179_right := by decide +kernel

private def box36647_5_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram179_left.bind (run row36647Orientation.signs 4 0x615282a621a5a265))).map Grid.toRows)
private def box36647_5_gram180_run0 : Option (Grid 11) := box36647_5_gram180_run0Rows.map Grid.ofRows
private theorem box36647_5_gram180_run0_eq : (box36647_5_gram179_left.bind (run row36647Orientation.signs 4 0x615282a621a5a265)) = box36647_5_gram180_run0 := by decide +kernel

private theorem box36647_5_gram180_run : box36647_5_gram179_left.bind (run row36647Orientation.signs 4 0x615282a621a5a265) = box36647_5_gram180_run0 :=
  box36647_5_gram180_run0_eq

private def box36647_5_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram180_run0 0 0 4 5 (30814170640721) false).map Grid.toRows)
private def box36647_5_gram180_left : Option (Grid 11) := box36647_5_gram180_leftRows.map Grid.ofRows
private theorem box36647_5_gram180_left_eq : splitChild? row36647Orientation.signs box36647_5_gram180_run0 0 0 4 5 (30814170640721) false = box36647_5_gram180_left := by decide +kernel

private def box36647_5_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram180_run0 0 0 4 5 (30814170640721) true).map Grid.toRows)
private def box36647_5_gram180_right : Option (Grid 11) := box36647_5_gram180_rightRows.map Grid.ofRows
private theorem box36647_5_gram180_right_eq : splitChild? row36647Orientation.signs box36647_5_gram180_run0 0 0 4 5 (30814170640721) true = box36647_5_gram180_right := by decide +kernel

private def box36647_5_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram180_left.bind (run row36647Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36647_5_gram181_run0 : Option (Grid 11) := box36647_5_gram181_run0Rows.map Grid.ofRows
private theorem box36647_5_gram181_run0_eq : (box36647_5_gram180_left.bind (run row36647Orientation.signs 1 0x4051)) = box36647_5_gram181_run0 := by decide +kernel

private theorem box36647_5_gram181_run : box36647_5_gram180_left.bind (run row36647Orientation.signs 1 0x4051) = box36647_5_gram181_run0 :=
  box36647_5_gram181_run0_eq

private def box36647_5_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram181_run0 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram181_left : Option (Grid 11) := box36647_5_gram181_leftRows.map Grid.ofRows
private theorem box36647_5_gram181_left_eq : splitChild? row36647Orientation.signs box36647_5_gram181_run0 0 0 4 6 (-184029020196663) false = box36647_5_gram181_left := by decide +kernel

private def box36647_5_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram181_run0 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram181_right : Option (Grid 11) := box36647_5_gram181_rightRows.map Grid.ofRows
private theorem box36647_5_gram181_right_eq : splitChild? row36647Orientation.signs box36647_5_gram181_run0 0 0 4 6 (-184029020196663) true = box36647_5_gram181_right := by decide +kernel

private def box36647_5_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram181_left.bind (run row36647Orientation.signs 4 0x92a642a6a4968694))).map Grid.toRows)
private def box36647_5_gram182_run0 : Option (Grid 11) := box36647_5_gram182_run0Rows.map Grid.ofRows
private theorem box36647_5_gram182_run0_eq : (box36647_5_gram181_left.bind (run row36647Orientation.signs 4 0x92a642a6a4968694)) = box36647_5_gram182_run0 := by decide +kernel

private theorem box36647_5_gram182_run : box36647_5_gram181_left.bind (run row36647Orientation.signs 4 0x92a642a6a4968694) = box36647_5_gram182_run0 :=
  box36647_5_gram182_run0_eq

private def box36647_5_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram182_run0 0 0 5 6 (158493211937338) false).map Grid.toRows)
private def box36647_5_gram182_left : Option (Grid 11) := box36647_5_gram182_leftRows.map Grid.ofRows
private theorem box36647_5_gram182_left_eq : splitChild? row36647Orientation.signs box36647_5_gram182_run0 0 0 5 6 (158493211937338) false = box36647_5_gram182_left := by decide +kernel

private def box36647_5_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram182_run0 0 0 5 6 (158493211937338) true).map Grid.toRows)
private def box36647_5_gram182_right : Option (Grid 11) := box36647_5_gram182_rightRows.map Grid.ofRows
private theorem box36647_5_gram182_right_eq : splitChild? row36647Orientation.signs box36647_5_gram182_run0 0 0 5 6 (158493211937338) true = box36647_5_gram182_right := by decide +kernel

private def box36647_5_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram182_left.bind (run row36647Orientation.signs 8 0x40a8a065a084608460525042408180418120821082a9985486548054a961506140518041502185a681a686542154615285a6216586a46194915421a5a465a26542659564))).map Grid.toRows)
private def box36647_5_gram183_run0 : Option (Grid 11) := box36647_5_gram183_run0Rows.map Grid.ofRows
private theorem box36647_5_gram183_run0_eq : (box36647_5_gram182_left.bind (run row36647Orientation.signs 8 0x40a8a065a084608460525042408180418120821082a9985486548054a961506140518041502185a681a686542154615285a6216586a46194915421a5a465a26542659564)) = box36647_5_gram183_run0 := by decide +kernel

private def box36647_5_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram183_run0.bind (run row36647Orientation.signs 8 0x40a8a065a084608460525042408180418120821082a9985486548054a961506140518041502185a681a686542154615285a62165))).map Grid.toRows)
private def box36647_5_gram183_run8 : Option (Grid 11) := box36647_5_gram183_run8Rows.map Grid.ofRows
private theorem box36647_5_gram183_run8_eq : (box36647_5_gram183_run0.bind (run row36647Orientation.signs 8 0x40a8a065a084608460525042408180418120821082a9985486548054a961506140518041502185a681a686542154615285a62165)) = box36647_5_gram183_run8 := by decide +kernel

private def box36647_5_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram183_run8.bind (run row36647Orientation.signs 8 0x40a8a065a084608460525042408180418120821082a9985486548054a961506140518041))).map Grid.toRows)
private def box36647_5_gram183_run16 : Option (Grid 11) := box36647_5_gram183_run16Rows.map Grid.ofRows
private theorem box36647_5_gram183_run16_eq : (box36647_5_gram183_run8.bind (run row36647Orientation.signs 8 0x40a8a065a084608460525042408180418120821082a9985486548054a961506140518041)) = box36647_5_gram183_run16 := by decide +kernel

private def box36647_5_gram183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram183_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0846084605250424081804181208210))).map Grid.toRows)
private def box36647_5_gram183_run24 : Option (Grid 11) := box36647_5_gram183_run24Rows.map Grid.ofRows
private theorem box36647_5_gram183_run24_eq : (box36647_5_gram183_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0846084605250424081804181208210)) = box36647_5_gram183_run24 := by decide +kernel

private def box36647_5_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram183_run24.bind (run row36647Orientation.signs 2 0x40a8a065))).map Grid.toRows)
private def box36647_5_gram183_run32 : Option (Grid 11) := box36647_5_gram183_run32Rows.map Grid.ofRows
private theorem box36647_5_gram183_run32_eq : (box36647_5_gram183_run24.bind (run row36647Orientation.signs 2 0x40a8a065)) = box36647_5_gram183_run32 := by decide +kernel

private theorem box36647_5_gram183_run : box36647_5_gram182_left.bind (run row36647Orientation.signs 34 0x40a8a065a084608460525042408180418120821082a9985486548054a961506140518041502185a681a686542154615285a6216586a46194915421a5a465a26542659564) = box36647_5_gram183_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x40a8a065a084608460525042408180418120821082a9985486548054a961506140518041502185a681a686542154615285a6216586a46194915421a5a465a26542659564 box36647_5_gram183_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x40a8a065a084608460525042408180418120821082a9985486548054a961506140518041502185a681a686542154615285a62165 box36647_5_gram183_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x40a8a065a084608460525042408180418120821082a9985486548054a961506140518041 box36647_5_gram183_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x40a8a065a0846084605250424081804181208210 box36647_5_gram183_run24_eq (box36647_5_gram183_run32_eq))))

def box36647_5_gram183 : Tree 11 := .close 34 0x40a8a065a084608460525042408180418120821082a9985486548054a961506140518041502185a681a686542154615285a6216586a46194915421a5a465a26542659564
private theorem box36647_5_gram183_checked : box36647_5_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram182_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram183_run (by decide +kernel)

private def box36647_5_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram182_right.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a9615061804185a981a921a94296985492546152a052a96121a985a642966194a96492549154425121a5a465a26595646154))).map Grid.toRows)
private def box36647_5_gram184_run0 : Option (Grid 11) := box36647_5_gram184_run0Rows.map Grid.ofRows
private theorem box36647_5_gram184_run0_eq : (box36647_5_gram182_right.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a9615061804185a981a921a94296985492546152a052a96121a985a642966194a96492549154425121a5a465a26595646154)) = box36647_5_gram184_run0 := by decide +kernel

private def box36647_5_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram184_run0.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a9615061804185a981a921a94296985492546152a052a96121a985a642966194a964))).map Grid.toRows)
private def box36647_5_gram184_run8 : Option (Grid 11) := box36647_5_gram184_run8Rows.map Grid.ofRows
private theorem box36647_5_gram184_run8_eq : (box36647_5_gram184_run0.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a9615061804185a981a921a94296985492546152a052a96121a985a642966194a964)) = box36647_5_gram184_run8 := by decide +kernel

private def box36647_5_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram184_run8.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a9615061804185a981a921a9429698549254))).map Grid.toRows)
private def box36647_5_gram184_run16 : Option (Grid 11) := box36647_5_gram184_run16Rows.map Grid.ofRows
private theorem box36647_5_gram184_run16_eq : (box36647_5_gram184_run8.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a9615061804185a981a921a9429698549254)) = box36647_5_gram184_run16 := by decide +kernel

private def box36647_5_gram184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram184_run16.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a961))).map Grid.toRows)
private def box36647_5_gram184_run24 : Option (Grid 11) := box36647_5_gram184_run24Rows.map Grid.ofRows
private theorem box36647_5_gram184_run24_eq : (box36647_5_gram184_run16.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a961)) = box36647_5_gram184_run24 := by decide +kernel

private def box36647_5_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram184_run24.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9))).map Grid.toRows)
private def box36647_5_gram184_run32 : Option (Grid 11) := box36647_5_gram184_run32Rows.map Grid.ofRows
private theorem box36647_5_gram184_run32_eq : (box36647_5_gram184_run24.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9)) = box36647_5_gram184_run32 := by decide +kernel

private def box36647_5_gram184_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram184_run32.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a982605250424081))).map Grid.toRows)
private def box36647_5_gram184_run40 : Option (Grid 11) := box36647_5_gram184_run40Rows.map Grid.ofRows
private theorem box36647_5_gram184_run40_eq : (box36647_5_gram184_run32.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a982605250424081)) = box36647_5_gram184_run40 := by decide +kernel

private def box36647_5_gram184_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram184_run40.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_5_gram184_run48 : Option (Grid 11) := box36647_5_gram184_run48Rows.map Grid.ofRows
private theorem box36647_5_gram184_run48_eq : (box36647_5_gram184_run40.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_5_gram184_run48 := by decide +kernel

private theorem box36647_5_gram184_run : box36647_5_gram182_right.bind (run row36647Orientation.signs 49 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a9615061804185a981a921a94296985492546152a052a96121a985a642966194a96492549154425121a5a465a26595646154) = box36647_5_gram184_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a9615061804185a981a921a94296985492546152a052a96121a985a642966194a96492549154425121a5a465a26595646154 box36647_5_gram184_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a9615061804185a981a921a94296985492546152a052a96121a985a642966194a964 box36647_5_gram184_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a9615061804185a981a921a9429698549254 box36647_5_gram184_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a961 box36647_5_gram184_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9 box36647_5_gram184_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x40a8a498a065a0845084a982605250424081 box36647_5_gram184_run40_eq (box36647_5_gram184_run48_eq))))))

def box36647_5_gram184 : Tree 11 := .close 49 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a99854815421548054506261526052a9615061804185a981a921a94296985492546152a052a96121a985a642966194a96492549154425121a5a465a26595646154
private theorem box36647_5_gram184_checked : box36647_5_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram182_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram184_run (by decide +kernel)

def box36647_5_gram182 : Tree 11 := .split 4 0x92a642a6a4968694 5 6 (158493211937338) box36647_5_gram183 box36647_5_gram184
private theorem box36647_5_gram182_checked : box36647_5_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram181_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram182_run box36647_5_gram182_left_eq box36647_5_gram182_right_eq box36647_5_gram183_checked box36647_5_gram184_checked

private def box36647_5_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram181_right.bind (run row36647Orientation.signs 7 0x21a6615221a66194915442a69564))).map Grid.toRows)
private def box36647_5_gram185_run0 : Option (Grid 11) := box36647_5_gram185_run0Rows.map Grid.ofRows
private theorem box36647_5_gram185_run0_eq : (box36647_5_gram181_right.bind (run row36647Orientation.signs 7 0x21a6615221a66194915442a69564)) = box36647_5_gram185_run0 := by decide +kernel

private theorem box36647_5_gram185_run : box36647_5_gram181_right.bind (run row36647Orientation.signs 7 0x21a6615221a66194915442a69564) = box36647_5_gram185_run0 :=
  box36647_5_gram185_run0_eq

private def box36647_5_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram185_run0 0 0 5 6 (158493211937338) false).map Grid.toRows)
private def box36647_5_gram185_left : Option (Grid 11) := box36647_5_gram185_leftRows.map Grid.ofRows
private theorem box36647_5_gram185_left_eq : splitChild? row36647Orientation.signs box36647_5_gram185_run0 0 0 5 6 (158493211937338) false = box36647_5_gram185_left := by decide +kernel

private def box36647_5_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram185_run0 0 0 5 6 (158493211937338) true).map Grid.toRows)
private def box36647_5_gram185_right : Option (Grid 11) := box36647_5_gram185_rightRows.map Grid.ofRows
private theorem box36647_5_gram185_right_eq : splitChild? row36647Orientation.signs box36647_5_gram185_run0 0 0 5 6 (158493211937338) true = box36647_5_gram185_right := by decide +kernel

private def box36647_5_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram185_left.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a974959564985480546452a961425140518041502185a681a6a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_5_gram186_run0 : Option (Grid 11) := box36647_5_gram186_run0Rows.map Grid.ofRows
private theorem box36647_5_gram186_run0_eq : (box36647_5_gram185_left.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a974959564985480546452a961425140518041502185a681a6a2654265a1652165956461546152)) = box36647_5_gram186_run0 := by decide +kernel

private def box36647_5_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram186_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a974959564985480546452a961425140518041502185a6))).map Grid.toRows)
private def box36647_5_gram186_run8 : Option (Grid 11) := box36647_5_gram186_run8Rows.map Grid.ofRows
private theorem box36647_5_gram186_run8_eq : (box36647_5_gram186_run0.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a974959564985480546452a961425140518041502185a6)) = box36647_5_gram186_run8 := by decide +kernel

private def box36647_5_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram186_run8.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a9749595649854))).map Grid.toRows)
private def box36647_5_gram186_run16 : Option (Grid 11) := box36647_5_gram186_run16Rows.map Grid.ofRows
private theorem box36647_5_gram186_run16_eq : (box36647_5_gram186_run8.bind (run row36647Orientation.signs 8 0x807387427042408180418120821082a9749595649854)) = box36647_5_gram186_run16 := by decide +kernel

private def box36647_5_gram186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram186_run16.bind (run row36647Orientation.signs 3 0x807387427042))).map Grid.toRows)
private def box36647_5_gram186_run24 : Option (Grid 11) := box36647_5_gram186_run24Rows.map Grid.ofRows
private theorem box36647_5_gram186_run24_eq : (box36647_5_gram186_run16.bind (run row36647Orientation.signs 3 0x807387427042)) = box36647_5_gram186_run24 := by decide +kernel

private theorem box36647_5_gram186_run : box36647_5_gram185_left.bind (run row36647Orientation.signs 27 0x807387427042408180418120821082a974959564985480546452a961425140518041502185a681a6a2654265a1652165956461546152) = box36647_5_gram186_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x807387427042408180418120821082a974959564985480546452a961425140518041502185a681a6a2654265a1652165956461546152 box36647_5_gram186_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x807387427042408180418120821082a974959564985480546452a961425140518041502185a6 box36647_5_gram186_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x807387427042408180418120821082a9749595649854 box36647_5_gram186_run16_eq (box36647_5_gram186_run24_eq)))

def box36647_5_gram186 : Tree 11 := .close 27 0x807387427042408180418120821082a974959564985480546452a961425140518041502185a681a6a2654265a1652165956461546152
private theorem box36647_5_gram186_checked : box36647_5_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram185_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram186_run (by decide +kernel)

private def box36647_5_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram185_right.bind (run row36647Orientation.signs 8 0x8140812040a8a084805440518041a0215021823085a982a981a9a964985491542154a452a052425185a6a465a265426521659564))).map Grid.toRows)
private def box36647_5_gram187_run0 : Option (Grid 11) := box36647_5_gram187_run0Rows.map Grid.ofRows
private theorem box36647_5_gram187_run0_eq : (box36647_5_gram185_right.bind (run row36647Orientation.signs 8 0x8140812040a8a084805440518041a0215021823085a982a981a9a964985491542154a452a052425185a6a465a265426521659564)) = box36647_5_gram187_run0 := by decide +kernel

private def box36647_5_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram187_run0.bind (run row36647Orientation.signs 8 0x8140812040a8a084805440518041a0215021823085a982a981a9a964985491542154a452))).map Grid.toRows)
private def box36647_5_gram187_run8 : Option (Grid 11) := box36647_5_gram187_run8Rows.map Grid.ofRows
private theorem box36647_5_gram187_run8_eq : (box36647_5_gram187_run0.bind (run row36647Orientation.signs 8 0x8140812040a8a084805440518041a0215021823085a982a981a9a964985491542154a452)) = box36647_5_gram187_run8 := by decide +kernel

private def box36647_5_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram187_run8.bind (run row36647Orientation.signs 8 0x8140812040a8a084805440518041a02150218230))).map Grid.toRows)
private def box36647_5_gram187_run16 : Option (Grid 11) := box36647_5_gram187_run16Rows.map Grid.ofRows
private theorem box36647_5_gram187_run16_eq : (box36647_5_gram187_run8.bind (run row36647Orientation.signs 8 0x8140812040a8a084805440518041a02150218230)) = box36647_5_gram187_run16 := by decide +kernel

private def box36647_5_gram187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram187_run16.bind (run row36647Orientation.signs 2 0x81408120))).map Grid.toRows)
private def box36647_5_gram187_run24 : Option (Grid 11) := box36647_5_gram187_run24Rows.map Grid.ofRows
private theorem box36647_5_gram187_run24_eq : (box36647_5_gram187_run16.bind (run row36647Orientation.signs 2 0x81408120)) = box36647_5_gram187_run24 := by decide +kernel

private theorem box36647_5_gram187_run : box36647_5_gram185_right.bind (run row36647Orientation.signs 26 0x8140812040a8a084805440518041a0215021823085a982a981a9a964985491542154a452a052425185a6a465a265426521659564) = box36647_5_gram187_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x8140812040a8a084805440518041a0215021823085a982a981a9a964985491542154a452a052425185a6a465a265426521659564 box36647_5_gram187_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x8140812040a8a084805440518041a0215021823085a982a981a9a964985491542154a452 box36647_5_gram187_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x8140812040a8a084805440518041a02150218230 box36647_5_gram187_run16_eq (box36647_5_gram187_run24_eq)))

def box36647_5_gram187 : Tree 11 := .close 26 0x8140812040a8a084805440518041a0215021823085a982a981a9a964985491542154a452a052425185a6a465a265426521659564
private theorem box36647_5_gram187_checked : box36647_5_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram185_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram187_run (by decide +kernel)

def box36647_5_gram185 : Tree 11 := .split 7 0x21a6615221a66194915442a69564 5 6 (158493211937338) box36647_5_gram186 box36647_5_gram187
private theorem box36647_5_gram185_checked : box36647_5_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram181_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram185_run box36647_5_gram185_left_eq box36647_5_gram185_right_eq box36647_5_gram186_checked box36647_5_gram187_checked

def box36647_5_gram181 : Tree 11 := .split 1 0x4051 4 6 (-184029020196663) box36647_5_gram182 box36647_5_gram185
private theorem box36647_5_gram181_checked : box36647_5_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram180_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram181_run box36647_5_gram181_left_eq box36647_5_gram181_right_eq box36647_5_gram182_checked box36647_5_gram185_checked

private def box36647_5_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram180_right.bind (run row36647Orientation.signs 8 0x4296925442969254429692a1915495644251))).map Grid.toRows)
private def box36647_5_gram188_run0 : Option (Grid 11) := box36647_5_gram188_run0Rows.map Grid.ofRows
private theorem box36647_5_gram188_run0_eq : (box36647_5_gram180_right.bind (run row36647Orientation.signs 8 0x4296925442969254429692a1915495644251)) = box36647_5_gram188_run0 := by decide +kernel

private def box36647_5_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram188_run0.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_5_gram188_run8 : Option (Grid 11) := box36647_5_gram188_run8Rows.map Grid.ofRows
private theorem box36647_5_gram188_run8_eq : (box36647_5_gram188_run0.bind (run row36647Orientation.signs 1 0x4296)) = box36647_5_gram188_run8 := by decide +kernel

private theorem box36647_5_gram188_run : box36647_5_gram180_right.bind (run row36647Orientation.signs 9 0x4296925442969254429692a1915495644251) = box36647_5_gram188_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4296925442969254429692a1915495644251 box36647_5_gram188_run0_eq (box36647_5_gram188_run8_eq)

private def box36647_5_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram188_run8 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram188_left : Option (Grid 11) := box36647_5_gram188_leftRows.map Grid.ofRows
private theorem box36647_5_gram188_left_eq : splitChild? row36647Orientation.signs box36647_5_gram188_run8 0 0 4 6 (-184029020196663) false = box36647_5_gram188_left := by decide +kernel

private def box36647_5_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram188_run8 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram188_right : Option (Grid 11) := box36647_5_gram188_rightRows.map Grid.ofRows
private theorem box36647_5_gram188_right_eq : splitChild? row36647Orientation.signs box36647_5_gram188_run8 0 0 4 6 (-184029020196663) true = box36647_5_gram188_right := by decide +kernel

private def box36647_5_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram188_left.bind (run row36647Orientation.signs 8 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961405185a942966152a96181a9925421546152a961425121a942966194a96498549254915485a6a4964296869495649254))).map Grid.toRows)
private def box36647_5_gram189_run0 : Option (Grid 11) := box36647_5_gram189_run0Rows.map Grid.ofRows
private theorem box36647_5_gram189_run0_eq : (box36647_5_gram188_left.bind (run row36647Orientation.signs 8 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961405185a942966152a96181a9925421546152a961425121a942966194a96498549254915485a6a4964296869495649254)) = box36647_5_gram189_run0 := by decide +kernel

private def box36647_5_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram189_run0.bind (run row36647Orientation.signs 8 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961405185a942966152a96181a9925421546152a961425121a942966194a9649854))).map Grid.toRows)
private def box36647_5_gram189_run8 : Option (Grid 11) := box36647_5_gram189_run8Rows.map Grid.ofRows
private theorem box36647_5_gram189_run8_eq : (box36647_5_gram189_run0.bind (run row36647Orientation.signs 8 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961405185a942966152a96181a9925421546152a961425121a942966194a9649854)) = box36647_5_gram189_run8 := by decide +kernel

private def box36647_5_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram189_run8.bind (run row36647Orientation.signs 8 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961405185a942966152a96181a992542154))).map Grid.toRows)
private def box36647_5_gram189_run16 : Option (Grid 11) := box36647_5_gram189_run16Rows.map Grid.ofRows
private theorem box36647_5_gram189_run16_eq : (box36647_5_gram189_run8.bind (run row36647Orientation.signs 8 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961405185a942966152a96181a992542154)) = box36647_5_gram189_run16 := by decide +kernel

private def box36647_5_gram189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram189_run16.bind (run row36647Orientation.signs 8 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961))).map Grid.toRows)
private def box36647_5_gram189_run24 : Option (Grid 11) := box36647_5_gram189_run24Rows.map Grid.ofRows
private theorem box36647_5_gram189_run24_eq : (box36647_5_gram189_run16.bind (run row36647Orientation.signs 8 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961)) = box36647_5_gram189_run24 := by decide +kernel

private def box36647_5_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram189_run24.bind (run row36647Orientation.signs 8 0x408280524052854250425041821085a982a94296408550849854925481548054))).map Grid.toRows)
private def box36647_5_gram189_run32 : Option (Grid 11) := box36647_5_gram189_run32Rows.map Grid.ofRows
private theorem box36647_5_gram189_run32_eq : (box36647_5_gram189_run24.bind (run row36647Orientation.signs 8 0x408280524052854250425041821085a982a94296408550849854925481548054)) = box36647_5_gram189_run32 := by decide +kernel

private def box36647_5_gram189_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram189_run32.bind (run row36647Orientation.signs 8 0x408280524052854250425041821085a9))).map Grid.toRows)
private def box36647_5_gram189_run40 : Option (Grid 11) := box36647_5_gram189_run40Rows.map Grid.ofRows
private theorem box36647_5_gram189_run40_eq : (box36647_5_gram189_run32.bind (run row36647Orientation.signs 8 0x408280524052854250425041821085a9)) = box36647_5_gram189_run40 := by decide +kernel

private theorem box36647_5_gram189_run : box36647_5_gram188_left.bind (run row36647Orientation.signs 48 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961405185a942966152a96181a9925421546152a961425121a942966194a96498549254915485a6a4964296869495649254) = box36647_5_gram189_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961405185a942966152a96181a9925421546152a961425121a942966194a96498549254915485a6a4964296869495649254 box36647_5_gram189_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961405185a942966152a96181a9925421546152a961425121a942966194a9649854 box36647_5_gram189_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961405185a942966152a96181a992542154 box36647_5_gram189_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961 box36647_5_gram189_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x408280524052854250425041821085a982a94296408550849854925481548054 box36647_5_gram189_run32_eq (box36647_5_gram189_run40_eq)))))

def box36647_5_gram189 : Tree 11 := .close 48 0x408280524052854250425041821085a982a94296408550849854925481548054408140518041502185a981542154a961405185a942966152a96181a9925421546152a961425121a942966194a96498549254915485a6a4964296869495649254
private theorem box36647_5_gram189_checked : box36647_5_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram188_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram189_run (by decide +kernel)

private def box36647_5_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram188_right.bind (run row36647Orientation.signs 8 0x508480544051502185a921549562a9614296926492546152425121a942969254a961425121a64296619492549154426598649564))).map Grid.toRows)
private def box36647_5_gram190_run0 : Option (Grid 11) := box36647_5_gram190_run0Rows.map Grid.ofRows
private theorem box36647_5_gram190_run0_eq : (box36647_5_gram188_right.bind (run row36647Orientation.signs 8 0x508480544051502185a921549562a9614296926492546152425121a942969254a961425121a64296619492549154426598649564)) = box36647_5_gram190_run0 := by decide +kernel

private def box36647_5_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram190_run0.bind (run row36647Orientation.signs 8 0x508480544051502185a921549562a9614296926492546152425121a942969254a9614251))).map Grid.toRows)
private def box36647_5_gram190_run8 : Option (Grid 11) := box36647_5_gram190_run8Rows.map Grid.ofRows
private theorem box36647_5_gram190_run8_eq : (box36647_5_gram190_run0.bind (run row36647Orientation.signs 8 0x508480544051502185a921549562a9614296926492546152425121a942969254a9614251)) = box36647_5_gram190_run8 := by decide +kernel

private def box36647_5_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram190_run8.bind (run row36647Orientation.signs 8 0x508480544051502185a921549562a96142969264))).map Grid.toRows)
private def box36647_5_gram190_run16 : Option (Grid 11) := box36647_5_gram190_run16Rows.map Grid.ofRows
private theorem box36647_5_gram190_run16_eq : (box36647_5_gram190_run8.bind (run row36647Orientation.signs 8 0x508480544051502185a921549562a96142969264)) = box36647_5_gram190_run16 := by decide +kernel

private def box36647_5_gram190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram190_run16.bind (run row36647Orientation.signs 2 0x50848054))).map Grid.toRows)
private def box36647_5_gram190_run24 : Option (Grid 11) := box36647_5_gram190_run24Rows.map Grid.ofRows
private theorem box36647_5_gram190_run24_eq : (box36647_5_gram190_run16.bind (run row36647Orientation.signs 2 0x50848054)) = box36647_5_gram190_run24 := by decide +kernel

private theorem box36647_5_gram190_run : box36647_5_gram188_right.bind (run row36647Orientation.signs 26 0x508480544051502185a921549562a9614296926492546152425121a942969254a961425121a64296619492549154426598649564) = box36647_5_gram190_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x508480544051502185a921549562a9614296926492546152425121a942969254a961425121a64296619492549154426598649564 box36647_5_gram190_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x508480544051502185a921549562a9614296926492546152425121a942969254a9614251 box36647_5_gram190_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x508480544051502185a921549562a96142969264 box36647_5_gram190_run16_eq (box36647_5_gram190_run24_eq)))

def box36647_5_gram190 : Tree 11 := .close 26 0x508480544051502185a921549562a9614296926492546152425121a942969254a961425121a64296619492549154426598649564
private theorem box36647_5_gram190_checked : box36647_5_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram188_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram190_run (by decide +kernel)

def box36647_5_gram188 : Tree 11 := .split 9 0x4296925442969254429692a1915495644251 4 6 (-184029020196663) box36647_5_gram189 box36647_5_gram190
private theorem box36647_5_gram188_checked : box36647_5_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram180_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram188_run box36647_5_gram188_left_eq box36647_5_gram188_right_eq box36647_5_gram189_checked box36647_5_gram190_checked

def box36647_5_gram180 : Tree 11 := .split 4 0x615282a621a5a265 4 5 (30814170640721) box36647_5_gram181 box36647_5_gram188
private theorem box36647_5_gram180_checked : box36647_5_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram179_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram180_run box36647_5_gram180_left_eq box36647_5_gram180_right_eq box36647_5_gram181_checked box36647_5_gram188_checked

private def box36647_5_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram179_right.bind (run row36647Orientation.signs 8 0x9254956242969254956242969254429692544296925442969254427674964296927676a5a752425185a692a682a621a57465a2659564))).map Grid.toRows)
private def box36647_5_gram191_run0 : Option (Grid 11) := box36647_5_gram191_run0Rows.map Grid.ofRows
private theorem box36647_5_gram191_run0_eq : (box36647_5_gram179_right.bind (run row36647Orientation.signs 8 0x9254956242969254956242969254429692544296925442969254427674964296927676a5a752425185a692a682a621a57465a2659564)) = box36647_5_gram191_run0 := by decide +kernel

private def box36647_5_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram191_run0.bind (run row36647Orientation.signs 8 0x9254956242969254956242969254429692544296925442969254427674964296927676a5a752))).map Grid.toRows)
private def box36647_5_gram191_run8 : Option (Grid 11) := box36647_5_gram191_run8Rows.map Grid.ofRows
private theorem box36647_5_gram191_run8_eq : (box36647_5_gram191_run0.bind (run row36647Orientation.signs 8 0x9254956242969254956242969254429692544296925442969254427674964296927676a5a752)) = box36647_5_gram191_run8 := by decide +kernel

private def box36647_5_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram191_run8.bind (run row36647Orientation.signs 8 0x92549562429692549562429692544296925442969254))).map Grid.toRows)
private def box36647_5_gram191_run16 : Option (Grid 11) := box36647_5_gram191_run16Rows.map Grid.ofRows
private theorem box36647_5_gram191_run16_eq : (box36647_5_gram191_run8.bind (run row36647Orientation.signs 8 0x92549562429692549562429692544296925442969254)) = box36647_5_gram191_run16 := by decide +kernel

private def box36647_5_gram191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram191_run16.bind (run row36647Orientation.signs 3 0x925495624296))).map Grid.toRows)
private def box36647_5_gram191_run24 : Option (Grid 11) := box36647_5_gram191_run24Rows.map Grid.ofRows
private theorem box36647_5_gram191_run24_eq : (box36647_5_gram191_run16.bind (run row36647Orientation.signs 3 0x925495624296)) = box36647_5_gram191_run24 := by decide +kernel

private theorem box36647_5_gram191_run : box36647_5_gram179_right.bind (run row36647Orientation.signs 27 0x9254956242969254956242969254429692544296925442969254427674964296927676a5a752425185a692a682a621a57465a2659564) = box36647_5_gram191_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x9254956242969254956242969254429692544296925442969254427674964296927676a5a752425185a692a682a621a57465a2659564 box36647_5_gram191_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x9254956242969254956242969254429692544296925442969254427674964296927676a5a752 box36647_5_gram191_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x92549562429692549562429692544296925442969254 box36647_5_gram191_run16_eq (box36647_5_gram191_run24_eq)))

private def box36647_5_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram191_run24 0 0 4 5 (30814170640721) false).map Grid.toRows)
private def box36647_5_gram191_left : Option (Grid 11) := box36647_5_gram191_leftRows.map Grid.ofRows
private theorem box36647_5_gram191_left_eq : splitChild? row36647Orientation.signs box36647_5_gram191_run24 0 0 4 5 (30814170640721) false = box36647_5_gram191_left := by decide +kernel

private def box36647_5_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram191_run24 0 0 4 5 (30814170640721) true).map Grid.toRows)
private def box36647_5_gram191_right : Option (Grid 11) := box36647_5_gram191_rightRows.map Grid.ofRows
private theorem box36647_5_gram191_right_eq : splitChild? row36647Orientation.signs box36647_5_gram191_run24 0 0 4 5 (30814170640721) true = box36647_5_gram191_right := by decide +kernel

private def box36647_5_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram191_left.bind (run row36647Orientation.signs 8 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a96142966194925491549562925495624296925495629254956242514296219492549154956242969254956242514296219492549154956242514296219492549154956242969254956442514051))).map Grid.toRows)
private def box36647_5_gram192_run0 : Option (Grid 11) := box36647_5_gram192_run0Rows.map Grid.ofRows
private theorem box36647_5_gram192_run0_eq : (box36647_5_gram191_left.bind (run row36647Orientation.signs 8 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a96142966194925491549562925495624296925495629254956242514296219492549154956242969254956242514296219492549154956242514296219492549154956242969254956442514051)) = box36647_5_gram192_run0 := by decide +kernel

private def box36647_5_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram192_run0.bind (run row36647Orientation.signs 8 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a961429661949254915495629254956242969254956292549562425142962194925491549562429692549562425142962194925491549562425142962194))).map Grid.toRows)
private def box36647_5_gram192_run8 : Option (Grid 11) := box36647_5_gram192_run8Rows.map Grid.ofRows
private theorem box36647_5_gram192_run8_eq : (box36647_5_gram192_run0.bind (run row36647Orientation.signs 8 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a961429661949254915495629254956242969254956292549562425142962194925491549562429692549562425142962194925491549562425142962194)) = box36647_5_gram192_run8 := by decide +kernel

private def box36647_5_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram192_run8.bind (run row36647Orientation.signs 8 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a9614296619492549154956292549562429692549562925495624251429621949254915495624296925495624251))).map Grid.toRows)
private def box36647_5_gram192_run16 : Option (Grid 11) := box36647_5_gram192_run16Rows.map Grid.ofRows
private theorem box36647_5_gram192_run16_eq : (box36647_5_gram192_run8.bind (run row36647Orientation.signs 8 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a9614296619492549154956292549562429692549562925495624251429621949254915495624296925495624251)) = box36647_5_gram192_run16 := by decide +kernel

private def box36647_5_gram192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram192_run16.bind (run row36647Orientation.signs 8 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a96142966194925491549562925495624296925495629254956242514296))).map Grid.toRows)
private def box36647_5_gram192_run24 : Option (Grid 11) := box36647_5_gram192_run24Rows.map Grid.ofRows
private theorem box36647_5_gram192_run24_eq : (box36647_5_gram192_run16.bind (run row36647Orientation.signs 8 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a96142966194925491549562925495624296925495629254956242514296)) = box36647_5_gram192_run24 := by decide +kernel

private def box36647_5_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram192_run24.bind (run row36647Orientation.signs 8 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a961429661949254915495629254))).map Grid.toRows)
private def box36647_5_gram192_run32 : Option (Grid 11) := box36647_5_gram192_run32Rows.map Grid.ofRows
private theorem box36647_5_gram192_run32_eq : (box36647_5_gram192_run24.bind (run row36647Orientation.signs 8 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a961429661949254915495629254)) = box36647_5_gram192_run32 := by decide +kernel

private def box36647_5_gram192_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram192_run32.bind (run row36647Orientation.signs 8 0x85a942968195619498549254915421549562a96185a921a94296619492549154))).map Grid.toRows)
private def box36647_5_gram192_run40 : Option (Grid 11) := box36647_5_gram192_run40Rows.map Grid.ofRows
private theorem box36647_5_gram192_run40_eq : (box36647_5_gram192_run32.bind (run row36647Orientation.signs 8 0x85a942968195619498549254915421549562a96185a921a94296619492549154)) = box36647_5_gram192_run40 := by decide +kernel

private def box36647_5_gram192_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram192_run40.bind (run row36647Orientation.signs 8 0x85a94296819561949854925491542154))).map Grid.toRows)
private def box36647_5_gram192_run48 : Option (Grid 11) := box36647_5_gram192_run48Rows.map Grid.ofRows
private theorem box36647_5_gram192_run48_eq : (box36647_5_gram192_run40.bind (run row36647Orientation.signs 8 0x85a94296819561949854925491542154)) = box36647_5_gram192_run48 := by decide +kernel

private theorem box36647_5_gram192_run : box36647_5_gram191_left.bind (run row36647Orientation.signs 56 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a96142966194925491549562925495624296925495629254956242514296219492549154956242969254956242514296219492549154956242514296219492549154956242969254956442514051) = box36647_5_gram192_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a96142966194925491549562925495624296925495629254956242514296219492549154956242969254956242514296219492549154956242514296219492549154956242969254956442514051 box36647_5_gram192_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a961429661949254915495629254956242969254956292549562425142962194925491549562429692549562425142962194925491549562425142962194 box36647_5_gram192_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a9614296619492549154956292549562429692549562925495624251429621949254915495624296925495624251 box36647_5_gram192_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a96142966194925491549562925495624296925495629254956242514296 box36647_5_gram192_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a961429661949254915495629254 box36647_5_gram192_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x85a942968195619498549254915421549562a96185a921a94296619492549154 box36647_5_gram192_run40_eq (box36647_5_gram192_run48_eq))))))

private def box36647_5_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram192_run48 0 0 5 6 (184029020196662) false).map Grid.toRows)
private def box36647_5_gram192_left : Option (Grid 11) := box36647_5_gram192_leftRows.map Grid.ofRows
private theorem box36647_5_gram192_left_eq : splitChild? row36647Orientation.signs box36647_5_gram192_run48 0 0 5 6 (184029020196662) false = box36647_5_gram192_left := by decide +kernel

private def box36647_5_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram192_run48 0 0 5 6 (184029020196662) true).map Grid.toRows)
private def box36647_5_gram192_right : Option (Grid 11) := box36647_5_gram192_rightRows.map Grid.ofRows
private theorem box36647_5_gram192_right_eq : splitChild? row36647Orientation.signs box36647_5_gram192_run48 0 0 5 6 (184029020196662) true = box36647_5_gram192_right := by decide +kernel

private def box36647_5_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram192_left.bind (run row36647Orientation.signs 8 0xa04343a2a48243824082a372a752a05250424081a06150618041a321328081208210321082a9a2659854805461524051804150213120))).map Grid.toRows)
private def box36647_5_gram193_run0 : Option (Grid 11) := box36647_5_gram193_run0Rows.map Grid.ofRows
private theorem box36647_5_gram193_run0_eq : (box36647_5_gram192_left.bind (run row36647Orientation.signs 8 0xa04343a2a48243824082a372a752a05250424081a06150618041a321328081208210321082a9a2659854805461524051804150213120)) = box36647_5_gram193_run0 := by decide +kernel

private def box36647_5_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram193_run0.bind (run row36647Orientation.signs 8 0xa04343a2a48243824082a372a752a05250424081a06150618041a321328081208210321082a9))).map Grid.toRows)
private def box36647_5_gram193_run8 : Option (Grid 11) := box36647_5_gram193_run8Rows.map Grid.ofRows
private theorem box36647_5_gram193_run8_eq : (box36647_5_gram193_run0.bind (run row36647Orientation.signs 8 0xa04343a2a48243824082a372a752a05250424081a06150618041a321328081208210321082a9)) = box36647_5_gram193_run8 := by decide +kernel

private def box36647_5_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram193_run8.bind (run row36647Orientation.signs 8 0xa04343a2a48243824082a372a752a05250424081a061))).map Grid.toRows)
private def box36647_5_gram193_run16 : Option (Grid 11) := box36647_5_gram193_run16Rows.map Grid.ofRows
private theorem box36647_5_gram193_run16_eq : (box36647_5_gram193_run8.bind (run row36647Orientation.signs 8 0xa04343a2a48243824082a372a752a05250424081a061)) = box36647_5_gram193_run16 := by decide +kernel

private def box36647_5_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram193_run16.bind (run row36647Orientation.signs 3 0xa04343a2a482))).map Grid.toRows)
private def box36647_5_gram193_run24 : Option (Grid 11) := box36647_5_gram193_run24Rows.map Grid.ofRows
private theorem box36647_5_gram193_run24_eq : (box36647_5_gram193_run16.bind (run row36647Orientation.signs 3 0xa04343a2a482)) = box36647_5_gram193_run24 := by decide +kernel

private theorem box36647_5_gram193_run : box36647_5_gram192_left.bind (run row36647Orientation.signs 27 0xa04343a2a48243824082a372a752a05250424081a06150618041a321328081208210321082a9a2659854805461524051804150213120) = box36647_5_gram193_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0xa04343a2a48243824082a372a752a05250424081a06150618041a321328081208210321082a9a2659854805461524051804150213120 box36647_5_gram193_run0_eq (run_from_eq row36647Orientation.signs 8 11 0xa04343a2a48243824082a372a752a05250424081a06150618041a321328081208210321082a9 box36647_5_gram193_run8_eq (run_from_eq row36647Orientation.signs 8 3 0xa04343a2a48243824082a372a752a05250424081a061 box36647_5_gram193_run16_eq (box36647_5_gram193_run24_eq)))

def box36647_5_gram193 : Tree 11 := .close 27 0xa04343a2a48243824082a372a752a05250424081a06150618041a321328081208210321082a9a2659854805461524051804150213120
private theorem box36647_5_gram193_checked : box36647_5_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram192_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram193_run (by decide +kernel)

private def box36647_5_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram192_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a94296927676a58095a26598549254215490549562a961905140515021))).map Grid.toRows)
private def box36647_5_gram194_run0 : Option (Grid 11) := box36647_5_gram194_run0Rows.map Grid.ofRows
private theorem box36647_5_gram194_run0_eq : (box36647_5_gram192_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a94296927676a58095a26598549254215490549562a961905140515021)) = box36647_5_gram194_run0 := by decide +kernel

private def box36647_5_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram194_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821082a94296927676a58095a2659854))).map Grid.toRows)
private def box36647_5_gram194_run8 : Option (Grid 11) := box36647_5_gram194_run8Rows.map Grid.ofRows
private theorem box36647_5_gram194_run8_eq : (box36647_5_gram194_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821082a94296927676a58095a2659854)) = box36647_5_gram194_run8 := by decide +kernel

private def box36647_5_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram194_run8.bind (run row36647Orientation.signs 4 0x1052504240818120))).map Grid.toRows)
private def box36647_5_gram194_run16 : Option (Grid 11) := box36647_5_gram194_run16Rows.map Grid.ofRows
private theorem box36647_5_gram194_run16_eq : (box36647_5_gram194_run8.bind (run row36647Orientation.signs 4 0x1052504240818120)) = box36647_5_gram194_run16 := by decide +kernel

private theorem box36647_5_gram194_run : box36647_5_gram192_right.bind (run row36647Orientation.signs 20 0x1052504240818120821082a94296927676a58095a26598549254215490549562a961905140515021) = box36647_5_gram194_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x1052504240818120821082a94296927676a58095a26598549254215490549562a961905140515021 box36647_5_gram194_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x1052504240818120821082a94296927676a58095a2659854 box36647_5_gram194_run8_eq (box36647_5_gram194_run16_eq))

def box36647_5_gram194 : Tree 11 := .close 20 0x1052504240818120821082a94296927676a58095a26598549254215490549562a961905140515021
private theorem box36647_5_gram194_checked : box36647_5_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram192_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram194_run (by decide +kernel)

def box36647_5_gram192 : Tree 11 := .split 56 0x85a942968195619498549254915421549562a96185a921a942966194925491549562a96142966194925491549562925495624296925495629254956242514296219492549154956242969254956242514296219492549154956242514296219492549154956242969254956442514051 5 6 (184029020196662) box36647_5_gram193 box36647_5_gram194
private theorem box36647_5_gram192_checked : box36647_5_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram191_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram192_run box36647_5_gram192_left_eq box36647_5_gram192_right_eq box36647_5_gram193_checked box36647_5_gram194_checked

private def box36647_5_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram191_right.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a2656594619498549254915421549562a452a9429542425185a921a942969254a452a9614251429621767465619495649254915471546154956242514051))).map Grid.toRows)
private def box36647_5_gram195_run0 : Option (Grid 11) := box36647_5_gram195_run0Rows.map Grid.ofRows
private theorem box36647_5_gram195_run0_eq : (box36647_5_gram191_right.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a2656594619498549254915421549562a452a9429542425185a921a942969254a452a9614251429621767465619495649254915471546154956242514051)) = box36647_5_gram195_run0 := by decide +kernel

private def box36647_5_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram195_run0.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a2656594619498549254915421549562a452a9429542425185a921a942969254a452a96142514296217674656194))).map Grid.toRows)
private def box36647_5_gram195_run8 : Option (Grid 11) := box36647_5_gram195_run8Rows.map Grid.ofRows
private theorem box36647_5_gram195_run8_eq : (box36647_5_gram195_run0.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a2656594619498549254915421549562a452a9429542425185a921a942969254a452a96142514296217674656194)) = box36647_5_gram195_run8 := by decide +kernel

private def box36647_5_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram195_run8.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a2656594619498549254915421549562a452a9429542425185a921a94296))).map Grid.toRows)
private def box36647_5_gram195_run16 : Option (Grid 11) := box36647_5_gram195_run16Rows.map Grid.ofRows
private theorem box36647_5_gram195_run16_eq : (box36647_5_gram195_run8.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a2656594619498549254915421549562a452a9429542425185a921a94296)) = box36647_5_gram195_run16 := by decide +kernel

private def box36647_5_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram195_run16.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a265659461949854925491542154))).map Grid.toRows)
private def box36647_5_gram195_run24 : Option (Grid 11) := box36647_5_gram195_run24Rows.map Grid.ofRows
private theorem box36647_5_gram195_run24_eq : (box36647_5_gram195_run16.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a265659461949854925491542154)) = box36647_5_gram195_run24 := by decide +kernel

private def box36647_5_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram195_run24.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a9))).map Grid.toRows)
private def box36647_5_gram195_run32 : Option (Grid 11) := box36647_5_gram195_run32Rows.map Grid.ofRows
private theorem box36647_5_gram195_run32_eq : (box36647_5_gram195_run24.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a9)) = box36647_5_gram195_run32 := by decide +kernel

private def box36647_5_gram195_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram195_run32.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052))).map Grid.toRows)
private def box36647_5_gram195_run40 : Option (Grid 11) := box36647_5_gram195_run40Rows.map Grid.ofRows
private theorem box36647_5_gram195_run40_eq : (box36647_5_gram195_run32.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052)) = box36647_5_gram195_run40 := by decide +kernel

private def box36647_5_gram195_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram195_run40.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a2656594))).map Grid.toRows)
private def box36647_5_gram195_run48 : Option (Grid 11) := box36647_5_gram195_run48Rows.map Grid.ofRows
private theorem box36647_5_gram195_run48_eq : (box36647_5_gram195_run40.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120821082a974964296927676a5a2656594)) = box36647_5_gram195_run48 := by decide +kernel

private def box36647_5_gram195_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram195_run48.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120))).map Grid.toRows)
private def box36647_5_gram195_run56 : Option (Grid 11) := box36647_5_gram195_run56Rows.map Grid.ofRows
private theorem box36647_5_gram195_run56_eq : (box36647_5_gram195_run48.bind (run row36647Orientation.signs 8 0x807370828742804270424081405150218120)) = box36647_5_gram195_run56 := by decide +kernel

private def box36647_5_gram195_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram195_run56.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_5_gram195_run64 : Option (Grid 11) := box36647_5_gram195_run64Rows.map Grid.ofRows
private theorem box36647_5_gram195_run64_eq : (box36647_5_gram195_run56.bind (run row36647Orientation.signs 1 0x8073)) = box36647_5_gram195_run64 := by decide +kernel

private theorem box36647_5_gram195_run : box36647_5_gram191_right.bind (run row36647Orientation.signs 65 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a2656594619498549254915421549562a452a9429542425185a921a942969254a452a9614251429621767465619495649254915471546154956242514051) = box36647_5_gram195_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a2656594619498549254915421549562a452a9429542425185a921a942969254a452a9614251429621767465619495649254915471546154956242514051 box36647_5_gram195_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a2656594619498549254915421549562a452a9429542425185a921a942969254a452a96142514296217674656194 box36647_5_gram195_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a2656594619498549254915421549562a452a9429542425185a921a94296 box36647_5_gram195_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a265659461949854925491542154 box36647_5_gram195_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a9 box36647_5_gram195_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052 box36647_5_gram195_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x807370828742804270424081405150218120821082a974964296927676a5a2656594 box36647_5_gram195_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x807370828742804270424081405150218120 box36647_5_gram195_run56_eq (box36647_5_gram195_run64_eq))))))))

def box36647_5_gram195 : Tree 11 := .close 65 0x807370828742804270424081405150218120821082a974964296927676a5a265659498549254725481542154805495624052a7429542a96140518041502185a981a94296a2656594619498549254915421549562a452a9429542425185a921a942969254a452a9614251429621767465619495649254915471546154956242514051
private theorem box36647_5_gram195_checked : box36647_5_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram191_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram195_run (by decide +kernel)

def box36647_5_gram191 : Tree 11 := .split 27 0x9254956242969254956242969254429692544296925442969254427674964296927676a5a752425185a692a682a621a57465a2659564 4 5 (30814170640721) box36647_5_gram192 box36647_5_gram195
private theorem box36647_5_gram191_checked : box36647_5_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram179_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram191_run box36647_5_gram191_left_eq box36647_5_gram191_right_eq box36647_5_gram192_checked box36647_5_gram195_checked

def box36647_5_gram179 : Tree 11 := .split 4 0xa9649864a4968694 5 6 (171261116067000) box36647_5_gram180 box36647_5_gram191
private theorem box36647_5_gram179_checked : box36647_5_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram178_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram179_run box36647_5_gram179_left_eq box36647_5_gram179_right_eq box36647_5_gram180_checked box36647_5_gram191_checked

private def box36647_5_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram178_right.bind (run row36647Orientation.signs 2 0xa9649564))).map Grid.toRows)
private def box36647_5_gram196_run0 : Option (Grid 11) := box36647_5_gram196_run0Rows.map Grid.ofRows
private theorem box36647_5_gram196_run0_eq : (box36647_5_gram178_right.bind (run row36647Orientation.signs 2 0xa9649564)) = box36647_5_gram196_run0 := by decide +kernel

private theorem box36647_5_gram196_run : box36647_5_gram178_right.bind (run row36647Orientation.signs 2 0xa9649564) = box36647_5_gram196_run0 :=
  box36647_5_gram196_run0_eq

private def box36647_5_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram196_run0 0 0 5 6 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram196_left : Option (Grid 11) := box36647_5_gram196_leftRows.map Grid.ofRows
private theorem box36647_5_gram196_left_eq : splitChild? row36647Orientation.signs box36647_5_gram196_run0 0 0 5 6 (171261116067000) false = box36647_5_gram196_left := by decide +kernel

private def box36647_5_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram196_run0 0 0 5 6 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram196_right : Option (Grid 11) := box36647_5_gram196_rightRows.map Grid.ofRows
private theorem box36647_5_gram196_right_eq : splitChild? row36647Orientation.signs box36647_5_gram196_run0 0 0 5 6 (171261116067000) true = box36647_5_gram196_right := by decide +kernel

private def box36647_5_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram196_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_5_gram197_run0 : Option (Grid 11) := box36647_5_gram197_run0Rows.map Grid.ofRows
private theorem box36647_5_gram197_run0_eq : (box36647_5_gram196_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_5_gram197_run0 := by decide +kernel

private theorem box36647_5_gram197_run : box36647_5_gram196_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_5_gram197_run0 :=
  box36647_5_gram197_run0_eq

private def box36647_5_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram197_run0 0 0 4 5 (30814170640721) false).map Grid.toRows)
private def box36647_5_gram197_left : Option (Grid 11) := box36647_5_gram197_leftRows.map Grid.ofRows
private theorem box36647_5_gram197_left_eq : splitChild? row36647Orientation.signs box36647_5_gram197_run0 0 0 4 5 (30814170640721) false = box36647_5_gram197_left := by decide +kernel

private def box36647_5_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram197_run0 0 0 4 5 (30814170640721) true).map Grid.toRows)
private def box36647_5_gram197_right : Option (Grid 11) := box36647_5_gram197_rightRows.map Grid.ofRows
private theorem box36647_5_gram197_right_eq : splitChild? row36647Orientation.signs box36647_5_gram197_run0 0 0 4 5 (30814170640721) true = box36647_5_gram197_right := by decide +kernel

private def box36647_5_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram197_left.bind (run row36647Orientation.signs 8 0x52646452425121a642656194915442a6a451))).map Grid.toRows)
private def box36647_5_gram198_run0 : Option (Grid 11) := box36647_5_gram198_run0Rows.map Grid.ofRows
private theorem box36647_5_gram198_run0_eq : (box36647_5_gram197_left.bind (run row36647Orientation.signs 8 0x52646452425121a642656194915442a6a451)) = box36647_5_gram198_run0 := by decide +kernel

private def box36647_5_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram198_run0.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_5_gram198_run8 : Option (Grid 11) := box36647_5_gram198_run8Rows.map Grid.ofRows
private theorem box36647_5_gram198_run8_eq : (box36647_5_gram198_run0.bind (run row36647Orientation.signs 1 0x5264)) = box36647_5_gram198_run8 := by decide +kernel

private theorem box36647_5_gram198_run : box36647_5_gram197_left.bind (run row36647Orientation.signs 9 0x52646452425121a642656194915442a6a451) = box36647_5_gram198_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x52646452425121a642656194915442a6a451 box36647_5_gram198_run0_eq (box36647_5_gram198_run8_eq)

def box36647_5_gram198 : Tree 11 := .close 9 0x52646452425121a642656194915442a6a451
private theorem box36647_5_gram198_checked : box36647_5_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram197_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram198_run (by decide +kernel)

private def box36647_5_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram197_right.bind (run row36647Orientation.signs 8 0x5264645242514265429692a1a9619154615221a6619495649154))).map Grid.toRows)
private def box36647_5_gram199_run0 : Option (Grid 11) := box36647_5_gram199_run0Rows.map Grid.ofRows
private theorem box36647_5_gram199_run0_eq : (box36647_5_gram197_right.bind (run row36647Orientation.signs 8 0x5264645242514265429692a1a9619154615221a6619495649154)) = box36647_5_gram199_run0 := by decide +kernel

private def box36647_5_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram199_run0.bind (run row36647Orientation.signs 5 0x52646452425142654296))).map Grid.toRows)
private def box36647_5_gram199_run8 : Option (Grid 11) := box36647_5_gram199_run8Rows.map Grid.ofRows
private theorem box36647_5_gram199_run8_eq : (box36647_5_gram199_run0.bind (run row36647Orientation.signs 5 0x52646452425142654296)) = box36647_5_gram199_run8 := by decide +kernel

private theorem box36647_5_gram199_run : box36647_5_gram197_right.bind (run row36647Orientation.signs 13 0x5264645242514265429692a1a9619154615221a6619495649154) = box36647_5_gram199_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x5264645242514265429692a1a9619154615221a6619495649154 box36647_5_gram199_run0_eq (box36647_5_gram199_run8_eq)

def box36647_5_gram199 : Tree 11 := .close 13 0x5264645242514265429692a1a9619154615221a6619495649154
private theorem box36647_5_gram199_checked : box36647_5_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram197_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram199_run (by decide +kernel)

def box36647_5_gram197 : Tree 11 := .split 3 0x615221a5a265 4 5 (30814170640721) box36647_5_gram198 box36647_5_gram199
private theorem box36647_5_gram197_checked : box36647_5_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram196_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram197_run box36647_5_gram197_left_eq box36647_5_gram197_right_eq box36647_5_gram198_checked box36647_5_gram199_checked

private def box36647_5_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram196_right.bind (run row36647Orientation.signs 7 0x927676a5a752615221a5a2659564))).map Grid.toRows)
private def box36647_5_gram200_run0 : Option (Grid 11) := box36647_5_gram200_run0Rows.map Grid.ofRows
private theorem box36647_5_gram200_run0_eq : (box36647_5_gram196_right.bind (run row36647Orientation.signs 7 0x927676a5a752615221a5a2659564)) = box36647_5_gram200_run0 := by decide +kernel

private theorem box36647_5_gram200_run : box36647_5_gram196_right.bind (run row36647Orientation.signs 7 0x927676a5a752615221a5a2659564) = box36647_5_gram200_run0 :=
  box36647_5_gram200_run0_eq

private def box36647_5_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram200_run0 0 0 4 5 (30814170640721) false).map Grid.toRows)
private def box36647_5_gram200_left : Option (Grid 11) := box36647_5_gram200_leftRows.map Grid.ofRows
private theorem box36647_5_gram200_left_eq : splitChild? row36647Orientation.signs box36647_5_gram200_run0 0 0 4 5 (30814170640721) false = box36647_5_gram200_left := by decide +kernel

private def box36647_5_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram200_run0 0 0 4 5 (30814170640721) true).map Grid.toRows)
private def box36647_5_gram200_right : Option (Grid 11) := box36647_5_gram200_rightRows.map Grid.ofRows
private theorem box36647_5_gram200_right_eq : splitChild? row36647Orientation.signs box36647_5_gram200_run0 0 0 4 5 (30814170640721) true = box36647_5_gram200_right := by decide +kernel

private def box36647_5_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram200_left.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a45264526152654242514296869421949264645242514296219492544251429621769254615242514296217661949154615292a121766194a96495649154a4514051))).map Grid.toRows)
private def box36647_5_gram201_run0 : Option (Grid 11) := box36647_5_gram201_run0Rows.map Grid.ofRows
private theorem box36647_5_gram201_run0_eq : (box36647_5_gram200_left.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a45264526152654242514296869421949264645242514296219492544251429621769254615242514296217661949154615292a121766194a96495649154a4514051)) = box36647_5_gram201_run0 := by decide +kernel

private def box36647_5_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram201_run0.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a452645261526542425142968694219492646452425142962194925442514296217692546152425142962176619491546152))).map Grid.toRows)
private def box36647_5_gram201_run8 : Option (Grid 11) := box36647_5_gram201_run8Rows.map Grid.ofRows
private theorem box36647_5_gram201_run8_eq : (box36647_5_gram201_run0.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a452645261526542425142968694219492646452425142962194925442514296217692546152425142962176619491546152)) = box36647_5_gram201_run8 := by decide +kernel

private def box36647_5_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram201_run8.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a4526452615265424251429686942194926464524251429621949254425142962176))).map Grid.toRows)
private def box36647_5_gram201_run16 : Option (Grid 11) := box36647_5_gram201_run16Rows.map Grid.ofRows
private theorem box36647_5_gram201_run16_eq : (box36647_5_gram201_run8.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a4526452615265424251429686942194926464524251429621949254425142962176)) = box36647_5_gram201_run16 := by decide +kernel

private def box36647_5_gram201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram201_run16.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a45264526152654242514296869421949264))).map Grid.toRows)
private def box36647_5_gram201_run24 : Option (Grid 11) := box36647_5_gram201_run24Rows.map Grid.ofRows
private theorem box36647_5_gram201_run24_eq : (box36647_5_gram201_run16.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a45264526152654242514296869421949264)) = box36647_5_gram201_run24 := by decide +kernel

private def box36647_5_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram201_run24.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a452))).map Grid.toRows)
private def box36647_5_gram201_run32 : Option (Grid 11) := box36647_5_gram201_run32Rows.map Grid.ofRows
private theorem box36647_5_gram201_run32_eq : (box36647_5_gram201_run24.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a452)) = box36647_5_gram201_run32 := by decide +kernel

private def box36647_5_gram201_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram201_run32.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a495))).map Grid.toRows)
private def box36647_5_gram201_run40 : Option (Grid 11) := box36647_5_gram201_run40Rows.map Grid.ofRows
private theorem box36647_5_gram201_run40_eq : (box36647_5_gram201_run32.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a495)) = box36647_5_gram201_run40 := by decide +kernel

private def box36647_5_gram201_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram201_run40.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a961))).map Grid.toRows)
private def box36647_5_gram201_run48 : Option (Grid 11) := box36647_5_gram201_run48Rows.map Grid.ofRows
private theorem box36647_5_gram201_run48_eq : (box36647_5_gram201_run40.bind (run row36647Orientation.signs 8 0xa0988095a065a084508498549054805460524052a961)) = box36647_5_gram201_run48 := by decide +kernel

private def box36647_5_gram201_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram201_run48.bind (run row36647Orientation.signs 3 0xa0988095a065))).map Grid.toRows)
private def box36647_5_gram201_run56 : Option (Grid 11) := box36647_5_gram201_run56Rows.map Grid.ofRows
private theorem box36647_5_gram201_run56_eq : (box36647_5_gram201_run48.bind (run row36647Orientation.signs 3 0xa0988095a065)) = box36647_5_gram201_run56 := by decide +kernel

private theorem box36647_5_gram201_run : box36647_5_gram200_left.bind (run row36647Orientation.signs 59 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a45264526152654242514296869421949264645242514296219492544251429621769254615242514296217661949154615292a121766194a96495649154a4514051) = box36647_5_gram201_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a45264526152654242514296869421949264645242514296219492544251429621769254615242514296217661949154615292a121766194a96495649154a4514051 box36647_5_gram201_run0_eq (run_from_eq row36647Orientation.signs 8 43 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a452645261526542425142968694219492646452425142962194925442514296217692546152425142962176619491546152 box36647_5_gram201_run8_eq (run_from_eq row36647Orientation.signs 8 35 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a4526452615265424251429686942194926464524251429621949254425142962176 box36647_5_gram201_run16_eq (run_from_eq row36647Orientation.signs 8 27 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a45264526152654242514296869421949264 box36647_5_gram201_run24_eq (run_from_eq row36647Orientation.signs 8 19 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a452 box36647_5_gram201_run32_eq (run_from_eq row36647Orientation.signs 8 11 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a495 box36647_5_gram201_run40_eq (run_from_eq row36647Orientation.signs 8 3 0xa0988095a065a084508498549054805460524052a961 box36647_5_gram201_run48_eq (box36647_5_gram201_run56_eq)))))))

def box36647_5_gram201 : Tree 11 := .close 59 0xa0988095a065a084508498549054805460524052a96140518041502185a981a985a64296a4958694a96498649264915421549562a45264526152654242514296869421949264645242514296219492544251429621769254615242514296217661949154615292a121766194a96495649154a4514051
private theorem box36647_5_gram201_checked : box36647_5_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram200_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram201_run (by decide +kernel)

private def box36647_5_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram200_right.bind (run row36647Orientation.signs 8 0x52414296926492542154425121a9429692a1a9619154619495649154))).map Grid.toRows)
private def box36647_5_gram202_run0 : Option (Grid 11) := box36647_5_gram202_run0Rows.map Grid.ofRows
private theorem box36647_5_gram202_run0_eq : (box36647_5_gram200_right.bind (run row36647Orientation.signs 8 0x52414296926492542154425121a9429692a1a9619154619495649154)) = box36647_5_gram202_run0 := by decide +kernel

private def box36647_5_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram202_run0.bind (run row36647Orientation.signs 6 0x524142969264925421544251))).map Grid.toRows)
private def box36647_5_gram202_run8 : Option (Grid 11) := box36647_5_gram202_run8Rows.map Grid.ofRows
private theorem box36647_5_gram202_run8_eq : (box36647_5_gram202_run0.bind (run row36647Orientation.signs 6 0x524142969264925421544251)) = box36647_5_gram202_run8 := by decide +kernel

private theorem box36647_5_gram202_run : box36647_5_gram200_right.bind (run row36647Orientation.signs 14 0x52414296926492542154425121a9429692a1a9619154619495649154) = box36647_5_gram202_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x52414296926492542154425121a9429692a1a9619154619495649154 box36647_5_gram202_run0_eq (box36647_5_gram202_run8_eq)

def box36647_5_gram202 : Tree 11 := .close 14 0x52414296926492542154425121a9429692a1a9619154619495649154
private theorem box36647_5_gram202_checked : box36647_5_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram200_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram202_run (by decide +kernel)

def box36647_5_gram200 : Tree 11 := .split 7 0x927676a5a752615221a5a2659564 4 5 (30814170640721) box36647_5_gram201 box36647_5_gram202
private theorem box36647_5_gram200_checked : box36647_5_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram196_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram200_run box36647_5_gram200_left_eq box36647_5_gram200_right_eq box36647_5_gram201_checked box36647_5_gram202_checked

def box36647_5_gram196 : Tree 11 := .split 2 0xa9649564 5 6 (171261116067000) box36647_5_gram197 box36647_5_gram200
private theorem box36647_5_gram196_checked : box36647_5_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram178_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram196_run box36647_5_gram196_left_eq box36647_5_gram196_right_eq box36647_5_gram197_checked box36647_5_gram200_checked

def box36647_5_gram178 : Tree 11 := .split 0 0x0 4 6 (-171261116067001) box36647_5_gram179 box36647_5_gram196
theorem box36647_5_gram178_checked : box36647_5_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram130_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram178_run box36647_5_gram178_left_eq box36647_5_gram178_right_eq box36647_5_gram179_checked box36647_5_gram196_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
