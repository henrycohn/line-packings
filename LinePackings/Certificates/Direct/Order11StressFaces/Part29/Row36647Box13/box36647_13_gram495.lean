module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_13_gram495_run : box36647_13_gram449_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram449_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram449_right

private def box36647_13_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram449_right 0 0 5 6 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram495_left : Option (Grid 11) := box36647_13_gram495_leftRows.map Grid.ofRows
private theorem box36647_13_gram495_left_eq : splitChild? row36647Orientation.signs box36647_13_gram449_right 0 0 5 6 (125969007956762) false = box36647_13_gram495_left := by decide +kernel

private def box36647_13_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram449_right 0 0 5 6 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram495_right : Option (Grid 11) := box36647_13_gram495_rightRows.map Grid.ofRows
private theorem box36647_13_gram495_right_eq : splitChild? row36647Orientation.signs box36647_13_gram449_right 0 0 5 6 (125969007956762) true = box36647_13_gram495_right := by decide +kernel

private def box36647_13_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram495_left.bind (run row36647Orientation.signs 8 0x61545462645261526542425142a6a465a2652165a45261526542425121a6426561949154615242a6a2659564))).map Grid.toRows)
private def box36647_13_gram496_run0 : Option (Grid 11) := box36647_13_gram496_run0Rows.map Grid.ofRows
private theorem box36647_13_gram496_run0_eq : (box36647_13_gram495_left.bind (run row36647Orientation.signs 8 0x61545462645261526542425142a6a465a2652165a45261526542425121a6426561949154615242a6a2659564)) = box36647_13_gram496_run0 := by decide +kernel

private def box36647_13_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram496_run0.bind (run row36647Orientation.signs 8 0x61545462645261526542425142a6a465a2652165a452615265424251))).map Grid.toRows)
private def box36647_13_gram496_run8 : Option (Grid 11) := box36647_13_gram496_run8Rows.map Grid.ofRows
private theorem box36647_13_gram496_run8_eq : (box36647_13_gram496_run0.bind (run row36647Orientation.signs 8 0x61545462645261526542425142a6a465a2652165a452615265424251)) = box36647_13_gram496_run8 := by decide +kernel

private def box36647_13_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram496_run8.bind (run row36647Orientation.signs 6 0x615454626452615265424251))).map Grid.toRows)
private def box36647_13_gram496_run16 : Option (Grid 11) := box36647_13_gram496_run16Rows.map Grid.ofRows
private theorem box36647_13_gram496_run16_eq : (box36647_13_gram496_run8.bind (run row36647Orientation.signs 6 0x615454626452615265424251)) = box36647_13_gram496_run16 := by decide +kernel

private theorem box36647_13_gram496_run : box36647_13_gram495_left.bind (run row36647Orientation.signs 22 0x61545462645261526542425142a6a465a2652165a45261526542425121a6426561949154615242a6a2659564) = box36647_13_gram496_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x61545462645261526542425142a6a465a2652165a45261526542425121a6426561949154615242a6a2659564 box36647_13_gram496_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x61545462645261526542425142a6a465a2652165a452615265424251 box36647_13_gram496_run8_eq (box36647_13_gram496_run16_eq))

def box36647_13_gram496 : Tree 11 := .close 22 0x61545462645261526542425142a6a465a2652165a45261526542425121a6426561949154615242a6a2659564
private theorem box36647_13_gram496_checked : box36647_13_gram496.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram495_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram496_run (by decide +kernel)

private def box36647_13_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram495_right.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_13_gram497_run0 : Option (Grid 11) := box36647_13_gram497_run0Rows.map Grid.ofRows
private theorem box36647_13_gram497_run0_eq : (box36647_13_gram495_right.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_13_gram497_run0 := by decide +kernel

private theorem box36647_13_gram497_run : box36647_13_gram495_right.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_13_gram497_run0 :=
  box36647_13_gram497_run0_eq

private def box36647_13_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram497_run0 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram497_left : Option (Grid 11) := box36647_13_gram497_leftRows.map Grid.ofRows
private theorem box36647_13_gram497_left_eq : splitChild? row36647Orientation.signs box36647_13_gram497_run0 0 0 4 6 (-163102426405526) false = box36647_13_gram497_left := by decide +kernel

private def box36647_13_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram497_run0 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram497_right : Option (Grid 11) := box36647_13_gram497_rightRows.map Grid.ofRows
private theorem box36647_13_gram497_right_eq : splitChild? row36647Orientation.signs box36647_13_gram497_run0 0 0 4 6 (-163102426405526) true = box36647_13_gram497_right := by decide +kernel

private def box36647_13_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram497_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_13_gram498_run0 : Option (Grid 11) := box36647_13_gram498_run0Rows.map Grid.ofRows
private theorem box36647_13_gram498_run0_eq : (box36647_13_gram497_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_13_gram498_run0 := by decide +kernel

private theorem box36647_13_gram498_run : box36647_13_gram497_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_13_gram498_run0 :=
  box36647_13_gram498_run0_eq

private def box36647_13_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram498_run0 0 0 5 6 (138346814106349) false).map Grid.toRows)
private def box36647_13_gram498_left : Option (Grid 11) := box36647_13_gram498_leftRows.map Grid.ofRows
private theorem box36647_13_gram498_left_eq : splitChild? row36647Orientation.signs box36647_13_gram498_run0 0 0 5 6 (138346814106349) false = box36647_13_gram498_left := by decide +kernel

private def box36647_13_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram498_run0 0 0 5 6 (138346814106349) true).map Grid.toRows)
private def box36647_13_gram498_right : Option (Grid 11) := box36647_13_gram498_rightRows.map Grid.ofRows
private theorem box36647_13_gram498_right_eq : splitChild? row36647Orientation.signs box36647_13_gram498_run0 0 0 5 6 (138346814106349) true = box36647_13_gram498_right := by decide +kernel

private def box36647_13_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram498_left.bind (run row36647Orientation.signs 8 0xa165a1646154a4625462615242a6a4652154a4625462a4526452425142a621a661949154a452425142a621a5a465a2659564))).map Grid.toRows)
private def box36647_13_gram499_run0 : Option (Grid 11) := box36647_13_gram499_run0Rows.map Grid.ofRows
private theorem box36647_13_gram499_run0_eq : (box36647_13_gram498_left.bind (run row36647Orientation.signs 8 0xa165a1646154a4625462615242a6a4652154a4625462a4526452425142a621a661949154a452425142a621a5a465a2659564)) = box36647_13_gram499_run0 := by decide +kernel

private def box36647_13_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram499_run0.bind (run row36647Orientation.signs 8 0xa165a1646154a4625462615242a6a4652154a4625462a4526452425142a621a66194))).map Grid.toRows)
private def box36647_13_gram499_run8 : Option (Grid 11) := box36647_13_gram499_run8Rows.map Grid.ofRows
private theorem box36647_13_gram499_run8_eq : (box36647_13_gram499_run0.bind (run row36647Orientation.signs 8 0xa165a1646154a4625462615242a6a4652154a4625462a4526452425142a621a66194)) = box36647_13_gram499_run8 := by decide +kernel

private def box36647_13_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram499_run8.bind (run row36647Orientation.signs 8 0xa165a1646154a4625462615242a6a4652154))).map Grid.toRows)
private def box36647_13_gram499_run16 : Option (Grid 11) := box36647_13_gram499_run16Rows.map Grid.ofRows
private theorem box36647_13_gram499_run16_eq : (box36647_13_gram499_run8.bind (run row36647Orientation.signs 8 0xa165a1646154a4625462615242a6a4652154)) = box36647_13_gram499_run16 := by decide +kernel

private def box36647_13_gram499_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram499_run16.bind (run row36647Orientation.signs 1 0xa165))).map Grid.toRows)
private def box36647_13_gram499_run24 : Option (Grid 11) := box36647_13_gram499_run24Rows.map Grid.ofRows
private theorem box36647_13_gram499_run24_eq : (box36647_13_gram499_run16.bind (run row36647Orientation.signs 1 0xa165)) = box36647_13_gram499_run24 := by decide +kernel

private theorem box36647_13_gram499_run : box36647_13_gram498_left.bind (run row36647Orientation.signs 25 0xa165a1646154a4625462615242a6a4652154a4625462a4526452425142a621a661949154a452425142a621a5a465a2659564) = box36647_13_gram499_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa165a1646154a4625462615242a6a4652154a4625462a4526452425142a621a661949154a452425142a621a5a465a2659564 box36647_13_gram499_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa165a1646154a4625462615242a6a4652154a4625462a4526452425142a621a66194 box36647_13_gram499_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa165a1646154a4625462615242a6a4652154 box36647_13_gram499_run16_eq (box36647_13_gram499_run24_eq)))

def box36647_13_gram499 : Tree 11 := .close 25 0xa165a1646154a4625462615242a6a4652154a4625462a4526452425142a621a661949154a452425142a621a5a465a2659564
private theorem box36647_13_gram499_checked : box36647_13_gram499.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram498_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram499_run (by decide +kernel)

private def box36647_13_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram498_right.bind (run row36647Orientation.signs 8 0x85a96052a96150617165615242a62154a4528542425121a942a6a964915482a674969276a465a265986495648654a0627652))).map Grid.toRows)
private def box36647_13_gram500_run0 : Option (Grid 11) := box36647_13_gram500_run0Rows.map Grid.ofRows
private theorem box36647_13_gram500_run0_eq : (box36647_13_gram498_right.bind (run row36647Orientation.signs 8 0x85a96052a96150617165615242a62154a4528542425121a942a6a964915482a674969276a465a265986495648654a0627652)) = box36647_13_gram500_run0 := by decide +kernel

private def box36647_13_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram500_run0.bind (run row36647Orientation.signs 8 0x85a96052a96150617165615242a62154a4528542425121a942a6a964915482a67496))).map Grid.toRows)
private def box36647_13_gram500_run8 : Option (Grid 11) := box36647_13_gram500_run8Rows.map Grid.ofRows
private theorem box36647_13_gram500_run8_eq : (box36647_13_gram500_run0.bind (run row36647Orientation.signs 8 0x85a96052a96150617165615242a62154a4528542425121a942a6a964915482a67496)) = box36647_13_gram500_run8 := by decide +kernel

private def box36647_13_gram500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram500_run8.bind (run row36647Orientation.signs 8 0x85a96052a96150617165615242a62154a452))).map Grid.toRows)
private def box36647_13_gram500_run16 : Option (Grid 11) := box36647_13_gram500_run16Rows.map Grid.ofRows
private theorem box36647_13_gram500_run16_eq : (box36647_13_gram500_run8.bind (run row36647Orientation.signs 8 0x85a96052a96150617165615242a62154a452)) = box36647_13_gram500_run16 := by decide +kernel

private def box36647_13_gram500_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram500_run16.bind (run row36647Orientation.signs 1 0x85a9))).map Grid.toRows)
private def box36647_13_gram500_run24 : Option (Grid 11) := box36647_13_gram500_run24Rows.map Grid.ofRows
private theorem box36647_13_gram500_run24_eq : (box36647_13_gram500_run16.bind (run row36647Orientation.signs 1 0x85a9)) = box36647_13_gram500_run24 := by decide +kernel

private theorem box36647_13_gram500_run : box36647_13_gram498_right.bind (run row36647Orientation.signs 25 0x85a96052a96150617165615242a62154a4528542425121a942a6a964915482a674969276a465a265986495648654a0627652) = box36647_13_gram500_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x85a96052a96150617165615242a62154a4528542425121a942a6a964915482a674969276a465a265986495648654a0627652 box36647_13_gram500_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x85a96052a96150617165615242a62154a4528542425121a942a6a964915482a67496 box36647_13_gram500_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x85a96052a96150617165615242a62154a452 box36647_13_gram500_run16_eq (box36647_13_gram500_run24_eq)))

private def box36647_13_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram500_run24 0 0 4 5 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram500_left : Option (Grid 11) := box36647_13_gram500_leftRows.map Grid.ofRows
private theorem box36647_13_gram500_left_eq : splitChild? row36647Orientation.signs box36647_13_gram500_run24 0 0 4 5 (64079977208826) false = box36647_13_gram500_left := by decide +kernel

private def box36647_13_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram500_run24 0 0 4 5 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram500_right : Option (Grid 11) := box36647_13_gram500_rightRows.map Grid.ofRows
private theorem box36647_13_gram500_right_eq : splitChild? row36647Orientation.signs box36647_13_gram500_run24 0 0 4 5 (64079977208826) true = box36647_13_gram500_right := by decide +kernel

private def box36647_13_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram500_left.bind (run row36647Orientation.signs 3 0x526464524251))).map Grid.toRows)
private def box36647_13_gram501_run0 : Option (Grid 11) := box36647_13_gram501_run0Rows.map Grid.ofRows
private theorem box36647_13_gram501_run0_eq : (box36647_13_gram500_left.bind (run row36647Orientation.signs 3 0x526464524251)) = box36647_13_gram501_run0 := by decide +kernel

private theorem box36647_13_gram501_run : box36647_13_gram500_left.bind (run row36647Orientation.signs 3 0x526464524251) = box36647_13_gram501_run0 :=
  box36647_13_gram501_run0_eq

def box36647_13_gram501 : Tree 11 := .close 3 0x526464524251
private theorem box36647_13_gram501_checked : box36647_13_gram501.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram500_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram501_run (by decide +kernel)

private def box36647_13_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram500_right.bind (run row36647Orientation.signs 8 0xa210a265a16561542154a083a09280925462906264526152605298426542a34290615061905182a9429692767694619492649164985492548254915421544372a462954274514251))).map Grid.toRows)
private def box36647_13_gram502_run0 : Option (Grid 11) := box36647_13_gram502_run0Rows.map Grid.ofRows
private theorem box36647_13_gram502_run0_eq : (box36647_13_gram500_right.bind (run row36647Orientation.signs 8 0xa210a265a16561542154a083a09280925462906264526152605298426542a34290615061905182a9429692767694619492649164985492548254915421544372a462954274514251)) = box36647_13_gram502_run0 := by decide +kernel

private def box36647_13_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram502_run0.bind (run row36647Orientation.signs 8 0xa210a265a16561542154a083a09280925462906264526152605298426542a34290615061905182a942969276769461949264916498549254))).map Grid.toRows)
private def box36647_13_gram502_run8 : Option (Grid 11) := box36647_13_gram502_run8Rows.map Grid.ofRows
private theorem box36647_13_gram502_run8_eq : (box36647_13_gram502_run0.bind (run row36647Orientation.signs 8 0xa210a265a16561542154a083a09280925462906264526152605298426542a34290615061905182a942969276769461949264916498549254)) = box36647_13_gram502_run8 := by decide +kernel

private def box36647_13_gram502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram502_run8.bind (run row36647Orientation.signs 8 0xa210a265a16561542154a083a09280925462906264526152605298426542a34290615061905182a9))).map Grid.toRows)
private def box36647_13_gram502_run16 : Option (Grid 11) := box36647_13_gram502_run16Rows.map Grid.ofRows
private theorem box36647_13_gram502_run16_eq : (box36647_13_gram502_run8.bind (run row36647Orientation.signs 8 0xa210a265a16561542154a083a09280925462906264526152605298426542a34290615061905182a9)) = box36647_13_gram502_run16 := by decide +kernel

private def box36647_13_gram502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram502_run16.bind (run row36647Orientation.signs 8 0xa210a265a16561542154a083a09280925462906264526152))).map Grid.toRows)
private def box36647_13_gram502_run24 : Option (Grid 11) := box36647_13_gram502_run24Rows.map Grid.ofRows
private theorem box36647_13_gram502_run24_eq : (box36647_13_gram502_run16.bind (run row36647Orientation.signs 8 0xa210a265a16561542154a083a09280925462906264526152)) = box36647_13_gram502_run24 := by decide +kernel

private def box36647_13_gram502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram502_run24.bind (run row36647Orientation.signs 4 0xa210a265a1656154))).map Grid.toRows)
private def box36647_13_gram502_run32 : Option (Grid 11) := box36647_13_gram502_run32Rows.map Grid.ofRows
private theorem box36647_13_gram502_run32_eq : (box36647_13_gram502_run24.bind (run row36647Orientation.signs 4 0xa210a265a1656154)) = box36647_13_gram502_run32 := by decide +kernel

private theorem box36647_13_gram502_run : box36647_13_gram500_right.bind (run row36647Orientation.signs 36 0xa210a265a16561542154a083a09280925462906264526152605298426542a34290615061905182a9429692767694619492649164985492548254915421544372a462954274514251) = box36647_13_gram502_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa210a265a16561542154a083a09280925462906264526152605298426542a34290615061905182a9429692767694619492649164985492548254915421544372a462954274514251 box36647_13_gram502_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa210a265a16561542154a083a09280925462906264526152605298426542a34290615061905182a942969276769461949264916498549254 box36647_13_gram502_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa210a265a16561542154a083a09280925462906264526152605298426542a34290615061905182a9 box36647_13_gram502_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa210a265a16561542154a083a09280925462906264526152 box36647_13_gram502_run24_eq (box36647_13_gram502_run32_eq))))

def box36647_13_gram502 : Tree 11 := .close 36 0xa210a265a16561542154a083a09280925462906264526152605298426542a34290615061905182a9429692767694619492649164985492548254915421544372a462954274514251
private theorem box36647_13_gram502_checked : box36647_13_gram502.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram500_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram502_run (by decide +kernel)

def box36647_13_gram500 : Tree 11 := .split 25 0x85a96052a96150617165615242a62154a4528542425121a942a6a964915482a674969276a465a265986495648654a0627652 4 5 (64079977208826) box36647_13_gram501 box36647_13_gram502
private theorem box36647_13_gram500_checked : box36647_13_gram500.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram498_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram500_run box36647_13_gram500_left_eq box36647_13_gram500_right_eq box36647_13_gram501_checked box36647_13_gram502_checked

def box36647_13_gram498 : Tree 11 := .split 1 0xa496 5 6 (138346814106349) box36647_13_gram499 box36647_13_gram500
private theorem box36647_13_gram498_checked : box36647_13_gram498.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram497_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram498_run box36647_13_gram498_left_eq box36647_13_gram498_right_eq box36647_13_gram499_checked box36647_13_gram500_checked

private def box36647_13_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram497_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915454626542425121a642656194915442a69564))).map Grid.toRows)
private def box36647_13_gram503_run0 : Option (Grid 11) := box36647_13_gram503_run0Rows.map Grid.ofRows
private theorem box36647_13_gram503_run0_eq : (box36647_13_gram497_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915454626542425121a642656194915442a69564)) = box36647_13_gram503_run0 := by decide +kernel

private def box36647_13_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram503_run0.bind (run row36647Orientation.signs 7 0x6542425121a64265619491545462))).map Grid.toRows)
private def box36647_13_gram503_run8 : Option (Grid 11) := box36647_13_gram503_run8Rows.map Grid.ofRows
private theorem box36647_13_gram503_run8_eq : (box36647_13_gram503_run0.bind (run row36647Orientation.signs 7 0x6542425121a64265619491545462)) = box36647_13_gram503_run8 := by decide +kernel

private theorem box36647_13_gram503_run : box36647_13_gram497_right.bind (run row36647Orientation.signs 15 0x6542425121a642656194915454626542425121a642656194915442a69564) = box36647_13_gram503_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x6542425121a642656194915454626542425121a642656194915442a69564 box36647_13_gram503_run0_eq (box36647_13_gram503_run8_eq)

def box36647_13_gram503 : Tree 11 := .close 15 0x6542425121a642656194915454626542425121a642656194915442a69564
private theorem box36647_13_gram503_checked : box36647_13_gram503.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram497_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram503_run (by decide +kernel)

def box36647_13_gram497 : Tree 11 := .split 3 0x615221a5a265 4 6 (-163102426405526) box36647_13_gram498 box36647_13_gram503
private theorem box36647_13_gram497_checked : box36647_13_gram497.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram495_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram497_run box36647_13_gram497_left_eq box36647_13_gram497_right_eq box36647_13_gram498_checked box36647_13_gram503_checked

def box36647_13_gram495 : Tree 11 := .split 0 0x0 5 6 (125969007956762) box36647_13_gram496 box36647_13_gram497
theorem box36647_13_gram495_checked : box36647_13_gram495.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram449_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram495_run box36647_13_gram495_left_eq box36647_13_gram495_right_eq box36647_13_gram496_checked box36647_13_gram497_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
