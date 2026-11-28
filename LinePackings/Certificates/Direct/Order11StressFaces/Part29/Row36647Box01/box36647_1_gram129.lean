module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram61_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_1_gram129_run0 : Option (Grid 11) := box36647_1_gram129_run0Rows.map Grid.ofRows
private theorem box36647_1_gram129_run0_eq : (box36647_1_gram61_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_1_gram129_run0 := by decide +kernel

private theorem box36647_1_gram129_run : box36647_1_gram61_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_1_gram129_run0 :=
  box36647_1_gram129_run0_eq

private def box36647_1_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram129_run0 0 0 5 6 (143241407212878) false).map Grid.toRows)
private def box36647_1_gram129_left : Option (Grid 11) := box36647_1_gram129_leftRows.map Grid.ofRows
private theorem box36647_1_gram129_left_eq : splitChild? row36647Orientation.signs box36647_1_gram129_run0 0 0 5 6 (143241407212878) false = box36647_1_gram129_left := by decide +kernel

private def box36647_1_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram129_run0 0 0 5 6 (143241407212878) true).map Grid.toRows)
private def box36647_1_gram129_right : Option (Grid 11) := box36647_1_gram129_rightRows.map Grid.ofRows
private theorem box36647_1_gram129_right_eq : splitChild? row36647Orientation.signs box36647_1_gram129_run0 0 0 5 6 (143241407212878) true = box36647_1_gram129_right := by decide +kernel

private def box36647_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram129_left.bind (run row36647Orientation.signs 7 0xa45221a64265615242a621a5a265))).map Grid.toRows)
private def box36647_1_gram130_run0 : Option (Grid 11) := box36647_1_gram130_run0Rows.map Grid.ofRows
private theorem box36647_1_gram130_run0_eq : (box36647_1_gram129_left.bind (run row36647Orientation.signs 7 0xa45221a64265615242a621a5a265)) = box36647_1_gram130_run0 := by decide +kernel

private theorem box36647_1_gram130_run : box36647_1_gram129_left.bind (run row36647Orientation.signs 7 0xa45221a64265615242a621a5a265) = box36647_1_gram130_run0 :=
  box36647_1_gram130_run0_eq

private def box36647_1_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram130_run0 0 0 4 5 (13651265089218) false).map Grid.toRows)
private def box36647_1_gram130_left : Option (Grid 11) := box36647_1_gram130_leftRows.map Grid.ofRows
private theorem box36647_1_gram130_left_eq : splitChild? row36647Orientation.signs box36647_1_gram130_run0 0 0 4 5 (13651265089218) false = box36647_1_gram130_left := by decide +kernel

private def box36647_1_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram130_run0 0 0 4 5 (13651265089218) true).map Grid.toRows)
private def box36647_1_gram130_right : Option (Grid 11) := box36647_1_gram130_rightRows.map Grid.ofRows
private theorem box36647_1_gram130_right_eq : splitChild? row36647Orientation.signs box36647_1_gram130_run0 0 0 4 5 (13651265089218) true = box36647_1_gram130_right := by decide +kernel

private def box36647_1_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram130_left.bind (run row36647Orientation.signs 8 0x405150213120216586a48194619491649154615221a6a4656194956491544251))).map Grid.toRows)
private def box36647_1_gram131_run0 : Option (Grid 11) := box36647_1_gram131_run0Rows.map Grid.ofRows
private theorem box36647_1_gram131_run0_eq : (box36647_1_gram130_left.bind (run row36647Orientation.signs 8 0x405150213120216586a48194619491649154615221a6a4656194956491544251)) = box36647_1_gram131_run0 := by decide +kernel

private def box36647_1_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram131_run0.bind (run row36647Orientation.signs 8 0x405150213120216586a4819461949164))).map Grid.toRows)
private def box36647_1_gram131_run8 : Option (Grid 11) := box36647_1_gram131_run8Rows.map Grid.ofRows
private theorem box36647_1_gram131_run8_eq : (box36647_1_gram131_run0.bind (run row36647Orientation.signs 8 0x405150213120216586a4819461949164)) = box36647_1_gram131_run8 := by decide +kernel

private theorem box36647_1_gram131_run : box36647_1_gram130_left.bind (run row36647Orientation.signs 16 0x405150213120216586a48194619491649154615221a6a4656194956491544251) = box36647_1_gram131_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x405150213120216586a48194619491649154615221a6a4656194956491544251 box36647_1_gram131_run0_eq (box36647_1_gram131_run8_eq)

private def box36647_1_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram131_run8 0 0 4 6 (-117323378788146) false).map Grid.toRows)
private def box36647_1_gram131_left : Option (Grid 11) := box36647_1_gram131_leftRows.map Grid.ofRows
private theorem box36647_1_gram131_left_eq : splitChild? row36647Orientation.signs box36647_1_gram131_run8 0 0 4 6 (-117323378788146) false = box36647_1_gram131_left := by decide +kernel

private def box36647_1_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram131_run8 0 0 4 6 (-117323378788146) true).map Grid.toRows)
private def box36647_1_gram131_right : Option (Grid 11) := box36647_1_gram131_rightRows.map Grid.ofRows
private theorem box36647_1_gram131_right_eq : splitChild? row36647Orientation.signs box36647_1_gram131_run8 0 0 4 6 (-117323378788146) true = box36647_1_gram131_right := by decide +kernel

private def box36647_1_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram131_left.bind (run row36647Orientation.signs 8 0xa970a960a750a0989075a065a084708387925062605250614061904160418210809692864065a96498648164605286a1a4615061904160418230321082a691648164925461524051502131203210216561949564))).map Grid.toRows)
private def box36647_1_gram132_run0 : Option (Grid 11) := box36647_1_gram132_run0Rows.map Grid.ofRows
private theorem box36647_1_gram132_run0_eq : (box36647_1_gram131_left.bind (run row36647Orientation.signs 8 0xa970a960a750a0989075a065a084708387925062605250614061904160418210809692864065a96498648164605286a1a4615061904160418230321082a691648164925461524051502131203210216561949564)) = box36647_1_gram132_run0 := by decide +kernel

private def box36647_1_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram132_run0.bind (run row36647Orientation.signs 8 0xa970a960a750a0989075a065a084708387925062605250614061904160418210809692864065a96498648164605286a1a4615061904160418230321082a6916481649254))).map Grid.toRows)
private def box36647_1_gram132_run8 : Option (Grid 11) := box36647_1_gram132_run8Rows.map Grid.ofRows
private theorem box36647_1_gram132_run8_eq : (box36647_1_gram132_run0.bind (run row36647Orientation.signs 8 0xa970a960a750a0989075a065a084708387925062605250614061904160418210809692864065a96498648164605286a1a4615061904160418230321082a6916481649254)) = box36647_1_gram132_run8 := by decide +kernel

private def box36647_1_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram132_run8.bind (run row36647Orientation.signs 8 0xa970a960a750a0989075a065a084708387925062605250614061904160418210809692864065a96498648164605286a1a4615061))).map Grid.toRows)
private def box36647_1_gram132_run16 : Option (Grid 11) := box36647_1_gram132_run16Rows.map Grid.ofRows
private theorem box36647_1_gram132_run16_eq : (box36647_1_gram132_run8.bind (run row36647Orientation.signs 8 0xa970a960a750a0989075a065a084708387925062605250614061904160418210809692864065a96498648164605286a1a4615061)) = box36647_1_gram132_run16 := by decide +kernel

private def box36647_1_gram132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram132_run16.bind (run row36647Orientation.signs 8 0xa970a960a750a0989075a065a08470838792506260525061406190416041821080969286))).map Grid.toRows)
private def box36647_1_gram132_run24 : Option (Grid 11) := box36647_1_gram132_run24Rows.map Grid.ofRows
private theorem box36647_1_gram132_run24_eq : (box36647_1_gram132_run16.bind (run row36647Orientation.signs 8 0xa970a960a750a0989075a065a08470838792506260525061406190416041821080969286)) = box36647_1_gram132_run24 := by decide +kernel

private def box36647_1_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram132_run24.bind (run row36647Orientation.signs 8 0xa970a960a750a0989075a065a084708387925062))).map Grid.toRows)
private def box36647_1_gram132_run32 : Option (Grid 11) := box36647_1_gram132_run32Rows.map Grid.ofRows
private theorem box36647_1_gram132_run32_eq : (box36647_1_gram132_run24.bind (run row36647Orientation.signs 8 0xa970a960a750a0989075a065a084708387925062)) = box36647_1_gram132_run32 := by decide +kernel

private def box36647_1_gram132_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram132_run32.bind (run row36647Orientation.signs 2 0xa970a960))).map Grid.toRows)
private def box36647_1_gram132_run40 : Option (Grid 11) := box36647_1_gram132_run40Rows.map Grid.ofRows
private theorem box36647_1_gram132_run40_eq : (box36647_1_gram132_run32.bind (run row36647Orientation.signs 2 0xa970a960)) = box36647_1_gram132_run40 := by decide +kernel

private theorem box36647_1_gram132_run : box36647_1_gram131_left.bind (run row36647Orientation.signs 42 0xa970a960a750a0989075a065a084708387925062605250614061904160418210809692864065a96498648164605286a1a4615061904160418230321082a691648164925461524051502131203210216561949564) = box36647_1_gram132_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0xa970a960a750a0989075a065a084708387925062605250614061904160418210809692864065a96498648164605286a1a4615061904160418230321082a691648164925461524051502131203210216561949564 box36647_1_gram132_run0_eq (run_from_eq row36647Orientation.signs 8 26 0xa970a960a750a0989075a065a084708387925062605250614061904160418210809692864065a96498648164605286a1a4615061904160418230321082a6916481649254 box36647_1_gram132_run8_eq (run_from_eq row36647Orientation.signs 8 18 0xa970a960a750a0989075a065a084708387925062605250614061904160418210809692864065a96498648164605286a1a4615061 box36647_1_gram132_run16_eq (run_from_eq row36647Orientation.signs 8 10 0xa970a960a750a0989075a065a08470838792506260525061406190416041821080969286 box36647_1_gram132_run24_eq (run_from_eq row36647Orientation.signs 8 2 0xa970a960a750a0989075a065a084708387925062 box36647_1_gram132_run32_eq (box36647_1_gram132_run40_eq)))))

def box36647_1_gram132 : Tree 11 := .close 42 0xa970a960a750a0989075a065a084708387925062605250614061904160418210809692864065a96498648164605286a1a4615061904160418230321082a691648164925461524051502131203210216561949564
private theorem box36647_1_gram132_checked : box36647_1_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram131_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram132_run (by decide +kernel)

private def box36647_1_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram131_right.bind (run row36647Orientation.signs 8 0x641060545062605250614051604150212165619461526542))).map Grid.toRows)
private def box36647_1_gram133_run0 : Option (Grid 11) := box36647_1_gram133_run0Rows.map Grid.ofRows
private theorem box36647_1_gram133_run0_eq : (box36647_1_gram131_right.bind (run row36647Orientation.signs 8 0x641060545062605250614051604150212165619461526542)) = box36647_1_gram133_run0 := by decide +kernel

private def box36647_1_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram133_run0.bind (run row36647Orientation.signs 4 0x6410605450626052))).map Grid.toRows)
private def box36647_1_gram133_run8 : Option (Grid 11) := box36647_1_gram133_run8Rows.map Grid.ofRows
private theorem box36647_1_gram133_run8_eq : (box36647_1_gram133_run0.bind (run row36647Orientation.signs 4 0x6410605450626052)) = box36647_1_gram133_run8 := by decide +kernel

private theorem box36647_1_gram133_run : box36647_1_gram131_right.bind (run row36647Orientation.signs 12 0x641060545062605250614051604150212165619461526542) = box36647_1_gram133_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x641060545062605250614051604150212165619461526542 box36647_1_gram133_run0_eq (box36647_1_gram133_run8_eq)

def box36647_1_gram133 : Tree 11 := .close 12 0x641060545062605250614051604150212165619461526542
private theorem box36647_1_gram133_checked : box36647_1_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram131_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram133_run (by decide +kernel)

def box36647_1_gram131 : Tree 11 := .split 16 0x405150213120216586a48194619491649154615221a6a4656194956491544251 4 6 (-117323378788146) box36647_1_gram132 box36647_1_gram133
private theorem box36647_1_gram131_checked : box36647_1_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram130_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram131_run box36647_1_gram131_left_eq box36647_1_gram131_right_eq box36647_1_gram132_checked box36647_1_gram133_checked

private def box36647_1_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram130_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_1_gram134_run0 : Option (Grid 11) := box36647_1_gram134_run0Rows.map Grid.ofRows
private theorem box36647_1_gram134_run0_eq : (box36647_1_gram130_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_1_gram134_run0 := by decide +kernel

private theorem box36647_1_gram134_run : box36647_1_gram130_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_1_gram134_run0 :=
  box36647_1_gram134_run0_eq

def box36647_1_gram134 : Tree 11 := .close 2 0x65424251
private theorem box36647_1_gram134_checked : box36647_1_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram130_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram134_run (by decide +kernel)

def box36647_1_gram130 : Tree 11 := .split 7 0xa45221a64265615242a621a5a265 4 5 (13651265089218) box36647_1_gram131 box36647_1_gram134
private theorem box36647_1_gram130_checked : box36647_1_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram129_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram130_run box36647_1_gram130_left_eq box36647_1_gram130_right_eq box36647_1_gram131_checked box36647_1_gram134_checked

private def box36647_1_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram129_right.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
private def box36647_1_gram135_run0 : Option (Grid 11) := box36647_1_gram135_run0Rows.map Grid.ofRows
private theorem box36647_1_gram135_run0_eq : (box36647_1_gram129_right.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_1_gram135_run0 := by decide +kernel

private theorem box36647_1_gram135_run : box36647_1_gram129_right.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_1_gram135_run0 :=
  box36647_1_gram135_run0_eq

private def box36647_1_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram135_run0 0 0 4 5 (13651265089218) false).map Grid.toRows)
private def box36647_1_gram135_left : Option (Grid 11) := box36647_1_gram135_leftRows.map Grid.ofRows
private theorem box36647_1_gram135_left_eq : splitChild? row36647Orientation.signs box36647_1_gram135_run0 0 0 4 5 (13651265089218) false = box36647_1_gram135_left := by decide +kernel

private def box36647_1_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram135_run0 0 0 4 5 (13651265089218) true).map Grid.toRows)
private def box36647_1_gram135_right : Option (Grid 11) := box36647_1_gram135_rightRows.map Grid.ofRows
private theorem box36647_1_gram135_right_eq : splitChild? row36647Orientation.signs box36647_1_gram135_run0 0 0 4 5 (13651265089218) true = box36647_1_gram135_right := by decide +kernel

private def box36647_1_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram135_left.bind (run row36647Orientation.signs 5 0x42a6a465a45142515041))).map Grid.toRows)
private def box36647_1_gram136_run0 : Option (Grid 11) := box36647_1_gram136_run0Rows.map Grid.ofRows
private theorem box36647_1_gram136_run0_eq : (box36647_1_gram135_left.bind (run row36647Orientation.signs 5 0x42a6a465a45142515041)) = box36647_1_gram136_run0 := by decide +kernel

private theorem box36647_1_gram136_run : box36647_1_gram135_left.bind (run row36647Orientation.signs 5 0x42a6a465a45142515041) = box36647_1_gram136_run0 :=
  box36647_1_gram136_run0_eq

private def box36647_1_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram136_run0 0 0 5 6 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram136_left : Option (Grid 11) := box36647_1_gram136_leftRows.map Grid.ofRows
private theorem box36647_1_gram136_left_eq : splitChild? row36647Orientation.signs box36647_1_gram136_run0 0 0 5 6 (169159435637610) false = box36647_1_gram136_left := by decide +kernel

private def box36647_1_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram136_run0 0 0 5 6 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram136_right : Option (Grid 11) := box36647_1_gram136_rightRows.map Grid.ofRows
private theorem box36647_1_gram136_right_eq : splitChild? row36647Orientation.signs box36647_1_gram136_run0 0 0 5 6 (169159435637610) true = box36647_1_gram136_right := by decide +kernel

private def box36647_1_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram136_left.bind (run row36647Orientation.signs 8 0x654242104051215450424051426550626052))).map Grid.toRows)
private def box36647_1_gram137_run0 : Option (Grid 11) := box36647_1_gram137_run0Rows.map Grid.ofRows
private theorem box36647_1_gram137_run0_eq : (box36647_1_gram136_left.bind (run row36647Orientation.signs 8 0x654242104051215450424051426550626052)) = box36647_1_gram137_run0 := by decide +kernel

private def box36647_1_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram137_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_1_gram137_run8 : Option (Grid 11) := box36647_1_gram137_run8Rows.map Grid.ofRows
private theorem box36647_1_gram137_run8_eq : (box36647_1_gram137_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_1_gram137_run8 := by decide +kernel

private theorem box36647_1_gram137_run : box36647_1_gram136_left.bind (run row36647Orientation.signs 9 0x654242104051215450424051426550626052) = box36647_1_gram137_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x654242104051215450424051426550626052 box36647_1_gram137_run0_eq (box36647_1_gram137_run8_eq)

def box36647_1_gram137 : Tree 11 := .close 9 0x654242104051215450424051426550626052
private theorem box36647_1_gram137_checked : box36647_1_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram136_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram137_run (by decide +kernel)

private def box36647_1_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram136_right.bind (run row36647Orientation.signs 5 0x50626052426550626052))).map Grid.toRows)
private def box36647_1_gram138_run0 : Option (Grid 11) := box36647_1_gram138_run0Rows.map Grid.ofRows
private theorem box36647_1_gram138_run0_eq : (box36647_1_gram136_right.bind (run row36647Orientation.signs 5 0x50626052426550626052)) = box36647_1_gram138_run0 := by decide +kernel

private theorem box36647_1_gram138_run : box36647_1_gram136_right.bind (run row36647Orientation.signs 5 0x50626052426550626052) = box36647_1_gram138_run0 :=
  box36647_1_gram138_run0_eq

private def box36647_1_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram138_run0 0 0 4 6 (-122583014003792) false).map Grid.toRows)
private def box36647_1_gram138_left : Option (Grid 11) := box36647_1_gram138_leftRows.map Grid.ofRows
private theorem box36647_1_gram138_left_eq : splitChild? row36647Orientation.signs box36647_1_gram138_run0 0 0 4 6 (-122583014003792) false = box36647_1_gram138_left := by decide +kernel

private def box36647_1_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram138_run0 0 0 4 6 (-122583014003792) true).map Grid.toRows)
private def box36647_1_gram138_right : Option (Grid 11) := box36647_1_gram138_rightRows.map Grid.ofRows
private theorem box36647_1_gram138_right_eq : splitChild? row36647Orientation.signs box36647_1_gram138_run0 0 0 4 6 (-122583014003792) true = box36647_1_gram138_right := by decide +kernel

private theorem box36647_1_gram139_run : box36647_1_gram138_left.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram138_left :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram138_left

private def box36647_1_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram138_left 0 0 4 5 (692250876852) false).map Grid.toRows)
private def box36647_1_gram139_left : Option (Grid 11) := box36647_1_gram139_leftRows.map Grid.ofRows
private theorem box36647_1_gram139_left_eq : splitChild? row36647Orientation.signs box36647_1_gram138_left 0 0 4 5 (692250876852) false = box36647_1_gram139_left := by decide +kernel

private def box36647_1_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram138_left 0 0 4 5 (692250876852) true).map Grid.toRows)
private def box36647_1_gram139_right : Option (Grid 11) := box36647_1_gram139_rightRows.map Grid.ofRows
private theorem box36647_1_gram139_right_eq : splitChild? row36647Orientation.signs box36647_1_gram138_left 0 0 4 5 (692250876852) true = box36647_1_gram139_right := by decide +kernel

private def box36647_1_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram139_left.bind (run row36647Orientation.signs 8 0x54624210426521544052425140515041))).map Grid.toRows)
private def box36647_1_gram140_run0 : Option (Grid 11) := box36647_1_gram140_run0Rows.map Grid.ofRows
private theorem box36647_1_gram140_run0_eq : (box36647_1_gram139_left.bind (run row36647Orientation.signs 8 0x54624210426521544052425140515041)) = box36647_1_gram140_run0 := by decide +kernel

private theorem box36647_1_gram140_run : box36647_1_gram139_left.bind (run row36647Orientation.signs 8 0x54624210426521544052425140515041) = box36647_1_gram140_run0 :=
  box36647_1_gram140_run0_eq

def box36647_1_gram140 : Tree 11 := .close 8 0x54624210426521544052425140515041
private theorem box36647_1_gram140_checked : box36647_1_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram139_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram140_run (by decide +kernel)

private def box36647_1_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram139_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_1_gram141_run0 : Option (Grid 11) := box36647_1_gram141_run0Rows.map Grid.ofRows
private theorem box36647_1_gram141_run0_eq : (box36647_1_gram139_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_1_gram141_run0 := by decide +kernel

private theorem box36647_1_gram141_run : box36647_1_gram139_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_1_gram141_run0 :=
  box36647_1_gram141_run0_eq

def box36647_1_gram141 : Tree 11 := .close 2 0x65424251
private theorem box36647_1_gram141_checked : box36647_1_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram139_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram141_run (by decide +kernel)

def box36647_1_gram139 : Tree 11 := .split 0 0x0 4 5 (692250876852) box36647_1_gram140 box36647_1_gram141
private theorem box36647_1_gram139_checked : box36647_1_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram138_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram139_run box36647_1_gram139_left_eq box36647_1_gram139_right_eq box36647_1_gram140_checked box36647_1_gram141_checked

private def box36647_1_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram138_right.bind (run row36647Orientation.signs 3 0x654242515462))).map Grid.toRows)
private def box36647_1_gram142_run0 : Option (Grid 11) := box36647_1_gram142_run0Rows.map Grid.ofRows
private theorem box36647_1_gram142_run0_eq : (box36647_1_gram138_right.bind (run row36647Orientation.signs 3 0x654242515462)) = box36647_1_gram142_run0 := by decide +kernel

private theorem box36647_1_gram142_run : box36647_1_gram138_right.bind (run row36647Orientation.signs 3 0x654242515462) = box36647_1_gram142_run0 :=
  box36647_1_gram142_run0_eq

def box36647_1_gram142 : Tree 11 := .close 3 0x654242515462
private theorem box36647_1_gram142_checked : box36647_1_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram138_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram142_run (by decide +kernel)

def box36647_1_gram138 : Tree 11 := .split 5 0x50626052426550626052 4 6 (-122583014003792) box36647_1_gram139 box36647_1_gram142
private theorem box36647_1_gram138_checked : box36647_1_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram136_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram138_run box36647_1_gram138_left_eq box36647_1_gram138_right_eq box36647_1_gram139_checked box36647_1_gram142_checked

def box36647_1_gram136 : Tree 11 := .split 5 0x42a6a465a45142515041 5 6 (169159435637610) box36647_1_gram137 box36647_1_gram138
private theorem box36647_1_gram136_checked : box36647_1_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram135_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram136_run box36647_1_gram136_left_eq box36647_1_gram136_right_eq box36647_1_gram137_checked box36647_1_gram138_checked

private def box36647_1_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram135_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_1_gram143_run0 : Option (Grid 11) := box36647_1_gram143_run0Rows.map Grid.ofRows
private theorem box36647_1_gram143_run0_eq : (box36647_1_gram135_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_1_gram143_run0 := by decide +kernel

private theorem box36647_1_gram143_run : box36647_1_gram135_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_1_gram143_run0 :=
  box36647_1_gram143_run0_eq

private def box36647_1_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram143_run0 0 0 4 6 (-117323378788146) false).map Grid.toRows)
private def box36647_1_gram143_left : Option (Grid 11) := box36647_1_gram143_leftRows.map Grid.ofRows
private theorem box36647_1_gram143_left_eq : splitChild? row36647Orientation.signs box36647_1_gram143_run0 0 0 4 6 (-117323378788146) false = box36647_1_gram143_left := by decide +kernel

private def box36647_1_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram143_run0 0 0 4 6 (-117323378788146) true).map Grid.toRows)
private def box36647_1_gram143_right : Option (Grid 11) := box36647_1_gram143_rightRows.map Grid.ofRows
private theorem box36647_1_gram143_right_eq : splitChild? row36647Orientation.signs box36647_1_gram143_run0 0 0 4 6 (-117323378788146) true = box36647_1_gram143_right := by decide +kernel

private theorem box36647_1_gram144_run : box36647_1_gram143_left.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram143_left :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram143_left

private def box36647_1_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram143_left 0 0 5 6 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram144_left : Option (Grid 11) := box36647_1_gram144_leftRows.map Grid.ofRows
private theorem box36647_1_gram144_left_eq : splitChild? row36647Orientation.signs box36647_1_gram143_left 0 0 5 6 (169159435637610) false = box36647_1_gram144_left := by decide +kernel

private def box36647_1_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram143_left 0 0 5 6 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram144_right : Option (Grid 11) := box36647_1_gram144_rightRows.map Grid.ofRows
private theorem box36647_1_gram144_right_eq : splitChild? row36647Orientation.signs box36647_1_gram143_left 0 0 5 6 (169159435637610) true = box36647_1_gram144_right := by decide +kernel

private def box36647_1_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram144_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265))).map Grid.toRows)
private def box36647_1_gram145_run0 : Option (Grid 11) := box36647_1_gram145_run0Rows.map Grid.ofRows
private theorem box36647_1_gram145_run0_eq : (box36647_1_gram144_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265)) = box36647_1_gram145_run0 := by decide +kernel

private theorem box36647_1_gram145_run : box36647_1_gram144_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265) = box36647_1_gram145_run0 :=
  box36647_1_gram145_run0_eq

def box36647_1_gram145 : Tree 11 := .close 4 0x654242a6a465a265
private theorem box36647_1_gram145_checked : box36647_1_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram144_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram145_run (by decide +kernel)

private def box36647_1_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram144_right.bind (run row36647Orientation.signs 7 0x65424265425142a621a5a465a265))).map Grid.toRows)
private def box36647_1_gram146_run0 : Option (Grid 11) := box36647_1_gram146_run0Rows.map Grid.ofRows
private theorem box36647_1_gram146_run0_eq : (box36647_1_gram144_right.bind (run row36647Orientation.signs 7 0x65424265425142a621a5a465a265)) = box36647_1_gram146_run0 := by decide +kernel

private theorem box36647_1_gram146_run : box36647_1_gram144_right.bind (run row36647Orientation.signs 7 0x65424265425142a621a5a465a265) = box36647_1_gram146_run0 :=
  box36647_1_gram146_run0_eq

def box36647_1_gram146 : Tree 11 := .close 7 0x65424265425142a621a5a465a265
private theorem box36647_1_gram146_checked : box36647_1_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram144_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram146_run (by decide +kernel)

def box36647_1_gram144 : Tree 11 := .split 0 0x0 5 6 (169159435637610) box36647_1_gram145 box36647_1_gram146
private theorem box36647_1_gram144_checked : box36647_1_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram143_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram144_run box36647_1_gram144_left_eq box36647_1_gram144_right_eq box36647_1_gram145_checked box36647_1_gram146_checked

private def box36647_1_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram143_right.bind (run row36647Orientation.signs 4 0x6254654242a6a465))).map Grid.toRows)
private def box36647_1_gram147_run0 : Option (Grid 11) := box36647_1_gram147_run0Rows.map Grid.ofRows
private theorem box36647_1_gram147_run0_eq : (box36647_1_gram143_right.bind (run row36647Orientation.signs 4 0x6254654242a6a465)) = box36647_1_gram147_run0 := by decide +kernel

private theorem box36647_1_gram147_run : box36647_1_gram143_right.bind (run row36647Orientation.signs 4 0x6254654242a6a465) = box36647_1_gram147_run0 :=
  box36647_1_gram147_run0_eq

def box36647_1_gram147 : Tree 11 := .close 4 0x6254654242a6a465
private theorem box36647_1_gram147_checked : box36647_1_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram143_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram147_run (by decide +kernel)

def box36647_1_gram143 : Tree 11 := .split 1 0x4251 4 6 (-117323378788146) box36647_1_gram144 box36647_1_gram147
private theorem box36647_1_gram143_checked : box36647_1_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram135_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram143_run box36647_1_gram143_left_eq box36647_1_gram143_right_eq box36647_1_gram144_checked box36647_1_gram147_checked

def box36647_1_gram135 : Tree 11 := .split 2 0x21a5a265 4 5 (13651265089218) box36647_1_gram136 box36647_1_gram143
private theorem box36647_1_gram135_checked : box36647_1_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram129_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram135_run box36647_1_gram135_left_eq box36647_1_gram135_right_eq box36647_1_gram136_checked box36647_1_gram143_checked

def box36647_1_gram129 : Tree 11 := .split 1 0x6194 5 6 (143241407212878) box36647_1_gram130 box36647_1_gram135
theorem box36647_1_gram129_checked : box36647_1_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram61_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram129_run box36647_1_gram129_left_eq box36647_1_gram129_right_eq box36647_1_gram130_checked box36647_1_gram135_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
