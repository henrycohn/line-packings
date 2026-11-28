module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_13_gram201_run : box30328_13_gram183_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram183_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram183_right

private def box30328_13_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram183_right 0 0 0 5 (183152831718295) false).map Grid.toRows)
private def box30328_13_gram201_left : Option (Grid 12) := box30328_13_gram201_leftRows.map Grid.ofRows
private theorem box30328_13_gram201_left_eq : splitChild? row30328Orientation.signs box30328_13_gram183_right 0 0 0 5 (183152831718295) false = box30328_13_gram201_left := by decide +kernel

private def box30328_13_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram183_right 0 0 0 5 (183152831718295) true).map Grid.toRows)
private def box30328_13_gram201_right : Option (Grid 12) := box30328_13_gram201_rightRows.map Grid.ofRows
private theorem box30328_13_gram201_right_eq : splitChild? row30328Orientation.signs box30328_13_gram183_right 0 0 0 5 (183152831718295) true = box30328_13_gram201_right := by decide +kernel

private def box30328_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram201_left.bind (run row30328Orientation.signs 10 0x72a0a07272a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_13_gram202_run0 : Option (Grid 12) := box30328_13_gram202_run0Rows.map Grid.ofRows
private theorem box30328_13_gram202_run0_eq : (box30328_13_gram201_left.bind (run row30328Orientation.signs 10 0x72a0a07272a0a051712072b571a5a152b2512150)) = box30328_13_gram202_run0 := by decide +kernel

private theorem box30328_13_gram202_run : box30328_13_gram201_left.bind (run row30328Orientation.signs 10 0x72a0a07272a0a051712072b571a5a152b2512150) = box30328_13_gram202_run0 :=
  box30328_13_gram202_run0_eq

private def box30328_13_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram202_run0 0 0 0 7 (43826215105809) false).map Grid.toRows)
private def box30328_13_gram202_left : Option (Grid 12) := box30328_13_gram202_leftRows.map Grid.ofRows
private theorem box30328_13_gram202_left_eq : splitChild? row30328Orientation.signs box30328_13_gram202_run0 0 0 0 7 (43826215105809) false = box30328_13_gram202_left := by decide +kernel

private def box30328_13_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram202_run0 0 0 0 7 (43826215105809) true).map Grid.toRows)
private def box30328_13_gram202_right : Option (Grid 12) := box30328_13_gram202_rightRows.map Grid.ofRows
private theorem box30328_13_gram202_right_eq : splitChild? row30328Orientation.signs box30328_13_gram202_run0 0 0 0 7 (43826215105809) true = box30328_13_gram202_right := by decide +kernel

private def box30328_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram202_left.bind (run row30328Orientation.signs 9 0x21707250715072b571a5a172b27171207210))).map Grid.toRows)
private def box30328_13_gram203_run0 : Option (Grid 12) := box30328_13_gram203_run0Rows.map Grid.ofRows
private theorem box30328_13_gram203_run0_eq : (box30328_13_gram202_left.bind (run row30328Orientation.signs 9 0x21707250715072b571a5a172b27171207210)) = box30328_13_gram203_run0 := by decide +kernel

private theorem box30328_13_gram203_run : box30328_13_gram202_left.bind (run row30328Orientation.signs 9 0x21707250715072b571a5a172b27171207210) = box30328_13_gram203_run0 :=
  box30328_13_gram203_run0_eq

def box30328_13_gram203 : Tree 12 := .close 9 0x21707250715072b571a5a172b27171207210
private theorem box30328_13_gram203_checked : box30328_13_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram202_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram203_run (by decide +kernel)

private theorem box30328_13_gram204_run : box30328_13_gram202_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram202_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram202_right

private def box30328_13_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram202_right 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram204_left : Option (Grid 12) := box30328_13_gram204_leftRows.map Grid.ofRows
private theorem box30328_13_gram204_left_eq : splitChild? row30328Orientation.signs box30328_13_gram202_right 0 0 5 7 (-140561289538332) false = box30328_13_gram204_left := by decide +kernel

private def box30328_13_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram202_right 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram204_right : Option (Grid 12) := box30328_13_gram204_rightRows.map Grid.ofRows
private theorem box30328_13_gram204_right_eq : splitChild? row30328Orientation.signs box30328_13_gram202_right 0 0 5 7 (-140561289538332) true = box30328_13_gram204_right := by decide +kernel

private def box30328_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram204_left.bind (run row30328Orientation.signs 32 0x6583865365726372537276b053a072a032a0a370a270a0726072b052b271b0715071a0517051a1b071b0b1707210a0b7a2b572b571a5b275a172b052b271b071a05121707210a1b771a5b0a5a1727120721072b5b2a571a5ba755370))).map Grid.toRows)
private def box30328_13_gram205_run0 : Option (Grid 12) := box30328_13_gram205_run0Rows.map Grid.ofRows
private theorem box30328_13_gram205_run0_eq : (box30328_13_gram204_left.bind (run row30328Orientation.signs 32 0x6583865365726372537276b053a072a032a0a370a270a0726072b052b271b0715071a0517051a1b071b0b1707210a0b7a2b572b571a5b275a172b052b271b071a05121707210a1b771a5b0a5a1727120721072b5b2a571a5ba755370)) = box30328_13_gram205_run0 := by decide +kernel

private def box30328_13_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram205_run0.bind (run row30328Orientation.signs 14 0x6583865365726372537276b053a072a032a0a370a270a0726072b052))).map Grid.toRows)
private def box30328_13_gram205_run32 : Option (Grid 12) := box30328_13_gram205_run32Rows.map Grid.ofRows
private theorem box30328_13_gram205_run32_eq : (box30328_13_gram205_run0.bind (run row30328Orientation.signs 14 0x6583865365726372537276b053a072a032a0a370a270a0726072b052)) = box30328_13_gram205_run32 := by decide +kernel

private theorem box30328_13_gram205_run : box30328_13_gram204_left.bind (run row30328Orientation.signs 46 0x6583865365726372537276b053a072a032a0a370a270a0726072b052b271b0715071a0517051a1b071b0b1707210a0b7a2b572b571a5b275a172b052b271b071a05121707210a1b771a5b0a5a1727120721072b5b2a571a5ba755370) = box30328_13_gram205_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x6583865365726372537276b053a072a032a0a370a270a0726072b052b271b0715071a0517051a1b071b0b1707210a0b7a2b572b571a5b275a172b052b271b071a05121707210a1b771a5b0a5a1727120721072b5b2a571a5ba755370 box30328_13_gram205_run0_eq (box30328_13_gram205_run32_eq)

def box30328_13_gram205 : Tree 12 := .close 46 0x6583865365726372537276b053a072a032a0a370a270a0726072b052b271b0715071a0517051a1b071b0b1707210a0b7a2b572b571a5b275a172b052b271b071a05121707210a1b771a5b0a5a1727120721072b5b2a571a5ba755370
private theorem box30328_13_gram205_checked : box30328_13_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram204_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram205_run (by decide +kernel)

private def box30328_13_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram204_right.bind (run row30328Orientation.signs 11 0x21707250715072b571a5a172b2717120721072b571a5))).map Grid.toRows)
private def box30328_13_gram206_run0 : Option (Grid 12) := box30328_13_gram206_run0Rows.map Grid.ofRows
private theorem box30328_13_gram206_run0_eq : (box30328_13_gram204_right.bind (run row30328Orientation.signs 11 0x21707250715072b571a5a172b2717120721072b571a5)) = box30328_13_gram206_run0 := by decide +kernel

private theorem box30328_13_gram206_run : box30328_13_gram204_right.bind (run row30328Orientation.signs 11 0x21707250715072b571a5a172b2717120721072b571a5) = box30328_13_gram206_run0 :=
  box30328_13_gram206_run0_eq

def box30328_13_gram206 : Tree 12 := .close 11 0x21707250715072b571a5a172b2717120721072b571a5
private theorem box30328_13_gram206_checked : box30328_13_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram204_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram206_run (by decide +kernel)

def box30328_13_gram204 : Tree 12 := .split 0 0x0 5 7 (-140561289538332) box30328_13_gram205 box30328_13_gram206
private theorem box30328_13_gram204_checked : box30328_13_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram202_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram204_run box30328_13_gram204_left_eq box30328_13_gram204_right_eq box30328_13_gram205_checked box30328_13_gram206_checked

def box30328_13_gram202 : Tree 12 := .split 10 0x72a0a07272a0a051712072b571a5a152b2512150 0 7 (43826215105809) box30328_13_gram203 box30328_13_gram204
private theorem box30328_13_gram202_checked : box30328_13_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram201_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram202_run box30328_13_gram202_left_eq box30328_13_gram202_right_eq box30328_13_gram203_checked box30328_13_gram204_checked

private def box30328_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram201_right.bind (run row30328Orientation.signs 4 0xa051a152b2512150))).map Grid.toRows)
private def box30328_13_gram207_run0 : Option (Grid 12) := box30328_13_gram207_run0Rows.map Grid.ofRows
private theorem box30328_13_gram207_run0_eq : (box30328_13_gram201_right.bind (run row30328Orientation.signs 4 0xa051a152b2512150)) = box30328_13_gram207_run0 := by decide +kernel

private theorem box30328_13_gram207_run : box30328_13_gram201_right.bind (run row30328Orientation.signs 4 0xa051a152b2512150) = box30328_13_gram207_run0 :=
  box30328_13_gram207_run0_eq

private def box30328_13_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram207_run0 0 0 0 7 (43826215105809) false).map Grid.toRows)
private def box30328_13_gram207_left : Option (Grid 12) := box30328_13_gram207_leftRows.map Grid.ofRows
private theorem box30328_13_gram207_left_eq : splitChild? row30328Orientation.signs box30328_13_gram207_run0 0 0 0 7 (43826215105809) false = box30328_13_gram207_left := by decide +kernel

private def box30328_13_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram207_run0 0 0 0 7 (43826215105809) true).map Grid.toRows)
private def box30328_13_gram207_right : Option (Grid 12) := box30328_13_gram207_rightRows.map Grid.ofRows
private theorem box30328_13_gram207_right_eq : splitChild? row30328Orientation.signs box30328_13_gram207_run0 0 0 0 7 (43826215105809) true = box30328_13_gram207_right := by decide +kernel

private theorem box30328_13_gram208_run : box30328_13_gram207_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram207_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram207_left

private def box30328_13_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram207_left 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram208_left : Option (Grid 12) := box30328_13_gram208_leftRows.map Grid.ofRows
private theorem box30328_13_gram208_left_eq : splitChild? row30328Orientation.signs box30328_13_gram207_left 0 0 5 7 (-140561289538332) false = box30328_13_gram208_left := by decide +kernel

private def box30328_13_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram207_left 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram208_right : Option (Grid 12) := box30328_13_gram208_rightRows.map Grid.ofRows
private theorem box30328_13_gram208_right_eq : splitChild? row30328Orientation.signs box30328_13_gram207_left 0 0 5 7 (-140561289538332) true = box30328_13_gram208_right := by decide +kernel

private def box30328_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram208_left.bind (run row30328Orientation.signs 32 0xa07272b172a1b271a271a051a1b071b072a0ba70b17021702150a2b572b571a5a072b052a2b1b271b0717251a0515021a1b071b0217072b571a5a172a072b052b271b0717251a0512170712072b571a5a1b2b2a1217072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_13_gram209_run0 : Option (Grid 12) := box30328_13_gram209_run0Rows.map Grid.ofRows
private theorem box30328_13_gram209_run0_eq : (box30328_13_gram208_left.bind (run row30328Orientation.signs 32 0xa07272b172a1b271a271a051a1b071b072a0ba70b17021702150a2b572b571a5a072b052a2b1b271b0717251a0515021a1b071b0217072b571a5a172a072b052b271b0717251a0512170712072b571a5a1b2b2a1217072b5a1b5b2a571a5b0a5ba75)) = box30328_13_gram209_run0 := by decide +kernel

private def box30328_13_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram209_run0.bind (run row30328Orientation.signs 17 0xa07272b172a1b271a271a051a1b071b072a0ba70b17021702150a2b572b571a5a072))).map Grid.toRows)
private def box30328_13_gram209_run32 : Option (Grid 12) := box30328_13_gram209_run32Rows.map Grid.ofRows
private theorem box30328_13_gram209_run32_eq : (box30328_13_gram209_run0.bind (run row30328Orientation.signs 17 0xa07272b172a1b271a271a051a1b071b072a0ba70b17021702150a2b572b571a5a072)) = box30328_13_gram209_run32 := by decide +kernel

private theorem box30328_13_gram209_run : box30328_13_gram208_left.bind (run row30328Orientation.signs 49 0xa07272b172a1b271a271a051a1b071b072a0ba70b17021702150a2b572b571a5a072b052a2b1b271b0717251a0515021a1b071b0217072b571a5a172a072b052b271b0717251a0512170712072b571a5a1b2b2a1217072b5a1b5b2a571a5b0a5ba75) = box30328_13_gram209_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0xa07272b172a1b271a271a051a1b071b072a0ba70b17021702150a2b572b571a5a072b052a2b1b271b0717251a0515021a1b071b0217072b571a5a172a072b052b271b0717251a0512170712072b571a5a1b2b2a1217072b5a1b5b2a571a5b0a5ba75 box30328_13_gram209_run0_eq (box30328_13_gram209_run32_eq)

def box30328_13_gram209 : Tree 12 := .close 49 0xa07272b172a1b271a271a051a1b071b072a0ba70b17021702150a2b572b571a5a072b052a2b1b271b0717251a0515021a1b071b0217072b571a5a172a072b052b271b0717251a0512170712072b571a5a1b2b2a1217072b5a1b5b2a571a5b0a5ba75
private theorem box30328_13_gram209_checked : box30328_13_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram208_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram209_run (by decide +kernel)

private def box30328_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram208_right.bind (run row30328Orientation.signs 13 0x5021217072507150712072b571a5a152b2512170712072b571a5))).map Grid.toRows)
private def box30328_13_gram210_run0 : Option (Grid 12) := box30328_13_gram210_run0Rows.map Grid.ofRows
private theorem box30328_13_gram210_run0_eq : (box30328_13_gram208_right.bind (run row30328Orientation.signs 13 0x5021217072507150712072b571a5a152b2512170712072b571a5)) = box30328_13_gram210_run0 := by decide +kernel

private theorem box30328_13_gram210_run : box30328_13_gram208_right.bind (run row30328Orientation.signs 13 0x5021217072507150712072b571a5a152b2512170712072b571a5) = box30328_13_gram210_run0 :=
  box30328_13_gram210_run0_eq

def box30328_13_gram210 : Tree 12 := .close 13 0x5021217072507150712072b571a5a152b2512170712072b571a5
private theorem box30328_13_gram210_checked : box30328_13_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram208_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram210_run (by decide +kernel)

def box30328_13_gram208 : Tree 12 := .split 0 0x0 5 7 (-140561289538332) box30328_13_gram209 box30328_13_gram210
private theorem box30328_13_gram208_checked : box30328_13_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram207_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram208_run box30328_13_gram208_left_eq box30328_13_gram208_right_eq box30328_13_gram209_checked box30328_13_gram210_checked

private theorem box30328_13_gram211_run : box30328_13_gram207_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram207_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram207_right

private def box30328_13_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram207_right 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram211_left : Option (Grid 12) := box30328_13_gram211_leftRows.map Grid.ofRows
private theorem box30328_13_gram211_left_eq : splitChild? row30328Orientation.signs box30328_13_gram207_right 0 0 5 7 (-140561289538332) false = box30328_13_gram211_left := by decide +kernel

private def box30328_13_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram207_right 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram211_right : Option (Grid 12) := box30328_13_gram211_rightRows.map Grid.ofRows
private theorem box30328_13_gram211_right_eq : splitChild? row30328Orientation.signs box30328_13_gram207_right 0 0 5 7 (-140561289538332) true = box30328_13_gram211_right := by decide +kernel

private def box30328_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram211_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_13_gram212_run0 : Option (Grid 12) := box30328_13_gram212_run0Rows.map Grid.ofRows
private theorem box30328_13_gram212_run0_eq : (box30328_13_gram211_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_13_gram212_run0 := by decide +kernel

private theorem box30328_13_gram212_run : box30328_13_gram211_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_13_gram212_run0 :=
  box30328_13_gram212_run0_eq

private def box30328_13_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram212_run0 0 0 0 5 (194763383102669) false).map Grid.toRows)
private def box30328_13_gram212_left : Option (Grid 12) := box30328_13_gram212_leftRows.map Grid.ofRows
private theorem box30328_13_gram212_left_eq : splitChild? row30328Orientation.signs box30328_13_gram212_run0 0 0 0 5 (194763383102669) false = box30328_13_gram212_left := by decide +kernel

private def box30328_13_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram212_run0 0 0 0 5 (194763383102669) true).map Grid.toRows)
private def box30328_13_gram212_right : Option (Grid 12) := box30328_13_gram212_rightRows.map Grid.ofRows
private theorem box30328_13_gram212_right_eq : splitChild? row30328Orientation.signs box30328_13_gram212_run0 0 0 0 5 (194763383102669) true = box30328_13_gram212_right := by decide +kernel

private def box30328_13_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram212_left.bind (run row30328Orientation.signs 32 0x61a991726172a1b071b072a0ba70a67097a2a0726072b052b271b071a051a1b021707120721092a672b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5b0a5a1b2b2512150))).map Grid.toRows)
private def box30328_13_gram213_run0 : Option (Grid 12) := box30328_13_gram213_run0Rows.map Grid.ofRows
private theorem box30328_13_gram213_run0_eq : (box30328_13_gram212_left.bind (run row30328Orientation.signs 32 0x61a991726172a1b071b072a0ba70a67097a2a0726072b052b271b071a051a1b021707120721092a672b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5b0a5a1b2b2512150)) = box30328_13_gram213_run0 := by decide +kernel

private def box30328_13_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram213_run0.bind (run row30328Orientation.signs 6 0x61a991726172a1b071b072a0))).map Grid.toRows)
private def box30328_13_gram213_run32 : Option (Grid 12) := box30328_13_gram213_run32Rows.map Grid.ofRows
private theorem box30328_13_gram213_run32_eq : (box30328_13_gram213_run0.bind (run row30328Orientation.signs 6 0x61a991726172a1b071b072a0)) = box30328_13_gram213_run32 := by decide +kernel

private theorem box30328_13_gram213_run : box30328_13_gram212_left.bind (run row30328Orientation.signs 38 0x61a991726172a1b071b072a0ba70a67097a2a0726072b052b271b071a051a1b021707120721092a672b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5b0a5a1b2b2512150) = box30328_13_gram213_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x61a991726172a1b071b072a0ba70a67097a2a0726072b052b271b071a051a1b021707120721092a672b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5b0a5a1b2b2512150 box30328_13_gram213_run0_eq (box30328_13_gram213_run32_eq)

def box30328_13_gram213 : Tree 12 := .close 38 0x61a991726172a1b071b072a0ba70a67097a2a0726072b052b271b071a051a1b021707120721092a672b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5b0a5a1b2b2512150
private theorem box30328_13_gram213_checked : box30328_13_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram212_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram213_run (by decide +kernel)

private def box30328_13_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram212_right.bind (run row30328Orientation.signs 32 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853a372a172917281726172a0726072a051ba21a1b071b0b2a072a0a67063703270b310531063b882b692a6a2b58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a5876586733172a0726072b052b271b071a051ba21a1b071b072a063706520b310a2b5b1a5a67265726372a1723172a0726072b052b271b071a051ba2187b0a1b071b03270721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_13_gram214_run0 : Option (Grid 12) := box30328_13_gram214_run0Rows.map Grid.ofRows
private theorem box30328_13_gram214_run0_eq : (box30328_13_gram212_right.bind (run row30328Orientation.signs 32 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853a372a172917281726172a0726072a051ba21a1b071b0b2a072a0a67063703270b310531063b882b692a6a2b58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a5876586733172a0726072b052b271b071a051ba21a1b071b072a063706520b310a2b5b1a5a67265726372a1723172a0726072b052b271b071a051ba2187b0a1b071b03270721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150)) = box30328_13_gram214_run0 := by decide +kernel

private def box30328_13_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram214_run0.bind (run row30328Orientation.signs 32 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853a372a172917281726172a0726072a051ba21a1b071b0b2a072a0a67063703270b310531063b882b692a6a2b58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a5876586733172a0726072b052b271b071a051ba21a1b071b072a063706520b310a2b5b1a5a672))).map Grid.toRows)
private def box30328_13_gram214_run32 : Option (Grid 12) := box30328_13_gram214_run32Rows.map Grid.ofRows
private theorem box30328_13_gram214_run32_eq : (box30328_13_gram214_run0.bind (run row30328Orientation.signs 32 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853a372a172917281726172a0726072a051ba21a1b071b0b2a072a0a67063703270b310531063b882b692a6a2b58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a5876586733172a0726072b052b271b071a051ba21a1b071b072a063706520b310a2b5b1a5a672)) = box30328_13_gram214_run32 := by decide +kernel

private def box30328_13_gram214_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram214_run32.bind (run row30328Orientation.signs 32 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853a372a172917281726172a0726072a051ba21a1b071b0b2a072a0a67063703270b310531063b882b692a6a2b58765867397a23172a0726072b052b271b071a051))).map Grid.toRows)
private def box30328_13_gram214_run64 : Option (Grid 12) := box30328_13_gram214_run64Rows.map Grid.ofRows
private theorem box30328_13_gram214_run64_eq : (box30328_13_gram214_run32.bind (run row30328Orientation.signs 32 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853a372a172917281726172a0726072a051ba21a1b071b0b2a072a0a67063703270b310531063b882b692a6a2b58765867397a23172a0726072b052b271b071a051)) = box30328_13_gram214_run64 := by decide +kernel

private def box30328_13_gram214_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram214_run64.bind (run row30328Orientation.signs 28 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853))).map Grid.toRows)
private def box30328_13_gram214_run96 : Option (Grid 12) := box30328_13_gram214_run96Rows.map Grid.ofRows
private theorem box30328_13_gram214_run96_eq : (box30328_13_gram214_run64.bind (run row30328Orientation.signs 28 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853)) = box30328_13_gram214_run96 := by decide +kernel

private theorem box30328_13_gram214_run : box30328_13_gram212_right.bind (run row30328Orientation.signs 124 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853a372a172917281726172a0726072a051ba21a1b071b0b2a072a0a67063703270b310531063b882b692a6a2b58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a5876586733172a0726072b052b271b071a051ba21a1b071b072a063706520b310a2b5b1a5a67265726372a1723172a0726072b052b271b071a051ba2187b0a1b071b03270721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150) = box30328_13_gram214_run96 :=
  run_from_eq row30328Orientation.signs 32 92 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853a372a172917281726172a0726072a051ba21a1b071b0b2a072a0a67063703270b310531063b882b692a6a2b58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a5876586733172a0726072b052b271b071a051ba21a1b071b072a063706520b310a2b5b1a5a67265726372a1723172a0726072b052b271b071a051ba2187b0a1b071b03270721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150 box30328_13_gram214_run0_eq (run_from_eq row30328Orientation.signs 32 60 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853a372a172917281726172a0726072a051ba21a1b071b0b2a072a0a67063703270b310531063b882b692a6a2b58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a5876586733172a0726072b052b271b071a051ba21a1b071b072a063706520b310a2b5b1a5a672 box30328_13_gram214_run32_eq (run_from_eq row30328Orientation.signs 32 28 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853a372a172917281726172a0726072a051ba21a1b071b0b2a072a0a67063703270b310531063b882b692a6a2b58765867397a23172a0726072b052b271b071a051 box30328_13_gram214_run64_eq (box30328_13_gram214_run96_eq)))

def box30328_13_gram214 : Tree 12 := .close 124 0x6184867387a281a2a1726172a83264318231a82172a032a06370317071603160873061a963b8a8b731b782b680b6a2b5819486738073a853a372a172917281726172a0726072a051ba21a1b071b0b2a072a0a67063703270b310531063b882b692a6a2b58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a5876586733172a0726072b052b271b071a051ba21a1b071b072a063706520b310a2b5b1a5a67265726372a1723172a0726072b052b271b071a051ba2187b0a1b071b03270721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150
private theorem box30328_13_gram214_checked : box30328_13_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram212_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram214_run (by decide +kernel)

def box30328_13_gram212 : Tree 12 := .split 1 0xba75 0 5 (194763383102669) box30328_13_gram213 box30328_13_gram214
private theorem box30328_13_gram212_checked : box30328_13_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram211_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram212_run box30328_13_gram212_left_eq box30328_13_gram212_right_eq box30328_13_gram213_checked box30328_13_gram214_checked

private def box30328_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram211_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_13_gram215_run0 : Option (Grid 12) := box30328_13_gram215_run0Rows.map Grid.ofRows
private theorem box30328_13_gram215_run0_eq : (box30328_13_gram211_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_13_gram215_run0 := by decide +kernel

private theorem box30328_13_gram215_run : box30328_13_gram211_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_13_gram215_run0 :=
  box30328_13_gram215_run0_eq

private def box30328_13_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram215_run0 0 0 0 5 (194763383102669) false).map Grid.toRows)
private def box30328_13_gram215_left : Option (Grid 12) := box30328_13_gram215_leftRows.map Grid.ofRows
private theorem box30328_13_gram215_left_eq : splitChild? row30328Orientation.signs box30328_13_gram215_run0 0 0 0 5 (194763383102669) false = box30328_13_gram215_left := by decide +kernel

private def box30328_13_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram215_run0 0 0 0 5 (194763383102669) true).map Grid.toRows)
private def box30328_13_gram215_right : Option (Grid 12) := box30328_13_gram215_rightRows.map Grid.ofRows
private theorem box30328_13_gram215_right_eq : splitChild? row30328Orientation.signs box30328_13_gram215_run0 0 0 0 5 (194763383102669) true = box30328_13_gram215_right := by decide +kernel

private def box30328_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram215_left.bind (run row30328Orientation.signs 9 0x217072507150712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_13_gram216_run0 : Option (Grid 12) := box30328_13_gram216_run0Rows.map Grid.ofRows
private theorem box30328_13_gram216_run0_eq : (box30328_13_gram215_left.bind (run row30328Orientation.signs 9 0x217072507150712072b571a5a152b2512150)) = box30328_13_gram216_run0 := by decide +kernel

private theorem box30328_13_gram216_run : box30328_13_gram215_left.bind (run row30328Orientation.signs 9 0x217072507150712072b571a5a152b2512150) = box30328_13_gram216_run0 :=
  box30328_13_gram216_run0_eq

def box30328_13_gram216 : Tree 12 := .close 9 0x217072507150712072b571a5a152b2512150
private theorem box30328_13_gram216_checked : box30328_13_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram215_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram216_run (by decide +kernel)

private def box30328_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram215_right.bind (run row30328Orientation.signs 32 0x618481648673817261728752643182a072a0637031703160873061a963b8a8b781b731b782b680b686738073a172917261726072b052b271a051a6b0a1b071b072a0a67063702170b310a2b572b5876597a2657263723172a0726072b052b271b071a0513270721092a6a2b572b5b1a571a5a175a672b2717251712072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_13_gram217_run0 : Option (Grid 12) := box30328_13_gram217_run0Rows.map Grid.ofRows
private theorem box30328_13_gram217_run0_eq : (box30328_13_gram215_right.bind (run row30328Orientation.signs 32 0x618481648673817261728752643182a072a0637031703160873061a963b8a8b781b731b782b680b686738073a172917261726072b052b271a051a6b0a1b071b072a0a67063702170b310a2b572b5876597a2657263723172a0726072b052b271b071a0513270721092a6a2b572b5b1a571a5a175a672b2717251712072b571a5b0a5a152b2512150)) = box30328_13_gram217_run0 := by decide +kernel

private def box30328_13_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram217_run0.bind (run row30328Orientation.signs 32 0x618481648673817261728752643182a072a0637031703160873061a963b8a8b781b731b782b680b686738073a172917261726072b052b271a051a6b0a1b071b072a0a67063702170))).map Grid.toRows)
private def box30328_13_gram217_run32 : Option (Grid 12) := box30328_13_gram217_run32Rows.map Grid.ofRows
private theorem box30328_13_gram217_run32_eq : (box30328_13_gram217_run0.bind (run row30328Orientation.signs 32 0x618481648673817261728752643182a072a0637031703160873061a963b8a8b781b731b782b680b686738073a172917261726072b052b271a051a6b0a1b071b072a0a67063702170)) = box30328_13_gram217_run32 := by decide +kernel

private def box30328_13_gram217_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram217_run32.bind (run row30328Orientation.signs 4 0x6184816486738172))).map Grid.toRows)
private def box30328_13_gram217_run64 : Option (Grid 12) := box30328_13_gram217_run64Rows.map Grid.ofRows
private theorem box30328_13_gram217_run64_eq : (box30328_13_gram217_run32.bind (run row30328Orientation.signs 4 0x6184816486738172)) = box30328_13_gram217_run64 := by decide +kernel

private theorem box30328_13_gram217_run : box30328_13_gram215_right.bind (run row30328Orientation.signs 68 0x618481648673817261728752643182a072a0637031703160873061a963b8a8b781b731b782b680b686738073a172917261726072b052b271a051a6b0a1b071b072a0a67063702170b310a2b572b5876597a2657263723172a0726072b052b271b071a0513270721092a6a2b572b5b1a571a5a175a672b2717251712072b571a5b0a5a152b2512150) = box30328_13_gram217_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x618481648673817261728752643182a072a0637031703160873061a963b8a8b781b731b782b680b686738073a172917261726072b052b271a051a6b0a1b071b072a0a67063702170b310a2b572b5876597a2657263723172a0726072b052b271b071a0513270721092a6a2b572b5b1a571a5a175a672b2717251712072b571a5b0a5a152b2512150 box30328_13_gram217_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x618481648673817261728752643182a072a0637031703160873061a963b8a8b781b731b782b680b686738073a172917261726072b052b271a051a6b0a1b071b072a0a67063702170 box30328_13_gram217_run32_eq (box30328_13_gram217_run64_eq))

def box30328_13_gram217 : Tree 12 := .close 68 0x618481648673817261728752643182a072a0637031703160873061a963b8a8b781b731b782b680b686738073a172917261726072b052b271a051a6b0a1b071b072a0a67063702170b310a2b572b5876597a2657263723172a0726072b052b271b071a0513270721092a6a2b572b5b1a571a5a175a672b2717251712072b571a5b0a5a152b2512150
private theorem box30328_13_gram217_checked : box30328_13_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram215_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram217_run (by decide +kernel)

def box30328_13_gram215 : Tree 12 := .split 1 0xba75 0 5 (194763383102669) box30328_13_gram216 box30328_13_gram217
private theorem box30328_13_gram215_checked : box30328_13_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram211_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram215_run box30328_13_gram215_left_eq box30328_13_gram215_right_eq box30328_13_gram216_checked box30328_13_gram217_checked

def box30328_13_gram211 : Tree 12 := .split 0 0x0 5 7 (-140561289538332) box30328_13_gram212 box30328_13_gram215
private theorem box30328_13_gram211_checked : box30328_13_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram207_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram211_run box30328_13_gram211_left_eq box30328_13_gram211_right_eq box30328_13_gram212_checked box30328_13_gram215_checked

def box30328_13_gram207 : Tree 12 := .split 4 0xa051a152b2512150 0 7 (43826215105809) box30328_13_gram208 box30328_13_gram211
private theorem box30328_13_gram207_checked : box30328_13_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram201_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram207_run box30328_13_gram207_left_eq box30328_13_gram207_right_eq box30328_13_gram208_checked box30328_13_gram211_checked

def box30328_13_gram201 : Tree 12 := .split 0 0x0 0 5 (183152831718295) box30328_13_gram202 box30328_13_gram207
theorem box30328_13_gram201_checked : box30328_13_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram183_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram201_run box30328_13_gram201_left_eq box30328_13_gram201_right_eq box30328_13_gram202_checked box30328_13_gram207_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
