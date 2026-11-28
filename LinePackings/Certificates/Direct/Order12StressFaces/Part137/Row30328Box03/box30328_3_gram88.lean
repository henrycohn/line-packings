module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram78_right.bind (run row30328Orientation.signs 6 0x42106152b052a05140512150))).map Grid.toRows)
private def box30328_3_gram88_run0 : Option (Grid 12) := box30328_3_gram88_run0Rows.map Grid.ofRows
private theorem box30328_3_gram88_run0_eq : (box30328_3_gram78_right.bind (run row30328Orientation.signs 6 0x42106152b052a05140512150)) = box30328_3_gram88_run0 := by decide +kernel

private theorem box30328_3_gram88_run : box30328_3_gram78_right.bind (run row30328Orientation.signs 6 0x42106152b052a05140512150) = box30328_3_gram88_run0 :=
  box30328_3_gram88_run0_eq

private def box30328_3_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram88_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram88_left : Option (Grid 12) := box30328_3_gram88_leftRows.map Grid.ofRows
private theorem box30328_3_gram88_left_eq : splitChild? row30328Orientation.signs box30328_3_gram88_run0 0 0 0 7 (86208089128671) false = box30328_3_gram88_left := by decide +kernel

private def box30328_3_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram88_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram88_right : Option (Grid 12) := box30328_3_gram88_rightRows.map Grid.ofRows
private theorem box30328_3_gram88_right_eq : splitChild? row30328Orientation.signs box30328_3_gram88_run0 0 0 0 7 (86208089128671) true = box30328_3_gram88_right := by decide +kernel

private theorem box30328_3_gram89_run : box30328_3_gram88_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram88_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram88_left

private def box30328_3_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram88_left 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram89_left : Option (Grid 12) := box30328_3_gram89_leftRows.map Grid.ofRows
private theorem box30328_3_gram89_left_eq : splitChild? row30328Orientation.signs box30328_3_gram88_left 0 0 5 7 (-181594186095601) false = box30328_3_gram89_left := by decide +kernel

private def box30328_3_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram88_left 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram89_right : Option (Grid 12) := box30328_3_gram89_rightRows.map Grid.ofRows
private theorem box30328_3_gram89_right_eq : splitChild? row30328Orientation.signs box30328_3_gram88_left 0 0 5 7 (-181594186095601) true = box30328_3_gram89_right := by decide +kernel

private def box30328_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram89_left.bind (run row30328Orientation.signs 32 0x605465a365835483865365a263a243a2a372637254a14061a641a1b032a0ba70b170a46064a942a961a992769176a25397a2a37291726172a0726072b052a432a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170531043b853b790a792a6429690a2a672a372a0726072b052b071a051a6b0a1b071b061b0b2a072a032a0ba70b370a270b170317031b792a672b571a5a672a372a072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b0a5a172a0726072b052b271a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram90_run0 : Option (Grid 12) := box30328_3_gram90_run0Rows.map Grid.ofRows
private theorem box30328_3_gram90_run0_eq : (box30328_3_gram89_left.bind (run row30328Orientation.signs 32 0x605465a365835483865365a263a243a2a372637254a14061a641a1b032a0ba70b170a46064a942a961a992769176a25397a2a37291726172a0726072b052a432a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170531043b853b790a792a6429690a2a672a372a0726072b052b071a051a6b0a1b071b061b0b2a072a032a0ba70b370a270b170317031b792a672b571a5a672a372a072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b0a5a172a0726072b052b271a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75)) = box30328_3_gram90_run0 := by decide +kernel

private def box30328_3_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram90_run0.bind (run row30328Orientation.signs 32 0x605465a365835483865365a263a243a2a372637254a14061a641a1b032a0ba70b170a46064a942a961a992769176a25397a2a37291726172a0726072b052a432a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170531043b853b790a792a6429690a2a672a372a0726072b052b071a051a6b0a1b071b061b0b2a072a032a0ba70b370a270b170317031b792a672b571a5a672))).map Grid.toRows)
private def box30328_3_gram90_run32 : Option (Grid 12) := box30328_3_gram90_run32Rows.map Grid.ofRows
private theorem box30328_3_gram90_run32_eq : (box30328_3_gram90_run0.bind (run row30328Orientation.signs 32 0x605465a365835483865365a263a243a2a372637254a14061a641a1b032a0ba70b170a46064a942a961a992769176a25397a2a37291726172a0726072b052a432a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170531043b853b790a792a6429690a2a672a372a0726072b052b071a051a6b0a1b071b061b0b2a072a032a0ba70b370a270b170317031b792a672b571a5a672)) = box30328_3_gram90_run32 := by decide +kernel

private def box30328_3_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram90_run32.bind (run row30328Orientation.signs 32 0x605465a365835483865365a263a243a2a372637254a14061a641a1b032a0ba70b170a46064a942a961a992769176a25397a2a37291726172a0726072b052a432a051a6b076b0a1b071b097a0b2a072a032a0ba70a270))).map Grid.toRows)
private def box30328_3_gram90_run64 : Option (Grid 12) := box30328_3_gram90_run64Rows.map Grid.ofRows
private theorem box30328_3_gram90_run64_eq : (box30328_3_gram90_run32.bind (run row30328Orientation.signs 32 0x605465a365835483865365a263a243a2a372637254a14061a641a1b032a0ba70b170a46064a942a961a992769176a25397a2a37291726172a0726072b052a432a051a6b076b0a1b071b097a0b2a072a032a0ba70a270)) = box30328_3_gram90_run64 := by decide +kernel

private def box30328_3_gram90_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram90_run64.bind (run row30328Orientation.signs 11 0x605465a365835483865365a263a243a2a372637254a1))).map Grid.toRows)
private def box30328_3_gram90_run96 : Option (Grid 12) := box30328_3_gram90_run96Rows.map Grid.ofRows
private theorem box30328_3_gram90_run96_eq : (box30328_3_gram90_run64.bind (run row30328Orientation.signs 11 0x605465a365835483865365a263a243a2a372637254a1)) = box30328_3_gram90_run96 := by decide +kernel

private theorem box30328_3_gram90_run : box30328_3_gram89_left.bind (run row30328Orientation.signs 107 0x605465a365835483865365a263a243a2a372637254a14061a641a1b032a0ba70b170a46064a942a961a992769176a25397a2a37291726172a0726072b052a432a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170531043b853b790a792a6429690a2a672a372a0726072b052b071a051a6b0a1b071b061b0b2a072a032a0ba70b370a270b170317031b792a672b571a5a672a372a072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b0a5a172a0726072b052b271a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75) = box30328_3_gram90_run96 :=
  run_from_eq row30328Orientation.signs 32 75 0x605465a365835483865365a263a243a2a372637254a14061a641a1b032a0ba70b170a46064a942a961a992769176a25397a2a37291726172a0726072b052a432a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170531043b853b790a792a6429690a2a672a372a0726072b052b071a051a6b0a1b071b061b0b2a072a032a0ba70b370a270b170317031b792a672b571a5a672a372a072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b0a5a172a0726072b052b271a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75 box30328_3_gram90_run0_eq (run_from_eq row30328Orientation.signs 32 43 0x605465a365835483865365a263a243a2a372637254a14061a641a1b032a0ba70b170a46064a942a961a992769176a25397a2a37291726172a0726072b052a432a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170531043b853b790a792a6429690a2a672a372a0726072b052b071a051a6b0a1b071b061b0b2a072a032a0ba70b370a270b170317031b792a672b571a5a672 box30328_3_gram90_run32_eq (run_from_eq row30328Orientation.signs 32 11 0x605465a365835483865365a263a243a2a372637254a14061a641a1b032a0ba70b170a46064a942a961a992769176a25397a2a37291726172a0726072b052a432a051a6b076b0a1b071b097a0b2a072a032a0ba70a270 box30328_3_gram90_run64_eq (box30328_3_gram90_run96_eq)))

def box30328_3_gram90 : Tree 12 := .close 107 0x605465a365835483865365a263a243a2a372637254a14061a641a1b032a0ba70b170a46064a942a961a992769176a25397a2a37291726172a0726072b052a432a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170531043b853b790a792a6429690a2a672a372a0726072b052b071a051a6b0a1b071b061b0b2a072a032a0ba70b370a270b170317031b792a672b571a5a672a372a072b052b271b071a051a1b071b0b3a072a032a0a670a37072b571a5b0a5a172a0726072b052b271a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75
private theorem box30328_3_gram90_checked : box30328_3_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram89_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram90_run (by decide +kernel)

private def box30328_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram89_right.bind (run row30328Orientation.signs 32 0x6583865365726372537272a032a0a270531031b7b3a2a372a072a051a1b071b0a2703270b170b0a772b571a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_3_gram91_run0 : Option (Grid 12) := box30328_3_gram91_run0Rows.map Grid.ofRows
private theorem box30328_3_gram91_run0_eq : (box30328_3_gram89_right.bind (run row30328Orientation.signs 32 0x6583865365726372537272a032a0a270531031b7b3a2a372a072a051a1b071b0a2703270b170b0a772b571a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_3_gram91_run0 := by decide +kernel

private def box30328_3_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram91_run0.bind (run row30328Orientation.signs 3 0x658386536572))).map Grid.toRows)
private def box30328_3_gram91_run32 : Option (Grid 12) := box30328_3_gram91_run32Rows.map Grid.ofRows
private theorem box30328_3_gram91_run32_eq : (box30328_3_gram91_run0.bind (run row30328Orientation.signs 3 0x658386536572)) = box30328_3_gram91_run32 := by decide +kernel

private theorem box30328_3_gram91_run : box30328_3_gram89_right.bind (run row30328Orientation.signs 35 0x6583865365726372537272a032a0a270531031b7b3a2a372a072a051a1b071b0a2703270b170b0a772b571a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_3_gram91_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x6583865365726372537272a032a0a270531031b7b3a2a372a072a051a1b071b0a2703270b170b0a772b571a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_3_gram91_run0_eq (box30328_3_gram91_run32_eq)

def box30328_3_gram91 : Tree 12 := .close 35 0x6583865365726372537272a032a0a270531031b7b3a2a372a072a051a1b071b0a2703270b170b0a772b571a5a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_3_gram91_checked : box30328_3_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram89_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram91_run (by decide +kernel)

def box30328_3_gram89 : Tree 12 := .split 0 0x0 5 7 (-181594186095601) box30328_3_gram90 box30328_3_gram91
private theorem box30328_3_gram89_checked : box30328_3_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram88_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram89_run box30328_3_gram89_left_eq box30328_3_gram89_right_eq box30328_3_gram90_checked box30328_3_gram91_checked

private theorem box30328_3_gram92_run : box30328_3_gram88_right.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram88_right :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram88_right

private def box30328_3_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram88_right 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram92_left : Option (Grid 12) := box30328_3_gram92_leftRows.map Grid.ofRows
private theorem box30328_3_gram92_left_eq : splitChild? row30328Orientation.signs box30328_3_gram88_right 0 0 5 7 (-181594186095601) false = box30328_3_gram92_left := by decide +kernel

private def box30328_3_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram88_right 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram92_right : Option (Grid 12) := box30328_3_gram92_rightRows.map Grid.ofRows
private theorem box30328_3_gram92_right_eq : splitChild? row30328Orientation.signs box30328_3_gram88_right 0 0 5 7 (-181594186095601) true = box30328_3_gram92_right := by decide +kernel

private def box30328_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram92_left.bind (run row30328Orientation.signs 32 0xa1b053b7a0b5b2a072a0b370317031b765b2a3726072b052a051a1b071b0b2a032a0b073a672a372b3a072a032a0a37072b5a0b571a5b052a051a1b0b2a0b052a051a8b5a1b5a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram93_run0 : Option (Grid 12) := box30328_3_gram93_run0Rows.map Grid.ofRows
private theorem box30328_3_gram93_run0_eq : (box30328_3_gram92_left.bind (run row30328Orientation.signs 32 0xa1b053b7a0b5b2a072a0b370317031b765b2a3726072b052a051a1b071b0b2a032a0b073a672a372b3a072a032a0a37072b5a0b571a5b052a051a1b0b2a0b052a051a8b5a1b5a0b5b2a5b0a5ba75)) = box30328_3_gram93_run0 := by decide +kernel

private def box30328_3_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram93_run0.bind (run row30328Orientation.signs 7 0xa1b053b7a0b5b2a072a0b3703170))).map Grid.toRows)
private def box30328_3_gram93_run32 : Option (Grid 12) := box30328_3_gram93_run32Rows.map Grid.ofRows
private theorem box30328_3_gram93_run32_eq : (box30328_3_gram93_run0.bind (run row30328Orientation.signs 7 0xa1b053b7a0b5b2a072a0b3703170)) = box30328_3_gram93_run32 := by decide +kernel

private theorem box30328_3_gram93_run : box30328_3_gram92_left.bind (run row30328Orientation.signs 39 0xa1b053b7a0b5b2a072a0b370317031b765b2a3726072b052a051a1b071b0b2a032a0b073a672a372b3a072a032a0a37072b5a0b571a5b052a051a1b0b2a0b052a051a8b5a1b5a0b5b2a5b0a5ba75) = box30328_3_gram93_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xa1b053b7a0b5b2a072a0b370317031b765b2a3726072b052a051a1b071b0b2a032a0b073a672a372b3a072a032a0a37072b5a0b571a5b052a051a1b0b2a0b052a051a8b5a1b5a0b5b2a5b0a5ba75 box30328_3_gram93_run0_eq (box30328_3_gram93_run32_eq)

private def box30328_3_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram93_run32 0 0 0 5 (145367422040525) false).map Grid.toRows)
private def box30328_3_gram93_left : Option (Grid 12) := box30328_3_gram93_leftRows.map Grid.ofRows
private theorem box30328_3_gram93_left_eq : splitChild? row30328Orientation.signs box30328_3_gram93_run32 0 0 0 5 (145367422040525) false = box30328_3_gram93_left := by decide +kernel

private def box30328_3_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram93_run32 0 0 0 5 (145367422040525) true).map Grid.toRows)
private def box30328_3_gram93_right : Option (Grid 12) := box30328_3_gram93_rightRows.map Grid.ofRows
private theorem box30328_3_gram93_right_eq : splitChild? row30328Orientation.signs box30328_3_gram93_run32 0 0 0 5 (145367422040525) true = box30328_3_gram93_right := by decide +kernel

private def box30328_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram93_left.bind (run row30328Orientation.signs 32 0x706363726052763232a063b865838653a253a372637265b072a032a086ba63b853b7a853a2536052a6b065b0b3a086ba53b7a85365b2a3726052a6b065b0b2a072a032a0b370ba50a0b5b052a051))).map Grid.toRows)
private def box30328_3_gram94_run0 : Option (Grid 12) := box30328_3_gram94_run0Rows.map Grid.ofRows
private theorem box30328_3_gram94_run0_eq : (box30328_3_gram93_left.bind (run row30328Orientation.signs 32 0x706363726052763232a063b865838653a253a372637265b072a032a086ba63b853b7a853a2536052a6b065b0b3a086ba53b7a85365b2a3726052a6b065b0b2a072a032a0b370ba50a0b5b052a051)) = box30328_3_gram94_run0 := by decide +kernel

private def box30328_3_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram94_run0.bind (run row30328Orientation.signs 7 0x706363726052763232a063b86583))).map Grid.toRows)
private def box30328_3_gram94_run32 : Option (Grid 12) := box30328_3_gram94_run32Rows.map Grid.ofRows
private theorem box30328_3_gram94_run32_eq : (box30328_3_gram94_run0.bind (run row30328Orientation.signs 7 0x706363726052763232a063b86583)) = box30328_3_gram94_run32 := by decide +kernel

private theorem box30328_3_gram94_run : box30328_3_gram93_left.bind (run row30328Orientation.signs 39 0x706363726052763232a063b865838653a253a372637265b072a032a086ba63b853b7a853a2536052a6b065b0b3a086ba53b7a85365b2a3726052a6b065b0b2a072a032a0b370ba50a0b5b052a051) = box30328_3_gram94_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x706363726052763232a063b865838653a253a372637265b072a032a086ba63b853b7a853a2536052a6b065b0b3a086ba53b7a85365b2a3726052a6b065b0b2a072a032a0b370ba50a0b5b052a051 box30328_3_gram94_run0_eq (box30328_3_gram94_run32_eq)

def box30328_3_gram94 : Tree 12 := .close 39 0x706363726052763232a063b865838653a253a372637265b072a032a086ba63b853b7a853a2536052a6b065b0b3a086ba53b7a85365b2a3726052a6b065b0b2a072a032a0b370ba50a0b5b052a051
private theorem box30328_3_gram94_checked : box30328_3_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram93_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram94_run (by decide +kernel)

private def box30328_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram93_right.bind (run row30328Orientation.signs 32 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a253825365b2a672a372b0526052a05165b0a1b086a0b2a072a032a0b3708230a0b5b0a58073a8538753a253a372b0526052a05165b032a05310))).map Grid.toRows)
private def box30328_3_gram95_run0 : Option (Grid 12) := box30328_3_gram95_run0Rows.map Grid.ofRows
private theorem box30328_3_gram95_run0_eq : (box30328_3_gram93_right.bind (run row30328Orientation.signs 32 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a253825365b2a672a372b0526052a05165b0a1b086a0b2a072a032a0b3708230a0b5b0a58073a8538753a253a372b0526052a05165b032a05310)) = box30328_3_gram95_run0 := by decide +kernel

private def box30328_3_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram95_run0.bind (run row30328Orientation.signs 19 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b6))).map Grid.toRows)
private def box30328_3_gram95_run32 : Option (Grid 12) := box30328_3_gram95_run32Rows.map Grid.ofRows
private theorem box30328_3_gram95_run32_eq : (box30328_3_gram95_run0.bind (run row30328Orientation.signs 19 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b6)) = box30328_3_gram95_run32 := by decide +kernel

private theorem box30328_3_gram95_run : box30328_3_gram93_right.bind (run row30328Orientation.signs 51 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a253825365b2a672a372b0526052a05165b0a1b086a0b2a072a032a0b3708230a0b5b0a58073a8538753a253a372b0526052a05165b032a05310) = box30328_3_gram95_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a253825365b2a672a372b0526052a05165b0a1b086a0b2a072a032a0b3708230a0b5b0a58073a8538753a253a372b0526052a05165b032a05310 box30328_3_gram95_run0_eq (box30328_3_gram95_run32_eq)

def box30328_3_gram95 : Tree 12 := .close 51 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a253825365b2a672a372b0526052a05165b0a1b086a0b2a072a032a0b3708230a0b5b0a58073a8538753a253a372b0526052a05165b032a05310
private theorem box30328_3_gram95_checked : box30328_3_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram93_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram95_run (by decide +kernel)

def box30328_3_gram93 : Tree 12 := .split 39 0xa1b053b7a0b5b2a072a0b370317031b765b2a3726072b052a051a1b071b0b2a032a0b073a672a372b3a072a032a0a37072b5a0b571a5b052a051a1b0b2a0b052a051a8b5a1b5a0b5b2a5b0a5ba75 0 5 (145367422040525) box30328_3_gram94 box30328_3_gram95
private theorem box30328_3_gram93_checked : box30328_3_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram92_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram93_run box30328_3_gram93_left_eq box30328_3_gram93_right_eq box30328_3_gram94_checked box30328_3_gram95_checked

private def box30328_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram92_right.bind (run row30328Orientation.signs 32 0x21747164429374a293a243a2a372a4329341a241a42172a032a064a942a943b892769176b483a25397a243a2a432a1b0b3a072a032a042a961a953b79276a25397a2a37291726172a072a432b07171b0b3a093a072a032a043b853b792a64296a25397a290a2a372a072a051a6b0a1b072a032a0b370531053b792a6a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b772b571a5b3a2a372a0726072b052b271b071a051a1b071b072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram96_run0 : Option (Grid 12) := box30328_3_gram96_run0Rows.map Grid.ofRows
private theorem box30328_3_gram96_run0_eq : (box30328_3_gram92_right.bind (run row30328Orientation.signs 32 0x21747164429374a293a243a2a372a4329341a241a42172a032a064a942a943b892769176b483a25397a243a2a432a1b0b3a072a032a042a961a953b79276a25397a2a37291726172a072a432b07171b0b3a093a072a032a043b853b792a64296a25397a290a2a372a072a051a6b0a1b072a032a0b370531053b792a6a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b772b571a5b3a2a372a0726072b052b271b071a051a1b071b072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_3_gram96_run0 := by decide +kernel

private def box30328_3_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram96_run0.bind (run row30328Orientation.signs 32 0x21747164429374a293a243a2a372a4329341a241a42172a032a064a942a943b892769176b483a25397a243a2a432a1b0b3a072a032a042a961a953b79276a25397a2a37291726172a072a432b07171b0b3a093a072a032a043b853b792a64296a25397a290a2a372a072a051a6b0a1b072a032a0b370531053b792a6a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0))).map Grid.toRows)
private def box30328_3_gram96_run32 : Option (Grid 12) := box30328_3_gram96_run32Rows.map Grid.ofRows
private theorem box30328_3_gram96_run32_eq : (box30328_3_gram96_run0.bind (run row30328Orientation.signs 32 0x21747164429374a293a243a2a372a4329341a241a42172a032a064a942a943b892769176b483a25397a243a2a432a1b0b3a072a032a042a961a953b79276a25397a2a37291726172a072a432b07171b0b3a093a072a032a043b853b792a64296a25397a290a2a372a072a051a6b0a1b072a032a0b370531053b792a6a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0)) = box30328_3_gram96_run32 := by decide +kernel

private def box30328_3_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram96_run32.bind (run row30328Orientation.signs 32 0x21747164429374a293a243a2a372a4329341a241a42172a032a064a942a943b892769176b483a25397a243a2a432a1b0b3a072a032a042a961a953b79276a25397a2a37291726172a072a432b07171b0b3a093a072a032a043b8))).map Grid.toRows)
private def box30328_3_gram96_run64 : Option (Grid 12) := box30328_3_gram96_run64Rows.map Grid.ofRows
private theorem box30328_3_gram96_run64_eq : (box30328_3_gram96_run32.bind (run row30328Orientation.signs 32 0x21747164429374a293a243a2a372a4329341a241a42172a032a064a942a943b892769176b483a25397a243a2a432a1b0b3a072a032a042a961a953b79276a25397a2a37291726172a072a432b07171b0b3a093a072a032a043b8)) = box30328_3_gram96_run64 := by decide +kernel

private def box30328_3_gram96_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram96_run64.bind (run row30328Orientation.signs 13 0x21747164429374a293a243a2a372a4329341a241a42172a032a0))).map Grid.toRows)
private def box30328_3_gram96_run96 : Option (Grid 12) := box30328_3_gram96_run96Rows.map Grid.ofRows
private theorem box30328_3_gram96_run96_eq : (box30328_3_gram96_run64.bind (run row30328Orientation.signs 13 0x21747164429374a293a243a2a372a4329341a241a42172a032a0)) = box30328_3_gram96_run96 := by decide +kernel

private theorem box30328_3_gram96_run : box30328_3_gram92_right.bind (run row30328Orientation.signs 109 0x21747164429374a293a243a2a372a4329341a241a42172a032a064a942a943b892769176b483a25397a243a2a432a1b0b3a072a032a042a961a953b79276a25397a2a37291726172a072a432b07171b0b3a093a072a032a043b853b792a64296a25397a290a2a372a072a051a6b0a1b072a032a0b370531053b792a6a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b772b571a5b3a2a372a0726072b052b271b071a051a1b071b072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_3_gram96_run96 :=
  run_from_eq row30328Orientation.signs 32 77 0x21747164429374a293a243a2a372a4329341a241a42172a032a064a942a943b892769176b483a25397a243a2a432a1b0b3a072a032a042a961a953b79276a25397a2a37291726172a072a432b07171b0b3a093a072a032a043b853b792a64296a25397a290a2a372a072a051a6b0a1b072a032a0b370531053b792a6a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b772b571a5b3a2a372a0726072b052b271b071a051a1b071b072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_3_gram96_run0_eq (run_from_eq row30328Orientation.signs 32 45 0x21747164429374a293a243a2a372a4329341a241a42172a032a064a942a943b892769176b483a25397a243a2a432a1b0b3a072a032a042a961a953b79276a25397a2a37291726172a072a432b07171b0b3a093a072a032a043b853b792a64296a25397a290a2a372a072a051a6b0a1b072a032a0b370531053b792a6a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0 box30328_3_gram96_run32_eq (run_from_eq row30328Orientation.signs 32 13 0x21747164429374a293a243a2a372a4329341a241a42172a032a064a942a943b892769176b483a25397a243a2a432a1b0b3a072a032a042a961a953b79276a25397a2a37291726172a072a432b07171b0b3a093a072a032a043b8 box30328_3_gram96_run64_eq (box30328_3_gram96_run96_eq)))

def box30328_3_gram96 : Tree 12 := .close 109 0x21747164429374a293a243a2a372a4329341a241a42172a032a064a942a943b892769176b483a25397a243a2a432a1b0b3a072a032a042a961a953b79276a25397a2a37291726172a072a432b07171b0b3a093a072a032a043b853b792a64296a25397a290a2a372a072a051a6b0a1b072a032a0b370531053b792a6a672a372a0726072b05274b1b271b071a051a6b0a1b071b0b3a072a032a0317031b772b571a5b3a2a372a0726072b052b271b071a051a1b071b072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75
private theorem box30328_3_gram96_checked : box30328_3_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram92_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram96_run (by decide +kernel)

def box30328_3_gram92 : Tree 12 := .split 0 0x0 5 7 (-181594186095601) box30328_3_gram93 box30328_3_gram96
private theorem box30328_3_gram92_checked : box30328_3_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram88_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram92_run box30328_3_gram92_left_eq box30328_3_gram92_right_eq box30328_3_gram93_checked box30328_3_gram96_checked

def box30328_3_gram88 : Tree 12 := .split 6 0x42106152b052a05140512150 0 7 (86208089128671) box30328_3_gram89 box30328_3_gram92
theorem box30328_3_gram88_checked : box30328_3_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram78_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram88_run box30328_3_gram88_left_eq box30328_3_gram88_right_eq box30328_3_gram89_checked box30328_3_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
