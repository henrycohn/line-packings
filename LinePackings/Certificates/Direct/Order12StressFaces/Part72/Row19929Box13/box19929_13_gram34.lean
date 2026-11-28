module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box13.Bounds

/-! # Gram checks for row 19929 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19929_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram0_right.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a387a8b3a387a8b3a8736032a387a8b3a873b25363b2502121303210a387a8b3a873b253215365b221303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210))).map Grid.toRows)
private def box19929_13_gram34_run0 : Option (Grid 12) := box19929_13_gram34_run0Rows.map Grid.ofRows
private theorem box19929_13_gram34_run0_eq : (box19929_13_gram0_right.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a387a8b3a387a8b3a8736032a387a8b3a873b25363b2502121303210a387a8b3a873b253215365b221303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210)) = box19929_13_gram34_run0 := by decide +kernel

private def box19929_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram34_run0.bind (run row19929Orientation.signs 14 0xa387a8b3a873a387a8b3a873a387a8b3a387a8b3a8736032a387a8b3))).map Grid.toRows)
private def box19929_13_gram34_run32 : Option (Grid 12) := box19929_13_gram34_run32Rows.map Grid.ofRows
private theorem box19929_13_gram34_run32_eq : (box19929_13_gram34_run0.bind (run row19929Orientation.signs 14 0xa387a8b3a873a387a8b3a873a387a8b3a387a8b3a8736032a387a8b3)) = box19929_13_gram34_run32 := by decide +kernel

private theorem box19929_13_gram34_run : box19929_13_gram0_right.bind (run row19929Orientation.signs 46 0xa387a8b3a873a387a8b3a873a387a8b3a387a8b3a8736032a387a8b3a873b25363b2502121303210a387a8b3a873b253215365b221303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210) = box19929_13_gram34_run32 :=
  run_from_eq row19929Orientation.signs 32 14 0xa387a8b3a873a387a8b3a873a387a8b3a387a8b3a8736032a387a8b3a873b25363b2502121303210a387a8b3a873b253215365b221303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210 box19929_13_gram34_run0_eq (box19929_13_gram34_run32_eq)

private def box19929_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram34_run32 0 0 0 7 (109014030675769) false).map Grid.toRows)
private def box19929_13_gram34_left : Option (Grid 12) := box19929_13_gram34_leftRows.map Grid.ofRows
private theorem box19929_13_gram34_left_eq : splitChild? row19929Orientation.signs box19929_13_gram34_run32 0 0 0 7 (109014030675769) false = box19929_13_gram34_left := by decide +kernel

private def box19929_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram34_run32 0 0 0 7 (109014030675769) true).map Grid.toRows)
private def box19929_13_gram34_right : Option (Grid 12) := box19929_13_gram34_rightRows.map Grid.ofRows
private theorem box19929_13_gram34_right_eq : splitChild? row19929Orientation.signs box19929_13_gram34_run32 0 0 0 7 (109014030675769) true = box19929_13_gram34_right := by decide +kernel

private def box19929_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram34_left.bind (run row19929Orientation.signs 9 0xa051a153a5b3a387a087a8b3a2b3a8738170))).map Grid.toRows)
private def box19929_13_gram35_run0 : Option (Grid 12) := box19929_13_gram35_run0Rows.map Grid.ofRows
private theorem box19929_13_gram35_run0_eq : (box19929_13_gram34_left.bind (run row19929Orientation.signs 9 0xa051a153a5b3a387a087a8b3a2b3a8738170)) = box19929_13_gram35_run0 := by decide +kernel

private theorem box19929_13_gram35_run : box19929_13_gram34_left.bind (run row19929Orientation.signs 9 0xa051a153a5b3a387a087a8b3a2b3a8738170) = box19929_13_gram35_run0 :=
  box19929_13_gram35_run0_eq

private def box19929_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram35_run0 0 0 0 10 (24282200621082) false).map Grid.toRows)
private def box19929_13_gram35_left : Option (Grid 12) := box19929_13_gram35_leftRows.map Grid.ofRows
private theorem box19929_13_gram35_left_eq : splitChild? row19929Orientation.signs box19929_13_gram35_run0 0 0 0 10 (24282200621082) false = box19929_13_gram35_left := by decide +kernel

private def box19929_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram35_run0 0 0 0 10 (24282200621082) true).map Grid.toRows)
private def box19929_13_gram35_right : Option (Grid 12) := box19929_13_gram35_rightRows.map Grid.ofRows
private theorem box19929_13_gram35_right_eq : splitChild? row19929Orientation.signs box19929_13_gram35_run0 0 0 0 10 (24282200621082) true = box19929_13_gram35_right := by decide +kernel

private def box19929_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram35_left.bind (run row19929Orientation.signs 32 0xb051503153a0b120a387b187b087a087a8b3a5b380a37183b2532153b0517051503153a032a0a87075b8a387b187a087b1a581a5a8b3a5b3a2b385a3a1308510b7a8a38750a37183815385a0a870))).map Grid.toRows)
private def box19929_13_gram36_run0 : Option (Grid 12) := box19929_13_gram36_run0Rows.map Grid.ofRows
private theorem box19929_13_gram36_run0_eq : (box19929_13_gram35_left.bind (run row19929Orientation.signs 32 0xb051503153a0b120a387b187b087a087a8b3a5b380a37183b2532153b0517051503153a032a0a87075b8a387b187a087b1a581a5a8b3a5b3a2b385a3a1308510b7a8a38750a37183815385a0a870)) = box19929_13_gram36_run0 := by decide +kernel

private def box19929_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram36_run0.bind (run row19929Orientation.signs 7 0xb051503153a0b120a387b187b087))).map Grid.toRows)
private def box19929_13_gram36_run32 : Option (Grid 12) := box19929_13_gram36_run32Rows.map Grid.ofRows
private theorem box19929_13_gram36_run32_eq : (box19929_13_gram36_run0.bind (run row19929Orientation.signs 7 0xb051503153a0b120a387b187b087)) = box19929_13_gram36_run32 := by decide +kernel

private theorem box19929_13_gram36_run : box19929_13_gram35_left.bind (run row19929Orientation.signs 39 0xb051503153a0b120a387b187b087a087a8b3a5b380a37183b2532153b0517051503153a032a0a87075b8a387b187a087b1a581a5a8b3a5b3a2b385a3a1308510b7a8a38750a37183815385a0a870) = box19929_13_gram36_run32 :=
  run_from_eq row19929Orientation.signs 32 7 0xb051503153a0b120a387b187b087a087a8b3a5b380a37183b2532153b0517051503153a032a0a87075b8a387b187a087b1a581a5a8b3a5b3a2b385a3a1308510b7a8a38750a37183815385a0a870 box19929_13_gram36_run0_eq (box19929_13_gram36_run32_eq)

def box19929_13_gram36 : Tree 12 := .close 39 0xb051503153a0b120a387b187b087a087a8b3a5b380a37183b2532153b0517051503153a032a0a87075b8a387b187a087b1a581a5a8b3a5b3a2b385a3a1308510b7a8a38750a37183815385a0a870
private theorem box19929_13_gram36_checked : box19929_13_gram36.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box19929_13_gram36_run (by decide +kernel)

private def box19929_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram35_right.bind (run row19929Orientation.signs 3 0x3120215332a0))).map Grid.toRows)
private def box19929_13_gram37_run0 : Option (Grid 12) := box19929_13_gram37_run0Rows.map Grid.ofRows
private theorem box19929_13_gram37_run0_eq : (box19929_13_gram35_right.bind (run row19929Orientation.signs 3 0x3120215332a0)) = box19929_13_gram37_run0 := by decide +kernel

private theorem box19929_13_gram37_run : box19929_13_gram35_right.bind (run row19929Orientation.signs 3 0x3120215332a0) = box19929_13_gram37_run0 :=
  box19929_13_gram37_run0_eq

def box19929_13_gram37 : Tree 12 := .close 3 0x3120215332a0
private theorem box19929_13_gram37_checked : box19929_13_gram37.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box19929_13_gram37_run (by decide +kernel)

def box19929_13_gram35 : Tree 12 := .split 9 0xa051a153a5b3a387a087a8b3a2b3a8738170 0 10 (24282200621082) box19929_13_gram36 box19929_13_gram37
private theorem box19929_13_gram35_checked : box19929_13_gram35.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box19929_13_gram35_run box19929_13_gram35_left_eq box19929_13_gram35_right_eq box19929_13_gram36_checked box19929_13_gram37_checked

private def box19929_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram34_right.bind (run row19929Orientation.signs 13 0xa5b370a3a387a2b3a873a387a8b3a87364a8a387a8b3a873a073))).map Grid.toRows)
private def box19929_13_gram38_run0 : Option (Grid 12) := box19929_13_gram38_run0Rows.map Grid.ofRows
private theorem box19929_13_gram38_run0_eq : (box19929_13_gram34_right.bind (run row19929Orientation.signs 13 0xa5b370a3a387a2b3a873a387a8b3a87364a8a387a8b3a873a073)) = box19929_13_gram38_run0 := by decide +kernel

private theorem box19929_13_gram38_run : box19929_13_gram34_right.bind (run row19929Orientation.signs 13 0xa5b370a3a387a2b3a873a387a8b3a87364a8a387a8b3a873a073) = box19929_13_gram38_run0 :=
  box19929_13_gram38_run0_eq

private def box19929_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram38_run0 0 0 0 10 (-6169787897966) false).map Grid.toRows)
private def box19929_13_gram38_left : Option (Grid 12) := box19929_13_gram38_leftRows.map Grid.ofRows
private theorem box19929_13_gram38_left_eq : splitChild? row19929Orientation.signs box19929_13_gram38_run0 0 0 0 10 (-6169787897966) false = box19929_13_gram38_left := by decide +kernel

private def box19929_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram38_run0 0 0 0 10 (-6169787897966) true).map Grid.toRows)
private def box19929_13_gram38_right : Option (Grid 12) := box19929_13_gram38_rightRows.map Grid.ofRows
private theorem box19929_13_gram38_right_eq : splitChild? row19929Orientation.signs box19929_13_gram38_run0 0 0 0 10 (-6169787897966) true = box19929_13_gram38_right := by decide +kernel

private theorem box19929_13_gram39_run : box19929_13_gram38_left.bind (run row19929Orientation.signs 0 0x0) = box19929_13_gram38_left :=
  run_from_zero row19929Orientation.signs 0 box19929_13_gram38_left

private def box19929_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram38_left 0 0 0 7 (147162284269269) false).map Grid.toRows)
private def box19929_13_gram39_left : Option (Grid 12) := box19929_13_gram39_leftRows.map Grid.ofRows
private theorem box19929_13_gram39_left_eq : splitChild? row19929Orientation.signs box19929_13_gram38_left 0 0 0 7 (147162284269269) false = box19929_13_gram39_left := by decide +kernel

private def box19929_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram38_left 0 0 0 7 (147162284269269) true).map Grid.toRows)
private def box19929_13_gram39_right : Option (Grid 12) := box19929_13_gram39_rightRows.map Grid.ofRows
private theorem box19929_13_gram39_right_eq : splitChild? row19929Orientation.signs box19929_13_gram38_left 0 0 0 7 (147162284269269) true = box19929_13_gram39_right := by decide +kernel

private def box19929_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram39_left.bind (run row19929Orientation.signs 26 0x6480a8b3a5b3a387b187b1a5a8b3a5b3a2b350a3a130b7a8a387a8b384a0a87081707210a387b08380735471a870723071307510))).map Grid.toRows)
private def box19929_13_gram40_run0 : Option (Grid 12) := box19929_13_gram40_run0Rows.map Grid.ofRows
private theorem box19929_13_gram40_run0_eq : (box19929_13_gram39_left.bind (run row19929Orientation.signs 26 0x6480a8b3a5b3a387b187b1a5a8b3a5b3a2b350a3a130b7a8a387a8b384a0a87081707210a387b08380735471a870723071307510)) = box19929_13_gram40_run0 := by decide +kernel

private theorem box19929_13_gram40_run : box19929_13_gram39_left.bind (run row19929Orientation.signs 26 0x6480a8b3a5b3a387b187b1a5a8b3a5b3a2b350a3a130b7a8a387a8b384a0a87081707210a387b08380735471a870723071307510) = box19929_13_gram40_run0 :=
  box19929_13_gram40_run0_eq

private def box19929_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram40_run0 0 0 0 10 (-33432642509579) false).map Grid.toRows)
private def box19929_13_gram40_left : Option (Grid 12) := box19929_13_gram40_leftRows.map Grid.ofRows
private theorem box19929_13_gram40_left_eq : splitChild? row19929Orientation.signs box19929_13_gram40_run0 0 0 0 10 (-33432642509579) false = box19929_13_gram40_left := by decide +kernel

private def box19929_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram40_run0 0 0 0 10 (-33432642509579) true).map Grid.toRows)
private def box19929_13_gram40_right : Option (Grid 12) := box19929_13_gram40_rightRows.map Grid.ofRows
private theorem box19929_13_gram40_right_eq : splitChild? row19929Orientation.signs box19929_13_gram40_run0 0 0 0 10 (-33432642509579) true = box19929_13_gram40_right := by decide +kernel

private def box19929_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram40_left.bind (run row19929Orientation.signs 31 0x74307410431040a660a460b2b06243a0648060a460b260526071b05176a0a387b187b1a561a4a8b3a5b361a350a36052a130b7a864a8a38750a384a0a870))).map Grid.toRows)
private def box19929_13_gram41_run0 : Option (Grid 12) := box19929_13_gram41_run0Rows.map Grid.ofRows
private theorem box19929_13_gram41_run0_eq : (box19929_13_gram40_left.bind (run row19929Orientation.signs 31 0x74307410431040a660a460b2b06243a0648060a460b260526071b05176a0a387b187b1a561a4a8b3a5b361a350a36052a130b7a864a8a38750a384a0a870)) = box19929_13_gram41_run0 := by decide +kernel

private theorem box19929_13_gram41_run : box19929_13_gram40_left.bind (run row19929Orientation.signs 31 0x74307410431040a660a460b2b06243a0648060a460b260526071b05176a0a387b187b1a561a4a8b3a5b361a350a36052a130b7a864a8a38750a384a0a870) = box19929_13_gram41_run0 :=
  box19929_13_gram41_run0_eq

def box19929_13_gram41 : Tree 12 := .close 31 0x74307410431040a660a460b2b06243a0648060a460b260526071b05176a0a387b187b1a561a4a8b3a5b361a350a36052a130b7a864a8a38750a384a0a870
private theorem box19929_13_gram41_checked : box19929_13_gram41.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box19929_13_gram41_run (by decide +kernel)

private def box19929_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram40_right.bind (run row19929Orientation.signs 32 0x60a46453a05363b260b2653254a1a3514351b051503163a053a043a0a540a130b1203210a387b18760a4a5b3b0a350a3b2532153b73254a1b051503153a072a032a0a870a130))).map Grid.toRows)
private def box19929_13_gram42_run0 : Option (Grid 12) := box19929_13_gram42_run0Rows.map Grid.ofRows
private theorem box19929_13_gram42_run0_eq : (box19929_13_gram40_right.bind (run row19929Orientation.signs 32 0x60a46453a05363b260b2653254a1a3514351b051503163a053a043a0a540a130b1203210a387b18760a4a5b3b0a350a3b2532153b73254a1b051503153a072a032a0a870a130)) = box19929_13_gram42_run0 := by decide +kernel

private def box19929_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram42_run0.bind (run row19929Orientation.signs 3 0x60a46453a053))).map Grid.toRows)
private def box19929_13_gram42_run32 : Option (Grid 12) := box19929_13_gram42_run32Rows.map Grid.ofRows
private theorem box19929_13_gram42_run32_eq : (box19929_13_gram42_run0.bind (run row19929Orientation.signs 3 0x60a46453a053)) = box19929_13_gram42_run32 := by decide +kernel

private theorem box19929_13_gram42_run : box19929_13_gram40_right.bind (run row19929Orientation.signs 35 0x60a46453a05363b260b2653254a1a3514351b051503163a053a043a0a540a130b1203210a387b18760a4a5b3b0a350a3b2532153b73254a1b051503153a072a032a0a870a130) = box19929_13_gram42_run32 :=
  run_from_eq row19929Orientation.signs 32 3 0x60a46453a05363b260b2653254a1a3514351b051503163a053a043a0a540a130b1203210a387b18760a4a5b3b0a350a3b2532153b73254a1b051503153a072a032a0a870a130 box19929_13_gram42_run0_eq (box19929_13_gram42_run32_eq)

def box19929_13_gram42 : Tree 12 := .close 35 0x60a46453a05363b260b2653254a1a3514351b051503163a053a043a0a540a130b1203210a387b18760a4a5b3b0a350a3b2532153b73254a1b051503153a072a032a0a870a130
private theorem box19929_13_gram42_checked : box19929_13_gram42.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box19929_13_gram42_run (by decide +kernel)

def box19929_13_gram40 : Tree 12 := .split 26 0x6480a8b3a5b3a387b187b1a5a8b3a5b3a2b350a3a130b7a8a387a8b384a0a87081707210a387b08380735471a870723071307510 0 10 (-33432642509579) box19929_13_gram41 box19929_13_gram42
private theorem box19929_13_gram40_checked : box19929_13_gram40.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box19929_13_gram40_run box19929_13_gram40_left_eq box19929_13_gram40_right_eq box19929_13_gram41_checked box19929_13_gram42_checked

private def box19929_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram39_right.bind (run row19929Orientation.signs 3 0x9087a0738073))).map Grid.toRows)
private def box19929_13_gram43_run0 : Option (Grid 12) := box19929_13_gram43_run0Rows.map Grid.ofRows
private theorem box19929_13_gram43_run0_eq : (box19929_13_gram39_right.bind (run row19929Orientation.signs 3 0x9087a0738073)) = box19929_13_gram43_run0 := by decide +kernel

private theorem box19929_13_gram43_run : box19929_13_gram39_right.bind (run row19929Orientation.signs 3 0x9087a0738073) = box19929_13_gram43_run0 :=
  box19929_13_gram43_run0_eq

private def box19929_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram43_run0 0 0 0 10 (-34669706403251) false).map Grid.toRows)
private def box19929_13_gram43_left : Option (Grid 12) := box19929_13_gram43_leftRows.map Grid.ofRows
private theorem box19929_13_gram43_left_eq : splitChild? row19929Orientation.signs box19929_13_gram43_run0 0 0 0 10 (-34669706403251) false = box19929_13_gram43_left := by decide +kernel

private def box19929_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram43_run0 0 0 0 10 (-34669706403251) true).map Grid.toRows)
private def box19929_13_gram43_right : Option (Grid 12) := box19929_13_gram43_rightRows.map Grid.ofRows
private theorem box19929_13_gram43_right_eq : splitChild? row19929Orientation.signs box19929_13_gram43_run0 0 0 0 10 (-34669706403251) true = box19929_13_gram43_right := by decide +kernel

private def box19929_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram43_left.bind (run row19929Orientation.signs 2 0x61a4a130))).map Grid.toRows)
private def box19929_13_gram44_run0 : Option (Grid 12) := box19929_13_gram44_run0Rows.map Grid.ofRows
private theorem box19929_13_gram44_run0_eq : (box19929_13_gram43_left.bind (run row19929Orientation.signs 2 0x61a4a130)) = box19929_13_gram44_run0 := by decide +kernel

private theorem box19929_13_gram44_run : box19929_13_gram43_left.bind (run row19929Orientation.signs 2 0x61a4a130) = box19929_13_gram44_run0 :=
  box19929_13_gram44_run0_eq

private def box19929_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram44_run0 0 0 0 7 (166236411066019) false).map Grid.toRows)
private def box19929_13_gram44_left : Option (Grid 12) := box19929_13_gram44_leftRows.map Grid.ofRows
private theorem box19929_13_gram44_left_eq : splitChild? row19929Orientation.signs box19929_13_gram44_run0 0 0 0 7 (166236411066019) false = box19929_13_gram44_left := by decide +kernel

private def box19929_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram44_run0 0 0 0 7 (166236411066019) true).map Grid.toRows)
private def box19929_13_gram44_right : Option (Grid 12) := box19929_13_gram44_rightRows.map Grid.ofRows
private theorem box19929_13_gram44_right_eq : splitChild? row19929Orientation.signs box19929_13_gram44_run0 0 0 0 7 (166236411066019) true = box19929_13_gram44_right := by decide +kernel

private def box19929_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram44_left.bind (run row19929Orientation.signs 32 0x9084906460b2b06290626081403164a092a08690849061804370b260a260a94086108410741086b940a661a460a460b2b0629062605260816471b96176a06180b187b1a561a460a450a3605264819081608140818471927190716180a13081307210b7a89174a5b361a3b0a350a380734371a870a370817072307130))).map Grid.toRows)
private def box19929_13_gram45_run0 : Option (Grid 12) := box19929_13_gram45_run0Rows.map Grid.ofRows
private theorem box19929_13_gram45_run0_eq : (box19929_13_gram44_left.bind (run row19929Orientation.signs 32 0x9084906460b2b06290626081403164a092a08690849061804370b260a260a94086108410741086b940a661a460a460b2b0629062605260816471b96176a06180b187b1a561a460a450a3605264819081608140818471927190716180a13081307210b7a89174a5b361a3b0a350a380734371a870a370817072307130)) = box19929_13_gram45_run0 := by decide +kernel

private def box19929_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram45_run0.bind (run row19929Orientation.signs 30 0x9084906460b2b06290626081403164a092a08690849061804370b260a260a94086108410741086b940a661a460a460b2b0629062605260816471b961))).map Grid.toRows)
private def box19929_13_gram45_run32 : Option (Grid 12) := box19929_13_gram45_run32Rows.map Grid.ofRows
private theorem box19929_13_gram45_run32_eq : (box19929_13_gram45_run0.bind (run row19929Orientation.signs 30 0x9084906460b2b06290626081403164a092a08690849061804370b260a260a94086108410741086b940a661a460a460b2b0629062605260816471b961)) = box19929_13_gram45_run32 := by decide +kernel

private theorem box19929_13_gram45_run : box19929_13_gram44_left.bind (run row19929Orientation.signs 62 0x9084906460b2b06290626081403164a092a08690849061804370b260a260a94086108410741086b940a661a460a460b2b0629062605260816471b96176a06180b187b1a561a460a450a3605264819081608140818471927190716180a13081307210b7a89174a5b361a3b0a350a380734371a870a370817072307130) = box19929_13_gram45_run32 :=
  run_from_eq row19929Orientation.signs 32 30 0x9084906460b2b06290626081403164a092a08690849061804370b260a260a94086108410741086b940a661a460a460b2b0629062605260816471b96176a06180b187b1a561a460a450a3605264819081608140818471927190716180a13081307210b7a89174a5b361a3b0a350a380734371a870a370817072307130 box19929_13_gram45_run0_eq (box19929_13_gram45_run32_eq)

def box19929_13_gram45 : Tree 12 := .close 62 0x9084906460b2b06290626081403164a092a08690849061804370b260a260a94086108410741086b940a661a460a460b2b0629062605260816471b96176a06180b187b1a561a460a450a3605264819081608140818471927190716180a13081307210b7a89174a5b361a3b0a350a380734371a870a370817072307130
private theorem box19929_13_gram45_checked : box19929_13_gram45.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box19929_13_gram45_run (by decide +kernel)

private def box19929_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram44_right.bind (run row19929Orientation.signs 32 0x4098908660a48694807360b2b062906264a092a0a980a2608610841040a661a460a4b0a3a25360b2b0626481908160814081847186a06180a830a13081307130a38761a460a49174b0a370a3a87380736052648140818471a1806180a370a830813071309074a5b361a370a350a3a8738073a3708170))).map Grid.toRows)
private def box19929_13_gram46_run0 : Option (Grid 12) := box19929_13_gram46_run0Rows.map Grid.ofRows
private theorem box19929_13_gram46_run0_eq : (box19929_13_gram44_right.bind (run row19929Orientation.signs 32 0x4098908660a48694807360b2b062906264a092a0a980a2608610841040a661a460a4b0a3a25360b2b0626481908160814081847186a06180a830a13081307130a38761a460a49174b0a370a3a87380736052648140818471a1806180a370a830813071309074a5b361a370a350a3a8738073a3708170)) = box19929_13_gram46_run0 := by decide +kernel

private def box19929_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram46_run0.bind (run row19929Orientation.signs 27 0x4098908660a48694807360b2b062906264a092a0a980a2608610841040a661a460a4b0a3a25360b2b0626481908160814081847186a0))).map Grid.toRows)
private def box19929_13_gram46_run32 : Option (Grid 12) := box19929_13_gram46_run32Rows.map Grid.ofRows
private theorem box19929_13_gram46_run32_eq : (box19929_13_gram46_run0.bind (run row19929Orientation.signs 27 0x4098908660a48694807360b2b062906264a092a0a980a2608610841040a661a460a4b0a3a25360b2b0626481908160814081847186a0)) = box19929_13_gram46_run32 := by decide +kernel

private theorem box19929_13_gram46_run : box19929_13_gram44_right.bind (run row19929Orientation.signs 59 0x4098908660a48694807360b2b062906264a092a0a980a2608610841040a661a460a4b0a3a25360b2b0626481908160814081847186a06180a830a13081307130a38761a460a49174b0a370a3a87380736052648140818471a1806180a370a830813071309074a5b361a370a350a3a8738073a3708170) = box19929_13_gram46_run32 :=
  run_from_eq row19929Orientation.signs 32 27 0x4098908660a48694807360b2b062906264a092a0a980a2608610841040a661a460a4b0a3a25360b2b0626481908160814081847186a06180a830a13081307130a38761a460a49174b0a370a3a87380736052648140818471a1806180a370a830813071309074a5b361a370a350a3a8738073a3708170 box19929_13_gram46_run0_eq (box19929_13_gram46_run32_eq)

def box19929_13_gram46 : Tree 12 := .close 59 0x4098908660a48694807360b2b062906264a092a0a980a2608610841040a661a460a4b0a3a25360b2b0626481908160814081847186a06180a830a13081307130a38761a460a49174b0a370a3a87380736052648140818471a1806180a370a830813071309074a5b361a370a350a3a8738073a3708170
private theorem box19929_13_gram46_checked : box19929_13_gram46.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box19929_13_gram46_run (by decide +kernel)

def box19929_13_gram44 : Tree 12 := .split 2 0x61a4a130 0 7 (166236411066019) box19929_13_gram45 box19929_13_gram46
private theorem box19929_13_gram44_checked : box19929_13_gram44.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box19929_13_gram44_run box19929_13_gram44_left_eq box19929_13_gram44_right_eq box19929_13_gram45_checked box19929_13_gram46_checked

private def box19929_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram43_right.bind (run row19929Orientation.signs 12 0xa053a351503153a0a1305310a5b350a3503153a0a37070a3))).map Grid.toRows)
private def box19929_13_gram47_run0 : Option (Grid 12) := box19929_13_gram47_run0Rows.map Grid.ofRows
private theorem box19929_13_gram47_run0_eq : (box19929_13_gram43_right.bind (run row19929Orientation.signs 12 0xa053a351503153a0a1305310a5b350a3503153a0a37070a3)) = box19929_13_gram47_run0 := by decide +kernel

private theorem box19929_13_gram47_run : box19929_13_gram43_right.bind (run row19929Orientation.signs 12 0xa053a351503153a0a1305310a5b350a3503153a0a37070a3) = box19929_13_gram47_run0 :=
  box19929_13_gram47_run0_eq

def box19929_13_gram47 : Tree 12 := .close 12 0xa053a351503153a0a1305310a5b350a3503153a0a37070a3
private theorem box19929_13_gram47_checked : box19929_13_gram47.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box19929_13_gram47_run (by decide +kernel)

def box19929_13_gram43 : Tree 12 := .split 3 0x9087a0738073 0 10 (-34669706403251) box19929_13_gram44 box19929_13_gram47
private theorem box19929_13_gram43_checked : box19929_13_gram43.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box19929_13_gram43_run box19929_13_gram43_left_eq box19929_13_gram43_right_eq box19929_13_gram44_checked box19929_13_gram47_checked

def box19929_13_gram39 : Tree 12 := .split 0 0x0 0 7 (147162284269269) box19929_13_gram40 box19929_13_gram43
private theorem box19929_13_gram39_checked : box19929_13_gram39.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box19929_13_gram39_run box19929_13_gram39_left_eq box19929_13_gram39_right_eq box19929_13_gram40_checked box19929_13_gram43_checked

private def box19929_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram38_right.bind (run row19929Orientation.signs 19 0xa510a1545471a54175417521502154a072a071302130321070a350a32153543143a032a0a130))).map Grid.toRows)
private def box19929_13_gram48_run0 : Option (Grid 12) := box19929_13_gram48_run0Rows.map Grid.ofRows
private theorem box19929_13_gram48_run0_eq : (box19929_13_gram38_right.bind (run row19929Orientation.signs 19 0xa510a1545471a54175417521502154a072a071302130321070a350a32153543143a032a0a130)) = box19929_13_gram48_run0 := by decide +kernel

private theorem box19929_13_gram48_run : box19929_13_gram38_right.bind (run row19929Orientation.signs 19 0xa510a1545471a54175417521502154a072a071302130321070a350a32153543143a032a0a130) = box19929_13_gram48_run0 :=
  box19929_13_gram48_run0_eq

def box19929_13_gram48 : Tree 12 := .close 19 0xa510a1545471a54175417521502154a072a071302130321070a350a32153543143a032a0a130
private theorem box19929_13_gram48_checked : box19929_13_gram48.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box19929_13_gram48_run (by decide +kernel)

def box19929_13_gram38 : Tree 12 := .split 13 0xa5b370a3a387a2b3a873a387a8b3a87364a8a387a8b3a873a073 0 10 (-6169787897966) box19929_13_gram39 box19929_13_gram48
private theorem box19929_13_gram38_checked : box19929_13_gram38.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box19929_13_gram38_run box19929_13_gram38_left_eq box19929_13_gram38_right_eq box19929_13_gram39_checked box19929_13_gram48_checked

def box19929_13_gram34 : Tree 12 := .split 46 0xa387a8b3a873a387a8b3a873a387a8b3a387a8b3a8736032a387a8b3a873b25363b2502121303210a387a8b3a873b253215365b221303210a387a8b3a873215321303210a387a8b3a873215321303210a387a8b3a873215321303210 0 7 (109014030675769) box19929_13_gram35 box19929_13_gram38
theorem box19929_13_gram34_checked : box19929_13_gram34.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box19929_13_gram34_run box19929_13_gram34_left_eq box19929_13_gram34_right_eq box19929_13_gram35_checked box19929_13_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
