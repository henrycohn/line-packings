module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box11.Bounds

/-! # Gram checks for row 11434 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11434_11_gram2_run : box11434_11_gram1_left.bind (run row11434Orientation.signs 0 0x0) = box11434_11_gram1_left :=
  run_from_zero row11434Orientation.signs 0 box11434_11_gram1_left

private def box11434_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram1_left 0 0 5 6 (69331178219794) false).map Grid.toRows)
private def box11434_11_gram2_left : Option (Grid 12) := box11434_11_gram2_leftRows.map Grid.ofRows
private theorem box11434_11_gram2_left_eq : splitChild? row11434Orientation.signs box11434_11_gram1_left 0 0 5 6 (69331178219794) false = box11434_11_gram2_left := by decide +kernel

private def box11434_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram1_left 0 0 5 6 (69331178219794) true).map Grid.toRows)
private def box11434_11_gram2_right : Option (Grid 12) := box11434_11_gram2_rightRows.map Grid.ofRows
private theorem box11434_11_gram2_right_eq : splitChild? row11434Orientation.signs box11434_11_gram1_left 0 0 5 6 (69331178219794) true = box11434_11_gram2_right := by decide +kernel

private def box11434_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram2_left.bind (run row11434Orientation.signs 4 0xa652a26565a2a265))).map Grid.toRows)
private def box11434_11_gram3_run0 : Option (Grid 12) := box11434_11_gram3_run0Rows.map Grid.ofRows
private theorem box11434_11_gram3_run0_eq : (box11434_11_gram2_left.bind (run row11434Orientation.signs 4 0xa652a26565a2a265)) = box11434_11_gram3_run0 := by decide +kernel

private theorem box11434_11_gram3_run : box11434_11_gram2_left.bind (run row11434Orientation.signs 4 0xa652a26565a2a265) = box11434_11_gram3_run0 :=
  box11434_11_gram3_run0_eq

def box11434_11_gram3 : Tree 12 := .close 4 0xa652a26565a2a265
private theorem box11434_11_gram3_checked : box11434_11_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_11_gram3_run (by decide +kernel)

private theorem box11434_11_gram4_run : box11434_11_gram2_right.bind (run row11434Orientation.signs 0 0x0) = box11434_11_gram2_right :=
  run_from_zero row11434Orientation.signs 0 box11434_11_gram2_right

private def box11434_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram2_right 0 0 5 9 (62735146004891) false).map Grid.toRows)
private def box11434_11_gram4_left : Option (Grid 12) := box11434_11_gram4_leftRows.map Grid.ofRows
private theorem box11434_11_gram4_left_eq : splitChild? row11434Orientation.signs box11434_11_gram2_right 0 0 5 9 (62735146004891) false = box11434_11_gram4_left := by decide +kernel

private def box11434_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram2_right 0 0 5 9 (62735146004891) true).map Grid.toRows)
private def box11434_11_gram4_right : Option (Grid 12) := box11434_11_gram4_rightRows.map Grid.ofRows
private theorem box11434_11_gram4_right_eq : splitChild? row11434Orientation.signs box11434_11_gram2_right 0 0 5 9 (62735146004891) true = box11434_11_gram4_right := by decide +kernel

private theorem box11434_11_gram5_run : box11434_11_gram4_left.bind (run row11434Orientation.signs 0 0x0) = box11434_11_gram4_left :=
  run_from_zero row11434Orientation.signs 0 box11434_11_gram4_left

private def box11434_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram4_left 0 0 5 6 (91248782127142) false).map Grid.toRows)
private def box11434_11_gram5_left : Option (Grid 12) := box11434_11_gram5_leftRows.map Grid.ofRows
private theorem box11434_11_gram5_left_eq : splitChild? row11434Orientation.signs box11434_11_gram4_left 0 0 5 6 (91248782127142) false = box11434_11_gram5_left := by decide +kernel

private def box11434_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram4_left 0 0 5 6 (91248782127142) true).map Grid.toRows)
private def box11434_11_gram5_right : Option (Grid 12) := box11434_11_gram5_rightRows.map Grid.ofRows
private theorem box11434_11_gram5_right_eq : splitChild? row11434Orientation.signs box11434_11_gram4_left 0 0 5 6 (91248782127142) true = box11434_11_gram5_right := by decide +kernel

private def box11434_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram5_left.bind (run row11434Orientation.signs 3 0xa95242a6a265))).map Grid.toRows)
private def box11434_11_gram6_run0 : Option (Grid 12) := box11434_11_gram6_run0Rows.map Grid.ofRows
private theorem box11434_11_gram6_run0_eq : (box11434_11_gram5_left.bind (run row11434Orientation.signs 3 0xa95242a6a265)) = box11434_11_gram6_run0 := by decide +kernel

private theorem box11434_11_gram6_run : box11434_11_gram5_left.bind (run row11434Orientation.signs 3 0xa95242a6a265) = box11434_11_gram6_run0 :=
  box11434_11_gram6_run0_eq

private def box11434_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram6_run0 0 0 5 9 (44115558204994) false).map Grid.toRows)
private def box11434_11_gram6_left : Option (Grid 12) := box11434_11_gram6_leftRows.map Grid.ofRows
private theorem box11434_11_gram6_left_eq : splitChild? row11434Orientation.signs box11434_11_gram6_run0 0 0 5 9 (44115558204994) false = box11434_11_gram6_left := by decide +kernel

private def box11434_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram6_run0 0 0 5 9 (44115558204994) true).map Grid.toRows)
private def box11434_11_gram6_right : Option (Grid 12) := box11434_11_gram6_rightRows.map Grid.ofRows
private theorem box11434_11_gram6_right_eq : splitChild? row11434Orientation.signs box11434_11_gram6_run0 0 0 5 9 (44115558204994) true = box11434_11_gram6_right := by decide +kernel

private def box11434_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram6_left.bind (run row11434Orientation.signs 19 0x2130b19491723270879270327295403182ba97b5b495b295437192a6b59674954295a965a952))).map Grid.toRows)
private def box11434_11_gram7_run0 : Option (Grid 12) := box11434_11_gram7_run0Rows.map Grid.ofRows
private theorem box11434_11_gram7_run0_eq : (box11434_11_gram6_left.bind (run row11434Orientation.signs 19 0x2130b19491723270879270327295403182ba97b5b495b295437192a6b59674954295a965a952)) = box11434_11_gram7_run0 := by decide +kernel

private theorem box11434_11_gram7_run : box11434_11_gram6_left.bind (run row11434Orientation.signs 19 0x2130b19491723270879270327295403182ba97b5b495b295437192a6b59674954295a965a952) = box11434_11_gram7_run0 :=
  box11434_11_gram7_run0_eq

private def box11434_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram7_run0 0 0 5 6 (80289980173468) false).map Grid.toRows)
private def box11434_11_gram7_left : Option (Grid 12) := box11434_11_gram7_leftRows.map Grid.ofRows
private theorem box11434_11_gram7_left_eq : splitChild? row11434Orientation.signs box11434_11_gram7_run0 0 0 5 6 (80289980173468) false = box11434_11_gram7_left := by decide +kernel

private def box11434_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram7_run0 0 0 5 6 (80289980173468) true).map Grid.toRows)
private def box11434_11_gram7_right : Option (Grid 12) := box11434_11_gram7_rightRows.map Grid.ofRows
private theorem box11434_11_gram7_right_eq : splitChild? row11434Orientation.signs box11434_11_gram7_run0 0 0 5 6 (80289980173468) true = box11434_11_gram7_right := by decide +kernel

private def box11434_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram7_left.bind (run row11434Orientation.signs 32 0xa02121a02130a1203210a1b8a0989065b19490542183807390b260b2b892b08250829172a062605250428732813270323241823140314021213043208120321082ba21b897b5b4957295b0a4b19497b2b8928592b17291728172b072a062605250424031432082bab2a692a6ba96b5967295a965a26592654265))).map Grid.toRows)
private def box11434_11_gram8_run0 : Option (Grid 12) := box11434_11_gram8_run0Rows.map Grid.ofRows
private theorem box11434_11_gram8_run0_eq : (box11434_11_gram7_left.bind (run row11434Orientation.signs 32 0xa02121a02130a1203210a1b8a0989065b19490542183807390b260b2b892b08250829172a062605250428732813270323241823140314021213043208120321082ba21b897b5b4957295b0a4b19497b2b8928592b17291728172b072a062605250424031432082bab2a692a6ba96b5967295a965a26592654265)) = box11434_11_gram8_run0 := by decide +kernel

private def box11434_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram8_run0.bind (run row11434Orientation.signs 29 0xa02121a02130a1203210a1b8a0989065b19490542183807390b260b2b892b08250829172a0626052504287328132703232418231403140212130))).map Grid.toRows)
private def box11434_11_gram8_run32 : Option (Grid 12) := box11434_11_gram8_run32Rows.map Grid.ofRows
private theorem box11434_11_gram8_run32_eq : (box11434_11_gram8_run0.bind (run row11434Orientation.signs 29 0xa02121a02130a1203210a1b8a0989065b19490542183807390b260b2b892b08250829172a0626052504287328132703232418231403140212130)) = box11434_11_gram8_run32 := by decide +kernel

private theorem box11434_11_gram8_run : box11434_11_gram7_left.bind (run row11434Orientation.signs 61 0xa02121a02130a1203210a1b8a0989065b19490542183807390b260b2b892b08250829172a062605250428732813270323241823140314021213043208120321082ba21b897b5b4957295b0a4b19497b2b8928592b17291728172b072a062605250424031432082bab2a692a6ba96b5967295a965a26592654265) = box11434_11_gram8_run32 :=
  run_from_eq row11434Orientation.signs 32 29 0xa02121a02130a1203210a1b8a0989065b19490542183807390b260b2b892b08250829172a062605250428732813270323241823140314021213043208120321082ba21b897b5b4957295b0a4b19497b2b8928592b17291728172b072a062605250424031432082bab2a692a6ba96b5967295a965a26592654265 box11434_11_gram8_run0_eq (box11434_11_gram8_run32_eq)

def box11434_11_gram8 : Tree 12 := .close 61 0xa02121a02130a1203210a1b8a0989065b19490542183807390b260b2b892b08250829172a062605250428732813270323241823140314021213043208120321082ba21b897b5b4957295b0a4b19497b2b8928592b17291728172b072a062605250424031432082bab2a692a6ba96b5967295a965a26592654265
private theorem box11434_11_gram8_checked : box11434_11_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box11434_11_gram8_run (by decide +kernel)

private def box11434_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram7_right.bind (run row11434Orientation.signs 15 0x82312130321021838172324121303241432082bab2a6ba96a965a2654265))).map Grid.toRows)
private def box11434_11_gram9_run0 : Option (Grid 12) := box11434_11_gram9_run0Rows.map Grid.ofRows
private theorem box11434_11_gram9_run0_eq : (box11434_11_gram7_right.bind (run row11434Orientation.signs 15 0x82312130321021838172324121303241432082bab2a6ba96a965a2654265)) = box11434_11_gram9_run0 := by decide +kernel

private theorem box11434_11_gram9_run : box11434_11_gram7_right.bind (run row11434Orientation.signs 15 0x82312130321021838172324121303241432082bab2a6ba96a965a2654265) = box11434_11_gram9_run0 :=
  box11434_11_gram9_run0_eq

def box11434_11_gram9 : Tree 12 := .close 15 0x82312130321021838172324121303241432082bab2a6ba96a965a2654265
private theorem box11434_11_gram9_checked : box11434_11_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram9_run (by decide +kernel)

def box11434_11_gram7 : Tree 12 := .split 19 0x2130b19491723270879270327295403182ba97b5b495b295437192a6b59674954295a965a952 5 6 (80289980173468) box11434_11_gram8 box11434_11_gram9
private theorem box11434_11_gram7_checked : box11434_11_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram7_run box11434_11_gram7_left_eq box11434_11_gram7_right_eq box11434_11_gram8_checked box11434_11_gram9_checked

private def box11434_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram6_right.bind (run row11434Orientation.signs 20 0x4031432040314320403143204031432040314320403143204031432040314320403143204031b596))).map Grid.toRows)
private def box11434_11_gram10_run0 : Option (Grid 12) := box11434_11_gram10_run0Rows.map Grid.ofRows
private theorem box11434_11_gram10_run0_eq : (box11434_11_gram6_right.bind (run row11434Orientation.signs 20 0x4031432040314320403143204031432040314320403143204031432040314320403143204031b596)) = box11434_11_gram10_run0 := by decide +kernel

private theorem box11434_11_gram10_run : box11434_11_gram6_right.bind (run row11434Orientation.signs 20 0x4031432040314320403143204031432040314320403143204031432040314320403143204031b596) = box11434_11_gram10_run0 :=
  box11434_11_gram10_run0_eq

private def box11434_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram10_run0 0 0 5 6 (80289980173468) false).map Grid.toRows)
private def box11434_11_gram10_left : Option (Grid 12) := box11434_11_gram10_leftRows.map Grid.ofRows
private theorem box11434_11_gram10_left_eq : splitChild? row11434Orientation.signs box11434_11_gram10_run0 0 0 5 6 (80289980173468) false = box11434_11_gram10_left := by decide +kernel

private def box11434_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram10_run0 0 0 5 6 (80289980173468) true).map Grid.toRows)
private def box11434_11_gram10_right : Option (Grid 12) := box11434_11_gram10_rightRows.map Grid.ofRows
private theorem box11434_11_gram10_right_eq : splitChild? row11434Orientation.signs box11434_11_gram10_run0 0 0 5 6 (80289980173468) true = box11434_11_gram10_right := by decide +kernel

private def box11434_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram10_left.bind (run row11434Orientation.signs 32 0x52a882a6869586a285a28692859282312130321021838172873232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a2659265426540314320))).map Grid.toRows)
private def box11434_11_gram11_run0 : Option (Grid 12) := box11434_11_gram11_run0Rows.map Grid.ofRows
private theorem box11434_11_gram11_run0_eq : (box11434_11_gram10_left.bind (run row11434Orientation.signs 32 0x52a882a6869586a285a28692859282312130321021838172873232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a2659265426540314320)) = box11434_11_gram11_run0 := by decide +kernel

private def box11434_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram11_run0.bind (run row11434Orientation.signs 3 0x52a882a68695))).map Grid.toRows)
private def box11434_11_gram11_run32 : Option (Grid 12) := box11434_11_gram11_run32Rows.map Grid.ofRows
private theorem box11434_11_gram11_run32_eq : (box11434_11_gram11_run0.bind (run row11434Orientation.signs 3 0x52a882a68695)) = box11434_11_gram11_run32 := by decide +kernel

private theorem box11434_11_gram11_run : box11434_11_gram10_left.bind (run row11434Orientation.signs 35 0x52a882a6869586a285a28692859282312130321021838172873232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a2659265426540314320) = box11434_11_gram11_run32 :=
  run_from_eq row11434Orientation.signs 32 3 0x52a882a6869586a285a28692859282312130321021838172873232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a2659265426540314320 box11434_11_gram11_run0_eq (box11434_11_gram11_run32_eq)

def box11434_11_gram11 : Tree 12 := .close 35 0x52a882a6869586a285a28692859282312130321021838172873232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a2659265426540314320
private theorem box11434_11_gram11_checked : box11434_11_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box11434_11_gram11_run (by decide +kernel)

private def box11434_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram10_right.bind (run row11434Orientation.signs 27 0xa295a9828231213032102183817232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a26592654265))).map Grid.toRows)
private def box11434_11_gram12_run0 : Option (Grid 12) := box11434_11_gram12_run0Rows.map Grid.ofRows
private theorem box11434_11_gram12_run0_eq : (box11434_11_gram10_right.bind (run row11434Orientation.signs 27 0xa295a9828231213032102183817232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a26592654265)) = box11434_11_gram12_run0 := by decide +kernel

private theorem box11434_11_gram12_run : box11434_11_gram10_right.bind (run row11434Orientation.signs 27 0xa295a9828231213032102183817232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a26592654265) = box11434_11_gram12_run0 :=
  box11434_11_gram12_run0_eq

def box11434_11_gram12 : Tree 12 := .close 27 0xa295a9828231213032102183817232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a26592654265
private theorem box11434_11_gram12_checked : box11434_11_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram12_run (by decide +kernel)

def box11434_11_gram10 : Tree 12 := .split 20 0x4031432040314320403143204031432040314320403143204031432040314320403143204031b596 5 6 (80289980173468) box11434_11_gram11 box11434_11_gram12
private theorem box11434_11_gram10_checked : box11434_11_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box11434_11_gram10_run box11434_11_gram10_left_eq box11434_11_gram10_right_eq box11434_11_gram11_checked box11434_11_gram12_checked

def box11434_11_gram6 : Tree 12 := .split 3 0xa95242a6a265 5 9 (44115558204994) box11434_11_gram7 box11434_11_gram10
private theorem box11434_11_gram6_checked : box11434_11_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram6_run box11434_11_gram6_left_eq box11434_11_gram6_right_eq box11434_11_gram7_checked box11434_11_gram10_checked

private def box11434_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram5_right.bind (run row11434Orientation.signs 4 0x403143717465a265))).map Grid.toRows)
private def box11434_11_gram13_run0 : Option (Grid 12) := box11434_11_gram13_run0Rows.map Grid.ofRows
private theorem box11434_11_gram13_run0_eq : (box11434_11_gram5_right.bind (run row11434Orientation.signs 4 0x403143717465a265)) = box11434_11_gram13_run0 := by decide +kernel

private theorem box11434_11_gram13_run : box11434_11_gram5_right.bind (run row11434Orientation.signs 4 0x403143717465a265) = box11434_11_gram13_run0 :=
  box11434_11_gram13_run0_eq

private def box11434_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram13_run0 0 0 5 9 (44115558204994) false).map Grid.toRows)
private def box11434_11_gram13_left : Option (Grid 12) := box11434_11_gram13_leftRows.map Grid.ofRows
private theorem box11434_11_gram13_left_eq : splitChild? row11434Orientation.signs box11434_11_gram13_run0 0 0 5 9 (44115558204994) false = box11434_11_gram13_left := by decide +kernel

private def box11434_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram13_run0 0 0 5 9 (44115558204994) true).map Grid.toRows)
private def box11434_11_gram13_right : Option (Grid 12) := box11434_11_gram13_rightRows.map Grid.ofRows
private theorem box11434_11_gram13_right_eq : splitChild? row11434Orientation.signs box11434_11_gram13_run0 0 0 5 9 (44115558204994) true = box11434_11_gram13_right := by decide +kernel

private theorem box11434_11_gram14_run : box11434_11_gram13_left.bind (run row11434Orientation.signs 0 0x0) = box11434_11_gram13_left :=
  run_from_zero row11434Orientation.signs 0 box11434_11_gram13_left

private def box11434_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram13_left 0 0 5 6 (102207584080816) false).map Grid.toRows)
private def box11434_11_gram14_left : Option (Grid 12) := box11434_11_gram14_leftRows.map Grid.ofRows
private theorem box11434_11_gram14_left_eq : splitChild? row11434Orientation.signs box11434_11_gram13_left 0 0 5 6 (102207584080816) false = box11434_11_gram14_left := by decide +kernel

private def box11434_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram13_left 0 0 5 6 (102207584080816) true).map Grid.toRows)
private def box11434_11_gram14_right : Option (Grid 12) := box11434_11_gram14_rightRows.map Grid.ofRows
private theorem box11434_11_gram14_right_eq : splitChild? row11434Orientation.signs box11434_11_gram13_left 0 0 5 6 (102207584080816) true = box11434_11_gram14_right := by decide +kernel

private def box11434_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram14_left.bind (run row11434Orientation.signs 22 0x8231213032102183817232412130432082bab29542658792324182ba92a642a6ba96b596b276a965a465a265))).map Grid.toRows)
private def box11434_11_gram15_run0 : Option (Grid 12) := box11434_11_gram15_run0Rows.map Grid.ofRows
private theorem box11434_11_gram15_run0_eq : (box11434_11_gram14_left.bind (run row11434Orientation.signs 22 0x8231213032102183817232412130432082bab29542658792324182ba92a642a6ba96b596b276a965a465a265)) = box11434_11_gram15_run0 := by decide +kernel

private theorem box11434_11_gram15_run : box11434_11_gram14_left.bind (run row11434Orientation.signs 22 0x8231213032102183817232412130432082bab29542658792324182ba92a642a6ba96b596b276a965a465a265) = box11434_11_gram15_run0 :=
  box11434_11_gram15_run0_eq

def box11434_11_gram15 : Tree 12 := .close 22 0x8231213032102183817232412130432082bab29542658792324182ba92a642a6ba96b596b276a965a465a265
private theorem box11434_11_gram15_checked : box11434_11_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box11434_11_gram15_run (by decide +kernel)

private def box11434_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram14_right.bind (run row11434Orientation.signs 32 0x91829132813232913241932121902130912090a8938291728172a062a952324182ba90b897b5b295b08560854265905487925082b07286ba85ba82ba86a985a6b2a692a642a6ba96b596b2767695a965a26550626052))).map Grid.toRows)
private def box11434_11_gram16_run0 : Option (Grid 12) := box11434_11_gram16_run0Rows.map Grid.ofRows
private theorem box11434_11_gram16_run0_eq : (box11434_11_gram14_right.bind (run row11434Orientation.signs 32 0x91829132813232913241932121902130912090a8938291728172a062a952324182ba90b897b5b295b08560854265905487925082b07286ba85ba82ba86a985a6b2a692a642a6ba96b596b2767695a965a26550626052)) = box11434_11_gram16_run0 := by decide +kernel

private def box11434_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram16_run0.bind (run row11434Orientation.signs 11 0x91829132813232913241932121902130912090a89382))).map Grid.toRows)
private def box11434_11_gram16_run32 : Option (Grid 12) := box11434_11_gram16_run32Rows.map Grid.ofRows
private theorem box11434_11_gram16_run32_eq : (box11434_11_gram16_run0.bind (run row11434Orientation.signs 11 0x91829132813232913241932121902130912090a89382)) = box11434_11_gram16_run32 := by decide +kernel

private theorem box11434_11_gram16_run : box11434_11_gram14_right.bind (run row11434Orientation.signs 43 0x91829132813232913241932121902130912090a8938291728172a062a952324182ba90b897b5b295b08560854265905487925082b07286ba85ba82ba86a985a6b2a692a642a6ba96b596b2767695a965a26550626052) = box11434_11_gram16_run32 :=
  run_from_eq row11434Orientation.signs 32 11 0x91829132813232913241932121902130912090a8938291728172a062a952324182ba90b897b5b295b08560854265905487925082b07286ba85ba82ba86a985a6b2a692a642a6ba96b596b2767695a965a26550626052 box11434_11_gram16_run0_eq (box11434_11_gram16_run32_eq)

def box11434_11_gram16 : Tree 12 := .close 43 0x91829132813232913241932121902130912090a8938291728172a062a952324182ba90b897b5b295b08560854265905487925082b07286ba85ba82ba86a985a6b2a692a642a6ba96b596b2767695a965a26550626052
private theorem box11434_11_gram16_checked : box11434_11_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram16_run (by decide +kernel)

def box11434_11_gram14 : Tree 12 := .split 0 0x0 5 6 (102207584080816) box11434_11_gram15 box11434_11_gram16
private theorem box11434_11_gram14_checked : box11434_11_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram14_run box11434_11_gram14_left_eq box11434_11_gram14_right_eq box11434_11_gram15_checked box11434_11_gram16_checked

private def box11434_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram13_right.bind (run row11434Orientation.signs 1 0xa952))).map Grid.toRows)
private def box11434_11_gram17_run0 : Option (Grid 12) := box11434_11_gram17_run0Rows.map Grid.ofRows
private theorem box11434_11_gram17_run0_eq : (box11434_11_gram13_right.bind (run row11434Orientation.signs 1 0xa952)) = box11434_11_gram17_run0 := by decide +kernel

private theorem box11434_11_gram17_run : box11434_11_gram13_right.bind (run row11434Orientation.signs 1 0xa952) = box11434_11_gram17_run0 :=
  box11434_11_gram17_run0_eq

private def box11434_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram17_run0 0 0 5 6 (102207584080816) false).map Grid.toRows)
private def box11434_11_gram17_left : Option (Grid 12) := box11434_11_gram17_leftRows.map Grid.ofRows
private theorem box11434_11_gram17_left_eq : splitChild? row11434Orientation.signs box11434_11_gram17_run0 0 0 5 6 (102207584080816) false = box11434_11_gram17_left := by decide +kernel

private def box11434_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram17_run0 0 0 5 6 (102207584080816) true).map Grid.toRows)
private def box11434_11_gram17_right : Option (Grid 12) := box11434_11_gram17_rightRows.map Grid.ofRows
private theorem box11434_11_gram17_right_eq : splitChild? row11434Orientation.signs box11434_11_gram17_run0 0 0 5 6 (102207584080816) true = box11434_11_gram17_right := by decide +kernel

private def box11434_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram17_left.bind (run row11434Orientation.signs 27 0x82312130812032102183817232412130432082bab2954295879232414031432082ba92a642a6ba96b5966495b295a9659765a465a265))).map Grid.toRows)
private def box11434_11_gram18_run0 : Option (Grid 12) := box11434_11_gram18_run0Rows.map Grid.ofRows
private theorem box11434_11_gram18_run0_eq : (box11434_11_gram17_left.bind (run row11434Orientation.signs 27 0x82312130812032102183817232412130432082bab2954295879232414031432082ba92a642a6ba96b5966495b295a9659765a465a265)) = box11434_11_gram18_run0 := by decide +kernel

private theorem box11434_11_gram18_run : box11434_11_gram17_left.bind (run row11434Orientation.signs 27 0x82312130812032102183817232412130432082bab2954295879232414031432082ba92a642a6ba96b5966495b295a9659765a465a265) = box11434_11_gram18_run0 :=
  box11434_11_gram18_run0_eq

def box11434_11_gram18 : Tree 12 := .close 27 0x82312130812032102183817232412130432082bab2954295879232414031432082ba92a642a6ba96b5966495b295a9659765a465a265
private theorem box11434_11_gram18_checked : box11434_11_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box11434_11_gram18_run (by decide +kernel)

private def box11434_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram17_right.bind (run row11434Orientation.signs 27 0x312021838172324121304320321082ba2187b276429576854265879285ba82ba85a6b2a692a642a6ba96b596b2768695a9659765a265))).map Grid.toRows)
private def box11434_11_gram19_run0 : Option (Grid 12) := box11434_11_gram19_run0Rows.map Grid.ofRows
private theorem box11434_11_gram19_run0_eq : (box11434_11_gram17_right.bind (run row11434Orientation.signs 27 0x312021838172324121304320321082ba2187b276429576854265879285ba82ba85a6b2a692a642a6ba96b596b2768695a9659765a265)) = box11434_11_gram19_run0 := by decide +kernel

private theorem box11434_11_gram19_run : box11434_11_gram17_right.bind (run row11434Orientation.signs 27 0x312021838172324121304320321082ba2187b276429576854265879285ba82ba85a6b2a692a642a6ba96b596b2768695a9659765a265) = box11434_11_gram19_run0 :=
  box11434_11_gram19_run0_eq

def box11434_11_gram19 : Tree 12 := .close 27 0x312021838172324121304320321082ba2187b276429576854265879285ba82ba85a6b2a692a642a6ba96b596b2768695a9659765a265
private theorem box11434_11_gram19_checked : box11434_11_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram19_run (by decide +kernel)

def box11434_11_gram17 : Tree 12 := .split 1 0xa952 5 6 (102207584080816) box11434_11_gram18 box11434_11_gram19
private theorem box11434_11_gram17_checked : box11434_11_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box11434_11_gram17_run box11434_11_gram17_left_eq box11434_11_gram17_right_eq box11434_11_gram18_checked box11434_11_gram19_checked

def box11434_11_gram13 : Tree 12 := .split 4 0x403143717465a265 5 9 (44115558204994) box11434_11_gram14 box11434_11_gram17
private theorem box11434_11_gram13_checked : box11434_11_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box11434_11_gram13_run box11434_11_gram13_left_eq box11434_11_gram13_right_eq box11434_11_gram14_checked box11434_11_gram17_checked

def box11434_11_gram5 : Tree 12 := .split 0 0x0 5 6 (91248782127142) box11434_11_gram6 box11434_11_gram13
private theorem box11434_11_gram5_checked : box11434_11_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram5_run box11434_11_gram5_left_eq box11434_11_gram5_right_eq box11434_11_gram6_checked box11434_11_gram13_checked

private theorem box11434_11_gram20_run : box11434_11_gram4_right.bind (run row11434Orientation.signs 0 0x0) = box11434_11_gram4_right :=
  run_from_zero row11434Orientation.signs 0 box11434_11_gram4_right

private def box11434_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram4_right 0 0 5 6 (91248782127142) false).map Grid.toRows)
private def box11434_11_gram20_left : Option (Grid 12) := box11434_11_gram20_leftRows.map Grid.ofRows
private theorem box11434_11_gram20_left_eq : splitChild? row11434Orientation.signs box11434_11_gram4_right 0 0 5 6 (91248782127142) false = box11434_11_gram20_left := by decide +kernel

private def box11434_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram4_right 0 0 5 6 (91248782127142) true).map Grid.toRows)
private def box11434_11_gram20_right : Option (Grid 12) := box11434_11_gram20_rightRows.map Grid.ofRows
private theorem box11434_11_gram20_right_eq : splitChild? row11434Orientation.signs box11434_11_gram4_right 0 0 5 6 (91248782127142) true = box11434_11_gram20_right := by decide +kernel

private def box11434_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram20_left.bind (run row11434Orientation.signs 7 0x4031432040314320403142a6a265))).map Grid.toRows)
private def box11434_11_gram21_run0 : Option (Grid 12) := box11434_11_gram21_run0Rows.map Grid.ofRows
private theorem box11434_11_gram21_run0_eq : (box11434_11_gram20_left.bind (run row11434Orientation.signs 7 0x4031432040314320403142a6a265)) = box11434_11_gram21_run0 := by decide +kernel

private theorem box11434_11_gram21_run : box11434_11_gram20_left.bind (run row11434Orientation.signs 7 0x4031432040314320403142a6a265) = box11434_11_gram21_run0 :=
  box11434_11_gram21_run0_eq

private def box11434_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram21_run0 0 0 5 9 (81354733804788) false).map Grid.toRows)
private def box11434_11_gram21_left : Option (Grid 12) := box11434_11_gram21_leftRows.map Grid.ofRows
private theorem box11434_11_gram21_left_eq : splitChild? row11434Orientation.signs box11434_11_gram21_run0 0 0 5 9 (81354733804788) false = box11434_11_gram21_left := by decide +kernel

private def box11434_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram21_run0 0 0 5 9 (81354733804788) true).map Grid.toRows)
private def box11434_11_gram21_right : Option (Grid 12) := box11434_11_gram21_rightRows.map Grid.ofRows
private theorem box11434_11_gram21_right_eq : splitChild? row11434Orientation.signs box11434_11_gram21_run0 0 0 5 9 (81354733804788) true = box11434_11_gram21_right := by decide +kernel

private def box11434_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram21_left.bind (run row11434Orientation.signs 32 0x21832130321082bab2762183859276512130321082bab276519421836152913276512130321082bab27651942183938261529132765132418231214021304320321082bab276769551942183938281726152973287329132324182314031402121402130432082bab27651947654938291323241823140312130432093828172324182314031402121402130432081723241403140212140213043208792324140312130432082bab27676957495324140312130432097b5429532414031432042a6b5966495926540314320))).map Grid.toRows)
private def box11434_11_gram22_run0 : Option (Grid 12) := box11434_11_gram22_run0Rows.map Grid.ofRows
private theorem box11434_11_gram22_run0_eq : (box11434_11_gram21_left.bind (run row11434Orientation.signs 32 0x21832130321082bab2762183859276512130321082bab276519421836152913276512130321082bab27651942183938261529132765132418231214021304320321082bab276769551942183938281726152973287329132324182314031402121402130432082bab27651947654938291323241823140312130432093828172324182314031402121402130432081723241403140212140213043208792324140312130432082bab27676957495324140312130432097b5429532414031432042a6b5966495926540314320)) = box11434_11_gram22_run0 := by decide +kernel

private def box11434_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram22_run0.bind (run row11434Orientation.signs 32 0x21832130321082bab2762183859276512130321082bab276519421836152913276512130321082bab27651942183938261529132765132418231214021304320321082bab276769551942183938281726152973287329132324182314031402121402130432082bab27651947654938291323241823140312130432093828172324182314031402121402130))).map Grid.toRows)
private def box11434_11_gram22_run32 : Option (Grid 12) := box11434_11_gram22_run32Rows.map Grid.ofRows
private theorem box11434_11_gram22_run32_eq : (box11434_11_gram22_run0.bind (run row11434Orientation.signs 32 0x21832130321082bab2762183859276512130321082bab276519421836152913276512130321082bab27651942183938261529132765132418231214021304320321082bab276769551942183938281726152973287329132324182314031402121402130432082bab27651947654938291323241823140312130432093828172324182314031402121402130)) = box11434_11_gram22_run32 := by decide +kernel

private def box11434_11_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram22_run32.bind (run row11434Orientation.signs 32 0x21832130321082bab2762183859276512130321082bab276519421836152913276512130321082bab27651942183938261529132765132418231214021304320321082bab276769551942183))).map Grid.toRows)
private def box11434_11_gram22_run64 : Option (Grid 12) := box11434_11_gram22_run64Rows.map Grid.ofRows
private theorem box11434_11_gram22_run64_eq : (box11434_11_gram22_run32.bind (run row11434Orientation.signs 32 0x21832130321082bab2762183859276512130321082bab276519421836152913276512130321082bab27651942183938261529132765132418231214021304320321082bab276769551942183)) = box11434_11_gram22_run64 := by decide +kernel

private def box11434_11_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram22_run64.bind (run row11434Orientation.signs 6 0x21832130321082bab2762183))).map Grid.toRows)
private def box11434_11_gram22_run96 : Option (Grid 12) := box11434_11_gram22_run96Rows.map Grid.ofRows
private theorem box11434_11_gram22_run96_eq : (box11434_11_gram22_run64.bind (run row11434Orientation.signs 6 0x21832130321082bab2762183)) = box11434_11_gram22_run96 := by decide +kernel

private theorem box11434_11_gram22_run : box11434_11_gram21_left.bind (run row11434Orientation.signs 102 0x21832130321082bab2762183859276512130321082bab276519421836152913276512130321082bab27651942183938261529132765132418231214021304320321082bab276769551942183938281726152973287329132324182314031402121402130432082bab27651947654938291323241823140312130432093828172324182314031402121402130432081723241403140212140213043208792324140312130432082bab27676957495324140312130432097b5429532414031432042a6b5966495926540314320) = box11434_11_gram22_run96 :=
  run_from_eq row11434Orientation.signs 32 70 0x21832130321082bab2762183859276512130321082bab276519421836152913276512130321082bab27651942183938261529132765132418231214021304320321082bab276769551942183938281726152973287329132324182314031402121402130432082bab27651947654938291323241823140312130432093828172324182314031402121402130432081723241403140212140213043208792324140312130432082bab27676957495324140312130432097b5429532414031432042a6b5966495926540314320 box11434_11_gram22_run0_eq (run_from_eq row11434Orientation.signs 32 38 0x21832130321082bab2762183859276512130321082bab276519421836152913276512130321082bab27651942183938261529132765132418231214021304320321082bab276769551942183938281726152973287329132324182314031402121402130432082bab27651947654938291323241823140312130432093828172324182314031402121402130 box11434_11_gram22_run32_eq (run_from_eq row11434Orientation.signs 32 6 0x21832130321082bab2762183859276512130321082bab276519421836152913276512130321082bab27651942183938261529132765132418231214021304320321082bab276769551942183 box11434_11_gram22_run64_eq (box11434_11_gram22_run96_eq)))

private def box11434_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram22_run96 0 0 5 6 (80289980173468) false).map Grid.toRows)
private def box11434_11_gram22_left : Option (Grid 12) := box11434_11_gram22_leftRows.map Grid.ofRows
private theorem box11434_11_gram22_left_eq : splitChild? row11434Orientation.signs box11434_11_gram22_run96 0 0 5 6 (80289980173468) false = box11434_11_gram22_left := by decide +kernel

private def box11434_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram22_run96 0 0 5 6 (80289980173468) true).map Grid.toRows)
private def box11434_11_gram22_right : Option (Grid 12) := box11434_11_gram22_rightRows.map Grid.ofRows
private theorem box11434_11_gram22_right_eq : splitChild? row11434Orientation.signs box11434_11_gram22_run96 0 0 5 6 (80289980173468) true = box11434_11_gram22_right := by decide +kernel

private def box11434_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram22_left.bind (run row11434Orientation.signs 6 0xa29892a6a965823121303210))).map Grid.toRows)
private def box11434_11_gram23_run0 : Option (Grid 12) := box11434_11_gram23_run0Rows.map Grid.ofRows
private theorem box11434_11_gram23_run0_eq : (box11434_11_gram22_left.bind (run row11434Orientation.signs 6 0xa29892a6a965823121303210)) = box11434_11_gram23_run0 := by decide +kernel

private theorem box11434_11_gram23_run : box11434_11_gram22_left.bind (run row11434Orientation.signs 6 0xa29892a6a965823121303210) = box11434_11_gram23_run0 :=
  box11434_11_gram23_run0_eq

def box11434_11_gram23 : Tree 12 := .close 6 0xa29892a6a965823121303210
private theorem box11434_11_gram23_checked : box11434_11_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box11434_11_gram23_run (by decide +kernel)

private def box11434_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram22_right.bind (run row11434Orientation.signs 9 0x82a686a5a26585a285628652823121303210))).map Grid.toRows)
private def box11434_11_gram24_run0 : Option (Grid 12) := box11434_11_gram24_run0Rows.map Grid.ofRows
private theorem box11434_11_gram24_run0_eq : (box11434_11_gram22_right.bind (run row11434Orientation.signs 9 0x82a686a5a26585a285628652823121303210)) = box11434_11_gram24_run0 := by decide +kernel

private theorem box11434_11_gram24_run : box11434_11_gram22_right.bind (run row11434Orientation.signs 9 0x82a686a5a26585a285628652823121303210) = box11434_11_gram24_run0 :=
  box11434_11_gram24_run0_eq

def box11434_11_gram24 : Tree 12 := .close 9 0x82a686a5a26585a285628652823121303210
private theorem box11434_11_gram24_checked : box11434_11_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram24_run (by decide +kernel)

def box11434_11_gram22 : Tree 12 := .split 102 0x21832130321082bab2762183859276512130321082bab276519421836152913276512130321082bab27651942183938261529132765132418231214021304320321082bab276769551942183938281726152973287329132324182314031402121402130432082bab27651947654938291323241823140312130432093828172324182314031402121402130432081723241403140212140213043208792324140312130432082bab27676957495324140312130432097b5429532414031432042a6b5966495926540314320 5 6 (80289980173468) box11434_11_gram23 box11434_11_gram24
private theorem box11434_11_gram22_checked : box11434_11_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram22_run box11434_11_gram22_left_eq box11434_11_gram22_right_eq box11434_11_gram23_checked box11434_11_gram24_checked

private def box11434_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram21_right.bind (run row11434Orientation.signs 32 0x82ba76b9b27681729732324140314021214021304320324140312130432076b9879297323241403140212130432082ba32414031213043203241403121304320b276324140312130432076b932414031213043209732324121303241403121304320324140312130432042659372324140312130432042a6649582953295976540314320))).map Grid.toRows)
private def box11434_11_gram25_run0 : Option (Grid 12) := box11434_11_gram25_run0Rows.map Grid.ofRows
private theorem box11434_11_gram25_run0_eq : (box11434_11_gram21_right.bind (run row11434Orientation.signs 32 0x82ba76b9b27681729732324140314021214021304320324140312130432076b9879297323241403140212130432082ba32414031213043203241403121304320b276324140312130432076b932414031213043209732324121303241403121304320324140312130432042659372324140312130432042a6649582953295976540314320)) = box11434_11_gram25_run0 := by decide +kernel

private def box11434_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram25_run0.bind (run row11434Orientation.signs 32 0x82ba76b9b27681729732324140314021214021304320324140312130432076b9879297323241403140212130432082ba32414031213043203241403121304320b2763241))).map Grid.toRows)
private def box11434_11_gram25_run32 : Option (Grid 12) := box11434_11_gram25_run32Rows.map Grid.ofRows
private theorem box11434_11_gram25_run32_eq : (box11434_11_gram25_run0.bind (run row11434Orientation.signs 32 0x82ba76b9b27681729732324140314021214021304320324140312130432076b9879297323241403140212130432082ba32414031213043203241403121304320b2763241)) = box11434_11_gram25_run32 := by decide +kernel

private def box11434_11_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram25_run32.bind (run row11434Orientation.signs 2 0x82ba76b9))).map Grid.toRows)
private def box11434_11_gram25_run64 : Option (Grid 12) := box11434_11_gram25_run64Rows.map Grid.ofRows
private theorem box11434_11_gram25_run64_eq : (box11434_11_gram25_run32.bind (run row11434Orientation.signs 2 0x82ba76b9)) = box11434_11_gram25_run64 := by decide +kernel

private theorem box11434_11_gram25_run : box11434_11_gram21_right.bind (run row11434Orientation.signs 66 0x82ba76b9b27681729732324140314021214021304320324140312130432076b9879297323241403140212130432082ba32414031213043203241403121304320b276324140312130432076b932414031213043209732324121303241403121304320324140312130432042659372324140312130432042a6649582953295976540314320) = box11434_11_gram25_run64 :=
  run_from_eq row11434Orientation.signs 32 34 0x82ba76b9b27681729732324140314021214021304320324140312130432076b9879297323241403140212130432082ba32414031213043203241403121304320b276324140312130432076b932414031213043209732324121303241403121304320324140312130432042659372324140312130432042a6649582953295976540314320 box11434_11_gram25_run0_eq (run_from_eq row11434Orientation.signs 32 2 0x82ba76b9b27681729732324140314021214021304320324140312130432076b9879297323241403140212130432082ba32414031213043203241403121304320b2763241 box11434_11_gram25_run32_eq (box11434_11_gram25_run64_eq))

private def box11434_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram25_run64 0 0 5 6 (80289980173468) false).map Grid.toRows)
private def box11434_11_gram25_left : Option (Grid 12) := box11434_11_gram25_leftRows.map Grid.ofRows
private theorem box11434_11_gram25_left_eq : splitChild? row11434Orientation.signs box11434_11_gram25_run64 0 0 5 6 (80289980173468) false = box11434_11_gram25_left := by decide +kernel

private def box11434_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram25_run64 0 0 5 6 (80289980173468) true).map Grid.toRows)
private def box11434_11_gram25_right : Option (Grid 12) := box11434_11_gram25_rightRows.map Grid.ofRows
private theorem box11434_11_gram25_right_eq : splitChild? row11434Orientation.signs box11434_11_gram25_run64 0 0 5 6 (80289980173468) true = box11434_11_gram25_right := by decide +kernel

private def box11434_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram25_left.bind (run row11434Orientation.signs 32 0x312021baa1b8b2a8b1a8ba96b276b17551949143a9829382a152b1329132813271323241823121304320321082ba76b9b3a8b27697b5b195426551942183a3929382b17281728732913232418231403121402130432082ba76b9ba96b596b27664954295a9659765a26592659382817297323241823140314021214021304320))).map Grid.toRows)
private def box11434_11_gram26_run0 : Option (Grid 12) := box11434_11_gram26_run0Rows.map Grid.ofRows
private theorem box11434_11_gram26_run0_eq : (box11434_11_gram25_left.bind (run row11434Orientation.signs 32 0x312021baa1b8b2a8b1a8ba96b276b17551949143a9829382a152b1329132813271323241823121304320321082ba76b9b3a8b27697b5b195426551942183a3929382b17281728732913232418231403121402130432082ba76b9ba96b596b27664954295a9659765a26592659382817297323241823140314021214021304320)) = box11434_11_gram26_run0 := by decide +kernel

private def box11434_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram26_run0.bind (run row11434Orientation.signs 32 0x312021baa1b8b2a8b1a8ba96b276b17551949143a9829382a152b1329132813271323241823121304320321082ba76b9b3a8b27697b5b195426551942183a392))).map Grid.toRows)
private def box11434_11_gram26_run32 : Option (Grid 12) := box11434_11_gram26_run32Rows.map Grid.ofRows
private theorem box11434_11_gram26_run32_eq : (box11434_11_gram26_run0.bind (run row11434Orientation.signs 32 0x312021baa1b8b2a8b1a8ba96b276b17551949143a9829382a152b1329132813271323241823121304320321082ba76b9b3a8b27697b5b195426551942183a392)) = box11434_11_gram26_run32 := by decide +kernel

private theorem box11434_11_gram26_run : box11434_11_gram25_left.bind (run row11434Orientation.signs 64 0x312021baa1b8b2a8b1a8ba96b276b17551949143a9829382a152b1329132813271323241823121304320321082ba76b9b3a8b27697b5b195426551942183a3929382b17281728732913232418231403121402130432082ba76b9ba96b596b27664954295a9659765a26592659382817297323241823140314021214021304320) = box11434_11_gram26_run32 :=
  run_from_eq row11434Orientation.signs 32 32 0x312021baa1b8b2a8b1a8ba96b276b17551949143a9829382a152b1329132813271323241823121304320321082ba76b9b3a8b27697b5b195426551942183a3929382b17281728732913232418231403121402130432082ba76b9ba96b596b27664954295a9659765a26592659382817297323241823140314021214021304320 box11434_11_gram26_run0_eq (box11434_11_gram26_run32_eq)

def box11434_11_gram26 : Tree 12 := .close 64 0x312021baa1b8b2a8b1a8ba96b276b17551949143a9829382a152b1329132813271323241823121304320321082ba76b9b3a8b27697b5b195426551942183a3929382b17281728732913232418231403121402130432082ba76b9ba96b596b27664954295a9659765a26592659382817297323241823140314021214021304320
private theorem box11434_11_gram26_checked : box11434_11_gram26.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box11434_11_gram26_run (by decide +kernel)

private def box11434_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram25_right.bind (run row11434Orientation.signs 32 0x83212130321082bab2762183ba8281323241823121304320321082ba76b997b6b276426521838172873232412130432082ba76b9b2a964954295a9659765a2659265))).map Grid.toRows)
private def box11434_11_gram27_run0 : Option (Grid 12) := box11434_11_gram27_run0Rows.map Grid.ofRows
private theorem box11434_11_gram27_run0_eq : (box11434_11_gram25_right.bind (run row11434Orientation.signs 32 0x83212130321082bab2762183ba8281323241823121304320321082ba76b997b6b276426521838172873232412130432082ba76b9b2a964954295a9659765a2659265)) = box11434_11_gram27_run0 := by decide +kernel

private def box11434_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram27_run0.bind (run row11434Orientation.signs 1 0x8321))).map Grid.toRows)
private def box11434_11_gram27_run32 : Option (Grid 12) := box11434_11_gram27_run32Rows.map Grid.ofRows
private theorem box11434_11_gram27_run32_eq : (box11434_11_gram27_run0.bind (run row11434Orientation.signs 1 0x8321)) = box11434_11_gram27_run32 := by decide +kernel

private theorem box11434_11_gram27_run : box11434_11_gram25_right.bind (run row11434Orientation.signs 33 0x83212130321082bab2762183ba8281323241823121304320321082ba76b997b6b276426521838172873232412130432082ba76b9b2a964954295a9659765a2659265) = box11434_11_gram27_run32 :=
  run_from_eq row11434Orientation.signs 32 1 0x83212130321082bab2762183ba8281323241823121304320321082ba76b997b6b276426521838172873232412130432082ba76b9b2a964954295a9659765a2659265 box11434_11_gram27_run0_eq (box11434_11_gram27_run32_eq)

def box11434_11_gram27 : Tree 12 := .close 33 0x83212130321082bab2762183ba8281323241823121304320321082ba76b997b6b276426521838172873232412130432082ba76b9b2a964954295a9659765a2659265
private theorem box11434_11_gram27_checked : box11434_11_gram27.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram27_run (by decide +kernel)

def box11434_11_gram25 : Tree 12 := .split 66 0x82ba76b9b27681729732324140314021214021304320324140312130432076b9879297323241403140212130432082ba32414031213043203241403121304320b276324140312130432076b932414031213043209732324121303241403121304320324140312130432042659372324140312130432042a6649582953295976540314320 5 6 (80289980173468) box11434_11_gram26 box11434_11_gram27
private theorem box11434_11_gram25_checked : box11434_11_gram25.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box11434_11_gram25_run box11434_11_gram25_left_eq box11434_11_gram25_right_eq box11434_11_gram26_checked box11434_11_gram27_checked

def box11434_11_gram21 : Tree 12 := .split 7 0x4031432040314320403142a6a265 5 9 (81354733804788) box11434_11_gram22 box11434_11_gram25
private theorem box11434_11_gram21_checked : box11434_11_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram21_run box11434_11_gram21_left_eq box11434_11_gram21_right_eq box11434_11_gram22_checked box11434_11_gram25_checked

private def box11434_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram20_right.bind (run row11434Orientation.signs 5 0x403197b676b99765a265))).map Grid.toRows)
private def box11434_11_gram28_run0 : Option (Grid 12) := box11434_11_gram28_run0Rows.map Grid.ofRows
private theorem box11434_11_gram28_run0_eq : (box11434_11_gram20_right.bind (run row11434Orientation.signs 5 0x403197b676b99765a265)) = box11434_11_gram28_run0 := by decide +kernel

private theorem box11434_11_gram28_run : box11434_11_gram20_right.bind (run row11434Orientation.signs 5 0x403197b676b99765a265) = box11434_11_gram28_run0 :=
  box11434_11_gram28_run0_eq

private def box11434_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram28_run0 0 0 5 9 (81354733804788) false).map Grid.toRows)
private def box11434_11_gram28_left : Option (Grid 12) := box11434_11_gram28_leftRows.map Grid.ofRows
private theorem box11434_11_gram28_left_eq : splitChild? row11434Orientation.signs box11434_11_gram28_run0 0 0 5 9 (81354733804788) false = box11434_11_gram28_left := by decide +kernel

private def box11434_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram28_run0 0 0 5 9 (81354733804788) true).map Grid.toRows)
private def box11434_11_gram28_right : Option (Grid 12) := box11434_11_gram28_rightRows.map Grid.ofRows
private theorem box11434_11_gram28_right_eq : splitChild? row11434Orientation.signs box11434_11_gram28_run0 0 0 5 9 (81354733804788) true = box11434_11_gram28_right := by decide +kernel

private def box11434_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram28_left.bind (run row11434Orientation.signs 13 0x97b676b997b6879282ba76b997b6b27676b997b676b997b676b9))).map Grid.toRows)
private def box11434_11_gram29_run0 : Option (Grid 12) := box11434_11_gram29_run0Rows.map Grid.ofRows
private theorem box11434_11_gram29_run0_eq : (box11434_11_gram28_left.bind (run row11434Orientation.signs 13 0x97b676b997b6879282ba76b997b6b27676b997b676b997b676b9)) = box11434_11_gram29_run0 := by decide +kernel

private theorem box11434_11_gram29_run : box11434_11_gram28_left.bind (run row11434Orientation.signs 13 0x97b676b997b6879282ba76b997b6b27676b997b676b997b676b9) = box11434_11_gram29_run0 :=
  box11434_11_gram29_run0_eq

private def box11434_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram29_run0 0 0 5 6 (102207584080816) false).map Grid.toRows)
private def box11434_11_gram29_left : Option (Grid 12) := box11434_11_gram29_leftRows.map Grid.ofRows
private theorem box11434_11_gram29_left_eq : splitChild? row11434Orientation.signs box11434_11_gram29_run0 0 0 5 6 (102207584080816) false = box11434_11_gram29_left := by decide +kernel

private def box11434_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_11_gram29_run0 0 0 5 6 (102207584080816) true).map Grid.toRows)
private def box11434_11_gram29_right : Option (Grid 12) := box11434_11_gram29_rightRows.map Grid.ofRows
private theorem box11434_11_gram29_right_eq : splitChild? row11434Orientation.signs box11434_11_gram29_run0 0 0 5 6 (102207584080816) true = box11434_11_gram29_right := by decide +kernel

private def box11434_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram29_left.bind (run row11434Orientation.signs 21 0x8231213032102183817232412130432082baba96a9654265a95232414031432042a66495a465a2659265))).map Grid.toRows)
private def box11434_11_gram30_run0 : Option (Grid 12) := box11434_11_gram30_run0Rows.map Grid.ofRows
private theorem box11434_11_gram30_run0_eq : (box11434_11_gram29_left.bind (run row11434Orientation.signs 21 0x8231213032102183817232412130432082baba96a9654265a95232414031432042a66495a465a2659265)) = box11434_11_gram30_run0 := by decide +kernel

private theorem box11434_11_gram30_run : box11434_11_gram29_left.bind (run row11434Orientation.signs 21 0x8231213032102183817232412130432082baba96a9654265a95232414031432042a66495a465a2659265) = box11434_11_gram30_run0 :=
  box11434_11_gram30_run0_eq

def box11434_11_gram30 : Tree 12 := .close 21 0x8231213032102183817232412130432082baba96a9654265a95232414031432042a66495a465a2659265
private theorem box11434_11_gram30_checked : box11434_11_gram30.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box11434_11_gram30_run (by decide +kernel)

private def box11434_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram29_right.bind (run row11434Orientation.signs 27 0x9752973272818231872182302130321082ba218792a6ba96b276a965a9b28792817282ba76b997b682a6b276869576959765a2659265))).map Grid.toRows)
private def box11434_11_gram31_run0 : Option (Grid 12) := box11434_11_gram31_run0Rows.map Grid.ofRows
private theorem box11434_11_gram31_run0_eq : (box11434_11_gram29_right.bind (run row11434Orientation.signs 27 0x9752973272818231872182302130321082ba218792a6ba96b276a965a9b28792817282ba76b997b682a6b276869576959765a2659265)) = box11434_11_gram31_run0 := by decide +kernel

private theorem box11434_11_gram31_run : box11434_11_gram29_right.bind (run row11434Orientation.signs 27 0x9752973272818231872182302130321082ba218792a6ba96b276a965a9b28792817282ba76b997b682a6b276869576959765a2659265) = box11434_11_gram31_run0 :=
  box11434_11_gram31_run0_eq

def box11434_11_gram31 : Tree 12 := .close 27 0x9752973272818231872182302130321082ba218792a6ba96b276a965a9b28792817282ba76b997b682a6b276869576959765a2659265
private theorem box11434_11_gram31_checked : box11434_11_gram31.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram31_run (by decide +kernel)

def box11434_11_gram29 : Tree 12 := .split 13 0x97b676b997b6879282ba76b997b6b27676b997b676b997b676b9 5 6 (102207584080816) box11434_11_gram30 box11434_11_gram31
private theorem box11434_11_gram29_checked : box11434_11_gram29.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram29_run box11434_11_gram29_left_eq box11434_11_gram29_right_eq box11434_11_gram30_checked box11434_11_gram31_checked

private def box11434_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_11_gram28_right.bind (run row11434Orientation.signs 25 0x82312130321021832130321082bab276218381722130321082ba76b9218797b6b276879282ba76b997b6b276769582959765))).map Grid.toRows)
private def box11434_11_gram32_run0 : Option (Grid 12) := box11434_11_gram32_run0Rows.map Grid.ofRows
private theorem box11434_11_gram32_run0_eq : (box11434_11_gram28_right.bind (run row11434Orientation.signs 25 0x82312130321021832130321082bab276218381722130321082ba76b9218797b6b276879282ba76b997b6b276769582959765)) = box11434_11_gram32_run0 := by decide +kernel

private theorem box11434_11_gram32_run : box11434_11_gram28_right.bind (run row11434Orientation.signs 25 0x82312130321021832130321082bab276218381722130321082ba76b9218797b6b276879282ba76b997b6b276769582959765) = box11434_11_gram32_run0 :=
  box11434_11_gram32_run0_eq

def box11434_11_gram32 : Tree 12 := .close 25 0x82312130321021832130321082bab276218381722130321082ba76b9218797b6b276879282ba76b997b6b276769582959765
private theorem box11434_11_gram32_checked : box11434_11_gram32.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box11434_11_gram32_run (by decide +kernel)

def box11434_11_gram28 : Tree 12 := .split 5 0x403197b676b99765a265 5 9 (81354733804788) box11434_11_gram29 box11434_11_gram32
private theorem box11434_11_gram28_checked : box11434_11_gram28.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box11434_11_gram28_run box11434_11_gram28_left_eq box11434_11_gram28_right_eq box11434_11_gram29_checked box11434_11_gram32_checked

def box11434_11_gram20 : Tree 12 := .split 0 0x0 5 6 (91248782127142) box11434_11_gram21 box11434_11_gram28
private theorem box11434_11_gram20_checked : box11434_11_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_11_gram20_run box11434_11_gram20_left_eq box11434_11_gram20_right_eq box11434_11_gram21_checked box11434_11_gram28_checked

def box11434_11_gram4 : Tree 12 := .split 0 0x0 5 9 (62735146004891) box11434_11_gram5 box11434_11_gram20
private theorem box11434_11_gram4_checked : box11434_11_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_11_gram4_run box11434_11_gram4_left_eq box11434_11_gram4_right_eq box11434_11_gram5_checked box11434_11_gram20_checked

def box11434_11_gram2 : Tree 12 := .split 0 0x0 5 6 (69331178219794) box11434_11_gram3 box11434_11_gram4
theorem box11434_11_gram2_checked : box11434_11_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram2_run box11434_11_gram2_left_eq box11434_11_gram2_right_eq box11434_11_gram3_checked box11434_11_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
