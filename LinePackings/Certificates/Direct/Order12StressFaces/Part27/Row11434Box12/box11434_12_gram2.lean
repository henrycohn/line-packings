module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box12.Bounds

/-! # Gram checks for row 11434 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11434_12_gram2_run : box11434_12_gram1_left.bind (run row11434Orientation.signs 0 0x0) = box11434_12_gram1_left :=
  run_from_zero row11434Orientation.signs 0 box11434_12_gram1_left

private def box11434_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram1_left 0 0 5 6 (69671765061149) false).map Grid.toRows)
private def box11434_12_gram2_left : Option (Grid 12) := box11434_12_gram2_leftRows.map Grid.ofRows
private theorem box11434_12_gram2_left_eq : splitChild? row11434Orientation.signs box11434_12_gram1_left 0 0 5 6 (69671765061149) false = box11434_12_gram2_left := by decide +kernel

private def box11434_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram1_left 0 0 5 6 (69671765061149) true).map Grid.toRows)
private def box11434_12_gram2_right : Option (Grid 12) := box11434_12_gram2_rightRows.map Grid.ofRows
private theorem box11434_12_gram2_right_eq : splitChild? row11434Orientation.signs box11434_12_gram1_left 0 0 5 6 (69671765061149) true = box11434_12_gram2_right := by decide +kernel

private def box11434_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram2_left.bind (run row11434Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box11434_12_gram3_run0 : Option (Grid 12) := box11434_12_gram3_run0Rows.map Grid.ofRows
private theorem box11434_12_gram3_run0_eq : (box11434_12_gram2_left.bind (run row11434Orientation.signs 2 0xa652a265)) = box11434_12_gram3_run0 := by decide +kernel

private theorem box11434_12_gram3_run : box11434_12_gram2_left.bind (run row11434Orientation.signs 2 0xa652a265) = box11434_12_gram3_run0 :=
  box11434_12_gram3_run0_eq

def box11434_12_gram3 : Tree 12 := .close 2 0xa652a265
private theorem box11434_12_gram3_checked : box11434_12_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_12_gram3_run (by decide +kernel)

private theorem box11434_12_gram4_run : box11434_12_gram2_right.bind (run row11434Orientation.signs 0 0x0) = box11434_12_gram2_right :=
  run_from_zero row11434Orientation.signs 0 box11434_12_gram2_right

private def box11434_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram2_right 0 0 5 9 (63207769767917) false).map Grid.toRows)
private def box11434_12_gram4_left : Option (Grid 12) := box11434_12_gram4_leftRows.map Grid.ofRows
private theorem box11434_12_gram4_left_eq : splitChild? row11434Orientation.signs box11434_12_gram2_right 0 0 5 9 (63207769767917) false = box11434_12_gram4_left := by decide +kernel

private def box11434_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram2_right 0 0 5 9 (63207769767917) true).map Grid.toRows)
private def box11434_12_gram4_right : Option (Grid 12) := box11434_12_gram4_rightRows.map Grid.ofRows
private theorem box11434_12_gram4_right_eq : splitChild? row11434Orientation.signs box11434_12_gram2_right 0 0 5 9 (63207769767917) true = box11434_12_gram4_right := by decide +kernel

private theorem box11434_12_gram5_run : box11434_12_gram4_left.bind (run row11434Orientation.signs 0 0x0) = box11434_12_gram4_left :=
  run_from_zero row11434Orientation.signs 0 box11434_12_gram4_left

private def box11434_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram4_left 0 0 5 6 (91213566849494) false).map Grid.toRows)
private def box11434_12_gram5_left : Option (Grid 12) := box11434_12_gram5_leftRows.map Grid.ofRows
private theorem box11434_12_gram5_left_eq : splitChild? row11434Orientation.signs box11434_12_gram4_left 0 0 5 6 (91213566849494) false = box11434_12_gram5_left := by decide +kernel

private def box11434_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram4_left 0 0 5 6 (91213566849494) true).map Grid.toRows)
private def box11434_12_gram5_right : Option (Grid 12) := box11434_12_gram5_rightRows.map Grid.ofRows
private theorem box11434_12_gram5_right_eq : splitChild? row11434Orientation.signs box11434_12_gram4_left 0 0 5 6 (91213566849494) true = box11434_12_gram5_right := by decide +kernel

private def box11434_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram5_left.bind (run row11434Orientation.signs 2 0xa952a265))).map Grid.toRows)
private def box11434_12_gram6_run0 : Option (Grid 12) := box11434_12_gram6_run0Rows.map Grid.ofRows
private theorem box11434_12_gram6_run0_eq : (box11434_12_gram5_left.bind (run row11434Orientation.signs 2 0xa952a265)) = box11434_12_gram6_run0 := by decide +kernel

private theorem box11434_12_gram6_run : box11434_12_gram5_left.bind (run row11434Orientation.signs 2 0xa952a265) = box11434_12_gram6_run0 :=
  box11434_12_gram6_run0_eq

private def box11434_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram6_run0 0 0 5 9 (44897965626187) false).map Grid.toRows)
private def box11434_12_gram6_left : Option (Grid 12) := box11434_12_gram6_leftRows.map Grid.ofRows
private theorem box11434_12_gram6_left_eq : splitChild? row11434Orientation.signs box11434_12_gram6_run0 0 0 5 9 (44897965626187) false = box11434_12_gram6_left := by decide +kernel

private def box11434_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram6_run0 0 0 5 9 (44897965626187) true).map Grid.toRows)
private def box11434_12_gram6_right : Option (Grid 12) := box11434_12_gram6_rightRows.map Grid.ofRows
private theorem box11434_12_gram6_right_eq : splitChild? row11434Orientation.signs box11434_12_gram6_run0 0 0 5 9 (44897965626187) true = box11434_12_gram6_right := by decide +kernel

private def box11434_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram6_left.bind (run row11434Orientation.signs 9 0xb194917242a67295403197b5b495b5969265))).map Grid.toRows)
private def box11434_12_gram7_run0 : Option (Grid 12) := box11434_12_gram7_run0Rows.map Grid.ofRows
private theorem box11434_12_gram7_run0_eq : (box11434_12_gram6_left.bind (run row11434Orientation.signs 9 0xb194917242a67295403197b5b495b5969265)) = box11434_12_gram7_run0 := by decide +kernel

private theorem box11434_12_gram7_run : box11434_12_gram6_left.bind (run row11434Orientation.signs 9 0xb194917242a67295403197b5b495b5969265) = box11434_12_gram7_run0 :=
  box11434_12_gram7_run0_eq

private def box11434_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram7_run0 0 0 5 6 (80442665955321) false).map Grid.toRows)
private def box11434_12_gram7_left : Option (Grid 12) := box11434_12_gram7_leftRows.map Grid.ofRows
private theorem box11434_12_gram7_left_eq : splitChild? row11434Orientation.signs box11434_12_gram7_run0 0 0 5 6 (80442665955321) false = box11434_12_gram7_left := by decide +kernel

private def box11434_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram7_run0 0 0 5 6 (80442665955321) true).map Grid.toRows)
private def box11434_12_gram7_right : Option (Grid 12) := box11434_12_gram7_rightRows.map Grid.ofRows
private theorem box11434_12_gram7_right_eq : splitChild? row11434Orientation.signs box11434_12_gram7_run0 0 0 5 6 (80442665955321) true = box11434_12_gram7_right := by decide +kernel

private def box11434_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram7_left.bind (run row11434Orientation.signs 27 0x8231213032102183324121304320321082ba21b8b194b892b172917281724031432082bab2a692a6ba96b2957295a965a26592654265))).map Grid.toRows)
private def box11434_12_gram8_run0 : Option (Grid 12) := box11434_12_gram8_run0Rows.map Grid.ofRows
private theorem box11434_12_gram8_run0_eq : (box11434_12_gram7_left.bind (run row11434Orientation.signs 27 0x8231213032102183324121304320321082ba21b8b194b892b172917281724031432082bab2a692a6ba96b2957295a965a26592654265)) = box11434_12_gram8_run0 := by decide +kernel

private theorem box11434_12_gram8_run : box11434_12_gram7_left.bind (run row11434Orientation.signs 27 0x8231213032102183324121304320321082ba21b8b194b892b172917281724031432082bab2a692a6ba96b2957295a965a26592654265) = box11434_12_gram8_run0 :=
  box11434_12_gram8_run0_eq

def box11434_12_gram8 : Tree 12 := .close 27 0x8231213032102183324121304320321082ba21b8b194b892b172917281724031432082bab2a692a6ba96b2957295a965a26592654265
private theorem box11434_12_gram8_checked : box11434_12_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box11434_12_gram8_run (by decide +kernel)

private def box11434_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram7_right.bind (run row11434Orientation.signs 24 0x318281328231213032102183817287323241213043207295879232414031432082bab2a6ba96b295a965a26592654265))).map Grid.toRows)
private def box11434_12_gram9_run0 : Option (Grid 12) := box11434_12_gram9_run0Rows.map Grid.ofRows
private theorem box11434_12_gram9_run0_eq : (box11434_12_gram7_right.bind (run row11434Orientation.signs 24 0x318281328231213032102183817287323241213043207295879232414031432082bab2a6ba96b295a965a26592654265)) = box11434_12_gram9_run0 := by decide +kernel

private theorem box11434_12_gram9_run : box11434_12_gram7_right.bind (run row11434Orientation.signs 24 0x318281328231213032102183817287323241213043207295879232414031432082bab2a6ba96b295a965a26592654265) = box11434_12_gram9_run0 :=
  box11434_12_gram9_run0_eq

def box11434_12_gram9 : Tree 12 := .close 24 0x318281328231213032102183817287323241213043207295879232414031432082bab2a6ba96b295a965a26592654265
private theorem box11434_12_gram9_checked : box11434_12_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram9_run (by decide +kernel)

def box11434_12_gram7 : Tree 12 := .split 9 0xb194917242a67295403197b5b495b5969265 5 6 (80442665955321) box11434_12_gram8 box11434_12_gram9
private theorem box11434_12_gram7_checked : box11434_12_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram7_run box11434_12_gram7_left_eq box11434_12_gram7_right_eq box11434_12_gram8_checked box11434_12_gram9_checked

private def box11434_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram6_right.bind (run row11434Orientation.signs 3 0x42a6b5964031))).map Grid.toRows)
private def box11434_12_gram10_run0 : Option (Grid 12) := box11434_12_gram10_run0Rows.map Grid.ofRows
private theorem box11434_12_gram10_run0_eq : (box11434_12_gram6_right.bind (run row11434Orientation.signs 3 0x42a6b5964031)) = box11434_12_gram10_run0 := by decide +kernel

private theorem box11434_12_gram10_run : box11434_12_gram6_right.bind (run row11434Orientation.signs 3 0x42a6b5964031) = box11434_12_gram10_run0 :=
  box11434_12_gram10_run0_eq

private def box11434_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram10_run0 0 0 5 6 (80442665955321) false).map Grid.toRows)
private def box11434_12_gram10_left : Option (Grid 12) := box11434_12_gram10_leftRows.map Grid.ofRows
private theorem box11434_12_gram10_left_eq : splitChild? row11434Orientation.signs box11434_12_gram10_run0 0 0 5 6 (80442665955321) false = box11434_12_gram10_left := by decide +kernel

private def box11434_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram10_run0 0 0 5 6 (80442665955321) true).map Grid.toRows)
private def box11434_12_gram10_right : Option (Grid 12) := box11434_12_gram10_rightRows.map Grid.ofRows
private theorem box11434_12_gram10_right_eq : splitChild? row11434Orientation.signs box11434_12_gram10_run0 0 0 5 6 (80442665955321) true = box11434_12_gram10_right := by decide +kernel

private def box11434_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram10_left.bind (run row11434Orientation.signs 28 0x8231213032102183213032102183817232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a26592654265))).map Grid.toRows)
private def box11434_12_gram11_run0 : Option (Grid 12) := box11434_12_gram11_run0Rows.map Grid.ofRows
private theorem box11434_12_gram11_run0_eq : (box11434_12_gram10_left.bind (run row11434Orientation.signs 28 0x8231213032102183213032102183817232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a26592654265)) = box11434_12_gram11_run0 := by decide +kernel

private theorem box11434_12_gram11_run : box11434_12_gram10_left.bind (run row11434Orientation.signs 28 0x8231213032102183213032102183817232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a26592654265) = box11434_12_gram11_run0 :=
  box11434_12_gram11_run0_eq

def box11434_12_gram11 : Tree 12 := .close 28 0x8231213032102183213032102183817232412130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a26592654265
private theorem box11434_12_gram11_checked : box11434_12_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box11434_12_gram11_run (by decide +kernel)

private def box11434_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram10_right.bind (run row11434Orientation.signs 32 0x8231213032102183324121304320321021838172324140312130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a2659265426540314320))).map Grid.toRows)
private def box11434_12_gram12_run0 : Option (Grid 12) := box11434_12_gram12_run0Rows.map Grid.ofRows
private theorem box11434_12_gram12_run0_eq : (box11434_12_gram10_right.bind (run row11434Orientation.signs 32 0x8231213032102183324121304320321021838172324140312130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a2659265426540314320)) = box11434_12_gram12_run0 := by decide +kernel

private def box11434_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram12_run0.bind (run row11434Orientation.signs 1 0x8231))).map Grid.toRows)
private def box11434_12_gram12_run32 : Option (Grid 12) := box11434_12_gram12_run32Rows.map Grid.ofRows
private theorem box11434_12_gram12_run32_eq : (box11434_12_gram12_run0.bind (run row11434Orientation.signs 1 0x8231)) = box11434_12_gram12_run32 := by decide +kernel

private theorem box11434_12_gram12_run : box11434_12_gram10_right.bind (run row11434Orientation.signs 33 0x8231213032102183324121304320321021838172324140312130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a2659265426540314320) = box11434_12_gram12_run32 :=
  run_from_eq row11434Orientation.signs 32 1 0x8231213032102183324121304320321021838172324140312130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a2659265426540314320 box11434_12_gram12_run0_eq (box11434_12_gram12_run32_eq)

def box11434_12_gram12 : Tree 12 := .close 33 0x8231213032102183324121304320321021838172324140312130432082bab2954295879232414031432082ba92a6ba96b596b2954295a965a2659265426540314320
private theorem box11434_12_gram12_checked : box11434_12_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram12_run (by decide +kernel)

def box11434_12_gram10 : Tree 12 := .split 3 0x42a6b5964031 5 6 (80442665955321) box11434_12_gram11 box11434_12_gram12
private theorem box11434_12_gram10_checked : box11434_12_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box11434_12_gram10_run box11434_12_gram10_left_eq box11434_12_gram10_right_eq box11434_12_gram11_checked box11434_12_gram12_checked

def box11434_12_gram6 : Tree 12 := .split 2 0xa952a265 5 9 (44897965626187) box11434_12_gram7 box11434_12_gram10
private theorem box11434_12_gram6_checked : box11434_12_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram6_run box11434_12_gram6_left_eq box11434_12_gram6_right_eq box11434_12_gram7_checked box11434_12_gram10_checked

private def box11434_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram5_right.bind (run row11434Orientation.signs 5 0x40314371b2767465a265))).map Grid.toRows)
private def box11434_12_gram13_run0 : Option (Grid 12) := box11434_12_gram13_run0Rows.map Grid.ofRows
private theorem box11434_12_gram13_run0_eq : (box11434_12_gram5_right.bind (run row11434Orientation.signs 5 0x40314371b2767465a265)) = box11434_12_gram13_run0 := by decide +kernel

private theorem box11434_12_gram13_run : box11434_12_gram5_right.bind (run row11434Orientation.signs 5 0x40314371b2767465a265) = box11434_12_gram13_run0 :=
  box11434_12_gram13_run0_eq

private def box11434_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram13_run0 0 0 5 9 (44897965626187) false).map Grid.toRows)
private def box11434_12_gram13_left : Option (Grid 12) := box11434_12_gram13_leftRows.map Grid.ofRows
private theorem box11434_12_gram13_left_eq : splitChild? row11434Orientation.signs box11434_12_gram13_run0 0 0 5 9 (44897965626187) false = box11434_12_gram13_left := by decide +kernel

private def box11434_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram13_run0 0 0 5 9 (44897965626187) true).map Grid.toRows)
private def box11434_12_gram13_right : Option (Grid 12) := box11434_12_gram13_rightRows.map Grid.ofRows
private theorem box11434_12_gram13_right_eq : splitChild? row11434Orientation.signs box11434_12_gram13_run0 0 0 5 9 (44897965626187) true = box11434_12_gram13_right := by decide +kernel

private def box11434_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram13_left.bind (run row11434Orientation.signs 2 0x859282ba))).map Grid.toRows)
private def box11434_12_gram14_run0 : Option (Grid 12) := box11434_12_gram14_run0Rows.map Grid.ofRows
private theorem box11434_12_gram14_run0_eq : (box11434_12_gram13_left.bind (run row11434Orientation.signs 2 0x859282ba)) = box11434_12_gram14_run0 := by decide +kernel

private theorem box11434_12_gram14_run : box11434_12_gram13_left.bind (run row11434Orientation.signs 2 0x859282ba) = box11434_12_gram14_run0 :=
  box11434_12_gram14_run0_eq

private def box11434_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram14_run0 0 0 5 6 (101984467743667) false).map Grid.toRows)
private def box11434_12_gram14_left : Option (Grid 12) := box11434_12_gram14_leftRows.map Grid.ofRows
private theorem box11434_12_gram14_left_eq : splitChild? row11434Orientation.signs box11434_12_gram14_run0 0 0 5 6 (101984467743667) false = box11434_12_gram14_left := by decide +kernel

private def box11434_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram14_run0 0 0 5 6 (101984467743667) true).map Grid.toRows)
private def box11434_12_gram14_right : Option (Grid 12) := box11434_12_gram14_rightRows.map Grid.ofRows
private theorem box11434_12_gram14_right_eq : splitChild? row11434Orientation.signs box11434_12_gram14_run0 0 0 5 6 (101984467743667) true = box11434_12_gram14_right := by decide +kernel

private def box11434_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram14_left.bind (run row11434Orientation.signs 30 0x932121309120321090a821838172a0623241213060859083879293825082504232414031432082ba8695b295426585ba92a642a6ba96b596a965a265))).map Grid.toRows)
private def box11434_12_gram15_run0 : Option (Grid 12) := box11434_12_gram15_run0Rows.map Grid.ofRows
private theorem box11434_12_gram15_run0_eq : (box11434_12_gram14_left.bind (run row11434Orientation.signs 30 0x932121309120321090a821838172a0623241213060859083879293825082504232414031432082ba8695b295426585ba92a642a6ba96b596a965a265)) = box11434_12_gram15_run0 := by decide +kernel

private theorem box11434_12_gram15_run : box11434_12_gram14_left.bind (run row11434Orientation.signs 30 0x932121309120321090a821838172a0623241213060859083879293825082504232414031432082ba8695b295426585ba92a642a6ba96b596a965a265) = box11434_12_gram15_run0 :=
  box11434_12_gram15_run0_eq

def box11434_12_gram15 : Tree 12 := .close 30 0x932121309120321090a821838172a0623241213060859083879293825082504232414031432082ba8695b295426585ba92a642a6ba96b596a965a265
private theorem box11434_12_gram15_checked : box11434_12_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box11434_12_gram15_run (by decide +kernel)

private def box11434_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram14_right.bind (run row11434Orientation.signs 32 0x31202195519421939382917232419120512090a89085a06290b697b5b08560854265508286ba85ba82ba86a992a642a6ba96b596b2767695a965a26550626052))).map Grid.toRows)
private def box11434_12_gram16_run0 : Option (Grid 12) := box11434_12_gram16_run0Rows.map Grid.ofRows
private theorem box11434_12_gram16_run0_eq : (box11434_12_gram14_right.bind (run row11434Orientation.signs 32 0x31202195519421939382917232419120512090a89085a06290b697b5b08560854265508286ba85ba82ba86a992a642a6ba96b596b2767695a965a26550626052)) = box11434_12_gram16_run0 := by decide +kernel

private theorem box11434_12_gram16_run : box11434_12_gram14_right.bind (run row11434Orientation.signs 32 0x31202195519421939382917232419120512090a89085a06290b697b5b08560854265508286ba85ba82ba86a992a642a6ba96b596b2767695a965a26550626052) = box11434_12_gram16_run0 :=
  box11434_12_gram16_run0_eq

def box11434_12_gram16 : Tree 12 := .close 32 0x31202195519421939382917232419120512090a89085a06290b697b5b08560854265508286ba85ba82ba86a992a642a6ba96b596b2767695a965a26550626052
private theorem box11434_12_gram16_checked : box11434_12_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram16_run (by decide +kernel)

def box11434_12_gram14 : Tree 12 := .split 2 0x859282ba 5 6 (101984467743667) box11434_12_gram15 box11434_12_gram16
private theorem box11434_12_gram14_checked : box11434_12_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram14_run box11434_12_gram14_left_eq box11434_12_gram14_right_eq box11434_12_gram15_checked box11434_12_gram16_checked

private def box11434_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram13_right.bind (run row11434Orientation.signs 2 0xa9529265))).map Grid.toRows)
private def box11434_12_gram17_run0 : Option (Grid 12) := box11434_12_gram17_run0Rows.map Grid.ofRows
private theorem box11434_12_gram17_run0_eq : (box11434_12_gram13_right.bind (run row11434Orientation.signs 2 0xa9529265)) = box11434_12_gram17_run0 := by decide +kernel

private theorem box11434_12_gram17_run : box11434_12_gram13_right.bind (run row11434Orientation.signs 2 0xa9529265) = box11434_12_gram17_run0 :=
  box11434_12_gram17_run0_eq

private def box11434_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram17_run0 0 0 5 6 (101984467743667) false).map Grid.toRows)
private def box11434_12_gram17_left : Option (Grid 12) := box11434_12_gram17_leftRows.map Grid.ofRows
private theorem box11434_12_gram17_left_eq : splitChild? row11434Orientation.signs box11434_12_gram17_run0 0 0 5 6 (101984467743667) false = box11434_12_gram17_left := by decide +kernel

private def box11434_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram17_run0 0 0 5 6 (101984467743667) true).map Grid.toRows)
private def box11434_12_gram17_right : Option (Grid 12) := box11434_12_gram17_rightRows.map Grid.ofRows
private theorem box11434_12_gram17_right_eq : splitChild? row11434Orientation.signs box11434_12_gram17_run0 0 0 5 6 (101984467743667) true = box11434_12_gram17_right := by decide +kernel

private def box11434_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram17_left.bind (run row11434Orientation.signs 26 0x318281328231213032102183817232412130432082bab2954295879232414031432082ba92a642a6ba96b5966495a965a465a265))).map Grid.toRows)
private def box11434_12_gram18_run0 : Option (Grid 12) := box11434_12_gram18_run0Rows.map Grid.ofRows
private theorem box11434_12_gram18_run0_eq : (box11434_12_gram17_left.bind (run row11434Orientation.signs 26 0x318281328231213032102183817232412130432082bab2954295879232414031432082ba92a642a6ba96b5966495a965a465a265)) = box11434_12_gram18_run0 := by decide +kernel

private theorem box11434_12_gram18_run : box11434_12_gram17_left.bind (run row11434Orientation.signs 26 0x318281328231213032102183817232412130432082bab2954295879232414031432082ba92a642a6ba96b5966495a965a465a265) = box11434_12_gram18_run0 :=
  box11434_12_gram18_run0_eq

def box11434_12_gram18 : Tree 12 := .close 26 0x318281328231213032102183817232412130432082bab2954295879232414031432082ba92a642a6ba96b5966495a965a465a265
private theorem box11434_12_gram18_checked : box11434_12_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box11434_12_gram18_run (by decide +kernel)

private def box11434_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram17_right.bind (run row11434Orientation.signs 20 0x3120218381723241213043203210218742954265879282ba92a642a6ba96b276a9659765a2657654))).map Grid.toRows)
private def box11434_12_gram19_run0 : Option (Grid 12) := box11434_12_gram19_run0Rows.map Grid.ofRows
private theorem box11434_12_gram19_run0_eq : (box11434_12_gram17_right.bind (run row11434Orientation.signs 20 0x3120218381723241213043203210218742954265879282ba92a642a6ba96b276a9659765a2657654)) = box11434_12_gram19_run0 := by decide +kernel

private theorem box11434_12_gram19_run : box11434_12_gram17_right.bind (run row11434Orientation.signs 20 0x3120218381723241213043203210218742954265879282ba92a642a6ba96b276a9659765a2657654) = box11434_12_gram19_run0 :=
  box11434_12_gram19_run0_eq

def box11434_12_gram19 : Tree 12 := .close 20 0x3120218381723241213043203210218742954265879282ba92a642a6ba96b276a9659765a2657654
private theorem box11434_12_gram19_checked : box11434_12_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram19_run (by decide +kernel)

def box11434_12_gram17 : Tree 12 := .split 2 0xa9529265 5 6 (101984467743667) box11434_12_gram18 box11434_12_gram19
private theorem box11434_12_gram17_checked : box11434_12_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box11434_12_gram17_run box11434_12_gram17_left_eq box11434_12_gram17_right_eq box11434_12_gram18_checked box11434_12_gram19_checked

def box11434_12_gram13 : Tree 12 := .split 5 0x40314371b2767465a265 5 9 (44897965626187) box11434_12_gram14 box11434_12_gram17
private theorem box11434_12_gram13_checked : box11434_12_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box11434_12_gram13_run box11434_12_gram13_left_eq box11434_12_gram13_right_eq box11434_12_gram14_checked box11434_12_gram17_checked

def box11434_12_gram5 : Tree 12 := .split 0 0x0 5 6 (91213566849494) box11434_12_gram6 box11434_12_gram13
private theorem box11434_12_gram5_checked : box11434_12_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram5_run box11434_12_gram5_left_eq box11434_12_gram5_right_eq box11434_12_gram6_checked box11434_12_gram13_checked

private theorem box11434_12_gram20_run : box11434_12_gram4_right.bind (run row11434Orientation.signs 0 0x0) = box11434_12_gram4_right :=
  run_from_zero row11434Orientation.signs 0 box11434_12_gram4_right

private def box11434_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram4_right 0 0 5 6 (91213566849494) false).map Grid.toRows)
private def box11434_12_gram20_left : Option (Grid 12) := box11434_12_gram20_leftRows.map Grid.ofRows
private theorem box11434_12_gram20_left_eq : splitChild? row11434Orientation.signs box11434_12_gram4_right 0 0 5 6 (91213566849494) false = box11434_12_gram20_left := by decide +kernel

private def box11434_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram4_right 0 0 5 6 (91213566849494) true).map Grid.toRows)
private def box11434_12_gram20_right : Option (Grid 12) := box11434_12_gram20_rightRows.map Grid.ofRows
private theorem box11434_12_gram20_right_eq : splitChild? row11434Orientation.signs box11434_12_gram4_right 0 0 5 6 (91213566849494) true = box11434_12_gram20_right := by decide +kernel

private def box11434_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram20_left.bind (run row11434Orientation.signs 3 0x43717465a265))).map Grid.toRows)
private def box11434_12_gram21_run0 : Option (Grid 12) := box11434_12_gram21_run0Rows.map Grid.ofRows
private theorem box11434_12_gram21_run0_eq : (box11434_12_gram20_left.bind (run row11434Orientation.signs 3 0x43717465a265)) = box11434_12_gram21_run0 := by decide +kernel

private theorem box11434_12_gram21_run : box11434_12_gram20_left.bind (run row11434Orientation.signs 3 0x43717465a265) = box11434_12_gram21_run0 :=
  box11434_12_gram21_run0_eq

private def box11434_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram21_run0 0 0 5 9 (81517573909646) false).map Grid.toRows)
private def box11434_12_gram21_left : Option (Grid 12) := box11434_12_gram21_leftRows.map Grid.ofRows
private theorem box11434_12_gram21_left_eq : splitChild? row11434Orientation.signs box11434_12_gram21_run0 0 0 5 9 (81517573909646) false = box11434_12_gram21_left := by decide +kernel

private def box11434_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram21_run0 0 0 5 9 (81517573909646) true).map Grid.toRows)
private def box11434_12_gram21_right : Option (Grid 12) := box11434_12_gram21_rightRows.map Grid.ofRows
private theorem box11434_12_gram21_right_eq : splitChild? row11434Orientation.signs box11434_12_gram21_run0 0 0 5 9 (81517573909646) true = box11434_12_gram21_right := by decide +kernel

private def box11434_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram21_left.bind (run row11434Orientation.signs 32 0x5194615291323241403140212140213043205194938291323241823140314021214021304320938281728732324182314031402121402130432032414031402121402130432082bab276769581723241403140212130432032414031213043203241403121304320324140312130432032414031213043208792324140312130432082bab27697b54295765432414031432042a6b596649592654031))).map Grid.toRows)
private def box11434_12_gram22_run0 : Option (Grid 12) := box11434_12_gram22_run0Rows.map Grid.ofRows
private theorem box11434_12_gram22_run0_eq : (box11434_12_gram21_left.bind (run row11434Orientation.signs 32 0x5194615291323241403140212140213043205194938291323241823140314021214021304320938281728732324182314031402121402130432032414031402121402130432082bab276769581723241403140212130432032414031213043203241403121304320324140312130432032414031213043208792324140312130432082bab27697b54295765432414031432042a6b596649592654031)) = box11434_12_gram22_run0 := by decide +kernel

private def box11434_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram22_run0.bind (run row11434Orientation.signs 32 0x5194615291323241403140212140213043205194938291323241823140314021214021304320938281728732324182314031402121402130432032414031402121402130432082bab276769581723241403140212130432032414031))).map Grid.toRows)
private def box11434_12_gram22_run32 : Option (Grid 12) := box11434_12_gram22_run32Rows.map Grid.ofRows
private theorem box11434_12_gram22_run32_eq : (box11434_12_gram22_run0.bind (run row11434Orientation.signs 32 0x5194615291323241403140212140213043205194938291323241823140314021214021304320938281728732324182314031402121402130432032414031402121402130432082bab276769581723241403140212130432032414031)) = box11434_12_gram22_run32 := by decide +kernel

private def box11434_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram22_run32.bind (run row11434Orientation.signs 14 0x51946152913232414031402121402130432051949382913232418231))).map Grid.toRows)
private def box11434_12_gram22_run64 : Option (Grid 12) := box11434_12_gram22_run64Rows.map Grid.ofRows
private theorem box11434_12_gram22_run64_eq : (box11434_12_gram22_run32.bind (run row11434Orientation.signs 14 0x51946152913232414031402121402130432051949382913232418231)) = box11434_12_gram22_run64 := by decide +kernel

private theorem box11434_12_gram22_run : box11434_12_gram21_left.bind (run row11434Orientation.signs 78 0x5194615291323241403140212140213043205194938291323241823140314021214021304320938281728732324182314031402121402130432032414031402121402130432082bab276769581723241403140212130432032414031213043203241403121304320324140312130432032414031213043208792324140312130432082bab27697b54295765432414031432042a6b596649592654031) = box11434_12_gram22_run64 :=
  run_from_eq row11434Orientation.signs 32 46 0x5194615291323241403140212140213043205194938291323241823140314021214021304320938281728732324182314031402121402130432032414031402121402130432082bab276769581723241403140212130432032414031213043203241403121304320324140312130432032414031213043208792324140312130432082bab27697b54295765432414031432042a6b596649592654031 box11434_12_gram22_run0_eq (run_from_eq row11434Orientation.signs 32 14 0x5194615291323241403140212140213043205194938291323241823140314021214021304320938281728732324182314031402121402130432032414031402121402130432082bab276769581723241403140212130432032414031 box11434_12_gram22_run32_eq (box11434_12_gram22_run64_eq))

private def box11434_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram22_run64 0 0 5 6 (80442665955321) false).map Grid.toRows)
private def box11434_12_gram22_left : Option (Grid 12) := box11434_12_gram22_leftRows.map Grid.ofRows
private theorem box11434_12_gram22_left_eq : splitChild? row11434Orientation.signs box11434_12_gram22_run64 0 0 5 6 (80442665955321) false = box11434_12_gram22_left := by decide +kernel

private def box11434_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram22_run64 0 0 5 6 (80442665955321) true).map Grid.toRows)
private def box11434_12_gram22_right : Option (Grid 12) := box11434_12_gram22_rightRows.map Grid.ofRows
private theorem box11434_12_gram22_right_eq : splitChild? row11434Orientation.signs box11434_12_gram22_run64 0 0 5 6 (80442665955321) true = box11434_12_gram22_right := by decide +kernel

private def box11434_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram22_left.bind (run row11434Orientation.signs 30 0x318281323241823121304320321082bab265426521833241403121304320321082baba96b596b27664954295a965a265926576514031214021304320))).map Grid.toRows)
private def box11434_12_gram23_run0 : Option (Grid 12) := box11434_12_gram23_run0Rows.map Grid.ofRows
private theorem box11434_12_gram23_run0_eq : (box11434_12_gram22_left.bind (run row11434Orientation.signs 30 0x318281323241823121304320321082bab265426521833241403121304320321082baba96b596b27664954295a965a265926576514031214021304320)) = box11434_12_gram23_run0 := by decide +kernel

private theorem box11434_12_gram23_run : box11434_12_gram22_left.bind (run row11434Orientation.signs 30 0x318281323241823121304320321082bab265426521833241403121304320321082baba96b596b27664954295a965a265926576514031214021304320) = box11434_12_gram23_run0 :=
  box11434_12_gram23_run0_eq

def box11434_12_gram23 : Tree 12 := .close 30 0x318281323241823121304320321082bab265426521833241403121304320321082baba96b596b27664954295a965a265926576514031214021304320
private theorem box11434_12_gram23_checked : box11434_12_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box11434_12_gram23_run (by decide +kernel)

private def box11434_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram22_right.bind (run row11434Orientation.signs 13 0x318281328231213032102183324182baba964295a965a2659265))).map Grid.toRows)
private def box11434_12_gram24_run0 : Option (Grid 12) := box11434_12_gram24_run0Rows.map Grid.ofRows
private theorem box11434_12_gram24_run0_eq : (box11434_12_gram22_right.bind (run row11434Orientation.signs 13 0x318281328231213032102183324182baba964295a965a2659265)) = box11434_12_gram24_run0 := by decide +kernel

private theorem box11434_12_gram24_run : box11434_12_gram22_right.bind (run row11434Orientation.signs 13 0x318281328231213032102183324182baba964295a965a2659265) = box11434_12_gram24_run0 :=
  box11434_12_gram24_run0_eq

def box11434_12_gram24 : Tree 12 := .close 13 0x318281328231213032102183324182baba964295a965a2659265
private theorem box11434_12_gram24_checked : box11434_12_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram24_run (by decide +kernel)

def box11434_12_gram22 : Tree 12 := .split 78 0x5194615291323241403140212140213043205194938291323241823140314021214021304320938281728732324182314031402121402130432032414031402121402130432082bab276769581723241403140212130432032414031213043203241403121304320324140312130432032414031213043208792324140312130432082bab27697b54295765432414031432042a6b596649592654031 5 6 (80442665955321) box11434_12_gram23 box11434_12_gram24
private theorem box11434_12_gram22_checked : box11434_12_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram22_run box11434_12_gram22_left_eq box11434_12_gram22_right_eq box11434_12_gram23_checked box11434_12_gram24_checked

private def box11434_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram21_right.bind (run row11434Orientation.signs 18 0x4031432082ba76b9b276973232414031213043203241403143204265403142a664959765))).map Grid.toRows)
private def box11434_12_gram25_run0 : Option (Grid 12) := box11434_12_gram25_run0Rows.map Grid.ofRows
private theorem box11434_12_gram25_run0_eq : (box11434_12_gram21_right.bind (run row11434Orientation.signs 18 0x4031432082ba76b9b276973232414031213043203241403143204265403142a664959765)) = box11434_12_gram25_run0 := by decide +kernel

private theorem box11434_12_gram25_run : box11434_12_gram21_right.bind (run row11434Orientation.signs 18 0x4031432082ba76b9b276973232414031213043203241403143204265403142a664959765) = box11434_12_gram25_run0 :=
  box11434_12_gram25_run0_eq

private def box11434_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram25_run0 0 0 5 6 (80442665955321) false).map Grid.toRows)
private def box11434_12_gram25_left : Option (Grid 12) := box11434_12_gram25_leftRows.map Grid.ofRows
private theorem box11434_12_gram25_left_eq : splitChild? row11434Orientation.signs box11434_12_gram25_run0 0 0 5 6 (80442665955321) false = box11434_12_gram25_left := by decide +kernel

private def box11434_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram25_run0 0 0 5 6 (80442665955321) true).map Grid.toRows)
private def box11434_12_gram25_right : Option (Grid 12) := box11434_12_gram25_rightRows.map Grid.ofRows
private theorem box11434_12_gram25_right_eq : splitChild? row11434Orientation.signs box11434_12_gram25_run0 0 0 5 6 (80442665955321) true = box11434_12_gram25_right := by decide +kernel

private def box11434_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram25_left.bind (run row11434Orientation.signs 32 0x318281323241823121304320321082bab27621833241403121304320321082ba76b9b27697b5426521838172324140312130432082ba76b9ba96b596b27664954295a965a2659265879297323241403121304320))).map Grid.toRows)
private def box11434_12_gram26_run0 : Option (Grid 12) := box11434_12_gram26_run0Rows.map Grid.ofRows
private theorem box11434_12_gram26_run0_eq : (box11434_12_gram25_left.bind (run row11434Orientation.signs 32 0x318281323241823121304320321082bab27621833241403121304320321082ba76b9b27697b5426521838172324140312130432082ba76b9ba96b596b27664954295a965a2659265879297323241403121304320)) = box11434_12_gram26_run0 := by decide +kernel

private def box11434_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram26_run0.bind (run row11434Orientation.signs 10 0x318281323241823121304320321082bab2762183))).map Grid.toRows)
private def box11434_12_gram26_run32 : Option (Grid 12) := box11434_12_gram26_run32Rows.map Grid.ofRows
private theorem box11434_12_gram26_run32_eq : (box11434_12_gram26_run0.bind (run row11434Orientation.signs 10 0x318281323241823121304320321082bab2762183)) = box11434_12_gram26_run32 := by decide +kernel

private theorem box11434_12_gram26_run : box11434_12_gram25_left.bind (run row11434Orientation.signs 42 0x318281323241823121304320321082bab27621833241403121304320321082ba76b9b27697b5426521838172324140312130432082ba76b9ba96b596b27664954295a965a2659265879297323241403121304320) = box11434_12_gram26_run32 :=
  run_from_eq row11434Orientation.signs 32 10 0x318281323241823121304320321082bab27621833241403121304320321082ba76b9b27697b5426521838172324140312130432082ba76b9ba96b596b27664954295a965a2659265879297323241403121304320 box11434_12_gram26_run0_eq (box11434_12_gram26_run32_eq)

def box11434_12_gram26 : Tree 12 := .close 42 0x318281323241823121304320321082bab27621833241403121304320321082ba76b9b27697b5426521838172324140312130432082ba76b9ba96b596b27664954295a965a2659265879297323241403121304320
private theorem box11434_12_gram26_checked : box11434_12_gram26.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box11434_12_gram26_run (by decide +kernel)

private def box11434_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram25_right.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab2762183324121304320321082ba76b997b6b276426521838172324140312130432082ba76b9b2767695649542959765a26592658792324121304320))).map Grid.toRows)
private def box11434_12_gram27_run0 : Option (Grid 12) := box11434_12_gram27_run0Rows.map Grid.ofRows
private theorem box11434_12_gram27_run0_eq : (box11434_12_gram25_right.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab2762183324121304320321082ba76b997b6b276426521838172324140312130432082ba76b9b2767695649542959765a26592658792324121304320)) = box11434_12_gram27_run0 := by decide +kernel

private def box11434_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram27_run0.bind (run row11434Orientation.signs 4 0x3182813282312130))).map Grid.toRows)
private def box11434_12_gram27_run32 : Option (Grid 12) := box11434_12_gram27_run32Rows.map Grid.ofRows
private theorem box11434_12_gram27_run32_eq : (box11434_12_gram27_run0.bind (run row11434Orientation.signs 4 0x3182813282312130)) = box11434_12_gram27_run32 := by decide +kernel

private theorem box11434_12_gram27_run : box11434_12_gram25_right.bind (run row11434Orientation.signs 36 0x3182813282312130321082bab2762183324121304320321082ba76b997b6b276426521838172324140312130432082ba76b9b2767695649542959765a26592658792324121304320) = box11434_12_gram27_run32 :=
  run_from_eq row11434Orientation.signs 32 4 0x3182813282312130321082bab2762183324121304320321082ba76b997b6b276426521838172324140312130432082ba76b9b2767695649542959765a26592658792324121304320 box11434_12_gram27_run0_eq (box11434_12_gram27_run32_eq)

def box11434_12_gram27 : Tree 12 := .close 36 0x3182813282312130321082bab2762183324121304320321082ba76b997b6b276426521838172324140312130432082ba76b9b2767695649542959765a26592658792324121304320
private theorem box11434_12_gram27_checked : box11434_12_gram27.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram27_run (by decide +kernel)

def box11434_12_gram25 : Tree 12 := .split 18 0x4031432082ba76b9b276973232414031213043203241403143204265403142a664959765 5 6 (80442665955321) box11434_12_gram26 box11434_12_gram27
private theorem box11434_12_gram25_checked : box11434_12_gram25.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box11434_12_gram25_run box11434_12_gram25_left_eq box11434_12_gram25_right_eq box11434_12_gram26_checked box11434_12_gram27_checked

def box11434_12_gram21 : Tree 12 := .split 3 0x43717465a265 5 9 (81517573909646) box11434_12_gram22 box11434_12_gram25
private theorem box11434_12_gram21_checked : box11434_12_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram21_run box11434_12_gram21_left_eq box11434_12_gram21_right_eq box11434_12_gram22_checked box11434_12_gram25_checked

private def box11434_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram20_right.bind (run row11434Orientation.signs 10 0x97b676b997b676b997b6437176b997657465a265))).map Grid.toRows)
private def box11434_12_gram28_run0 : Option (Grid 12) := box11434_12_gram28_run0Rows.map Grid.ofRows
private theorem box11434_12_gram28_run0_eq : (box11434_12_gram20_right.bind (run row11434Orientation.signs 10 0x97b676b997b676b997b6437176b997657465a265)) = box11434_12_gram28_run0 := by decide +kernel

private theorem box11434_12_gram28_run : box11434_12_gram20_right.bind (run row11434Orientation.signs 10 0x97b676b997b676b997b6437176b997657465a265) = box11434_12_gram28_run0 :=
  box11434_12_gram28_run0_eq

private def box11434_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram28_run0 0 0 5 9 (81517573909646) false).map Grid.toRows)
private def box11434_12_gram28_left : Option (Grid 12) := box11434_12_gram28_leftRows.map Grid.ofRows
private theorem box11434_12_gram28_left_eq : splitChild? row11434Orientation.signs box11434_12_gram28_run0 0 0 5 9 (81517573909646) false = box11434_12_gram28_left := by decide +kernel

private def box11434_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram28_run0 0 0 5 9 (81517573909646) true).map Grid.toRows)
private def box11434_12_gram28_right : Option (Grid 12) := box11434_12_gram28_rightRows.map Grid.ofRows
private theorem box11434_12_gram28_right_eq : splitChild? row11434Orientation.signs box11434_12_gram28_run0 0 0 5 9 (81517573909646) true = box11434_12_gram28_right := by decide +kernel

private def box11434_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram28_left.bind (run row11434Orientation.signs 3 0x82bab2768295))).map Grid.toRows)
private def box11434_12_gram29_run0 : Option (Grid 12) := box11434_12_gram29_run0Rows.map Grid.ofRows
private theorem box11434_12_gram29_run0_eq : (box11434_12_gram28_left.bind (run row11434Orientation.signs 3 0x82bab2768295)) = box11434_12_gram29_run0 := by decide +kernel

private theorem box11434_12_gram29_run : box11434_12_gram28_left.bind (run row11434Orientation.signs 3 0x82bab2768295) = box11434_12_gram29_run0 :=
  box11434_12_gram29_run0_eq

private def box11434_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram29_run0 0 0 5 6 (101984467743667) false).map Grid.toRows)
private def box11434_12_gram29_left : Option (Grid 12) := box11434_12_gram29_leftRows.map Grid.ofRows
private theorem box11434_12_gram29_left_eq : splitChild? row11434Orientation.signs box11434_12_gram29_run0 0 0 5 6 (101984467743667) false = box11434_12_gram29_left := by decide +kernel

private def box11434_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram29_run0 0 0 5 6 (101984467743667) true).map Grid.toRows)
private def box11434_12_gram29_right : Option (Grid 12) := box11434_12_gram29_rightRows.map Grid.ofRows
private theorem box11434_12_gram29_right_eq : splitChild? row11434Orientation.signs box11434_12_gram29_run0 0 0 5 6 (101984467743667) true = box11434_12_gram29_right := by decide +kernel

private def box11434_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram29_left.bind (run row11434Orientation.signs 22 0x318281328231213032102183817232412130432082baba96a96542658792a9523241403142a66495a2659265))).map Grid.toRows)
private def box11434_12_gram30_run0 : Option (Grid 12) := box11434_12_gram30_run0Rows.map Grid.ofRows
private theorem box11434_12_gram30_run0_eq : (box11434_12_gram29_left.bind (run row11434Orientation.signs 22 0x318281328231213032102183817232412130432082baba96a96542658792a9523241403142a66495a2659265)) = box11434_12_gram30_run0 := by decide +kernel

private theorem box11434_12_gram30_run : box11434_12_gram29_left.bind (run row11434Orientation.signs 22 0x318281328231213032102183817232412130432082baba96a96542658792a9523241403142a66495a2659265) = box11434_12_gram30_run0 :=
  box11434_12_gram30_run0_eq

def box11434_12_gram30 : Tree 12 := .close 22 0x318281328231213032102183817232412130432082baba96a96542658792a9523241403142a66495a2659265
private theorem box11434_12_gram30_checked : box11434_12_gram30.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box11434_12_gram30_run (by decide +kernel)

private def box11434_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram29_right.bind (run row11434Orientation.signs 27 0x8762865276527281823187212130321085ba82ba2187ba96b276a965a9b287928592817282ba76b9b596b27676959765a26592658792))).map Grid.toRows)
private def box11434_12_gram31_run0 : Option (Grid 12) := box11434_12_gram31_run0Rows.map Grid.ofRows
private theorem box11434_12_gram31_run0_eq : (box11434_12_gram29_right.bind (run row11434Orientation.signs 27 0x8762865276527281823187212130321085ba82ba2187ba96b276a965a9b287928592817282ba76b9b596b27676959765a26592658792)) = box11434_12_gram31_run0 := by decide +kernel

private theorem box11434_12_gram31_run : box11434_12_gram29_right.bind (run row11434Orientation.signs 27 0x8762865276527281823187212130321085ba82ba2187ba96b276a965a9b287928592817282ba76b9b596b27676959765a26592658792) = box11434_12_gram31_run0 :=
  box11434_12_gram31_run0_eq

def box11434_12_gram31 : Tree 12 := .close 27 0x8762865276527281823187212130321085ba82ba2187ba96b276a965a9b287928592817282ba76b9b596b27676959765a26592658792
private theorem box11434_12_gram31_checked : box11434_12_gram31.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram31_run (by decide +kernel)

def box11434_12_gram29 : Tree 12 := .split 3 0x82bab2768295 5 6 (101984467743667) box11434_12_gram30 box11434_12_gram31
private theorem box11434_12_gram29_checked : box11434_12_gram29.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram29_run box11434_12_gram29_left_eq box11434_12_gram29_right_eq box11434_12_gram30_checked box11434_12_gram31_checked

private def box11434_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram28_right.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276218381322130321082ba76b997b6b276218381722130321082ba76b9218797b6b2768792213082ba76b9b2767695829532959765))).map Grid.toRows)
private def box11434_12_gram32_run0 : Option (Grid 12) := box11434_12_gram32_run0Rows.map Grid.ofRows
private theorem box11434_12_gram32_run0_eq : (box11434_12_gram28_right.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276218381322130321082ba76b997b6b276218381722130321082ba76b9218797b6b2768792213082ba76b9b2767695829532959765)) = box11434_12_gram32_run0 := by decide +kernel

private def box11434_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram32_run0.bind (run row11434Orientation.signs 1 0x3182))).map Grid.toRows)
private def box11434_12_gram32_run32 : Option (Grid 12) := box11434_12_gram32_run32Rows.map Grid.ofRows
private theorem box11434_12_gram32_run32_eq : (box11434_12_gram32_run0.bind (run row11434Orientation.signs 1 0x3182)) = box11434_12_gram32_run32 := by decide +kernel

private theorem box11434_12_gram32_run : box11434_12_gram28_right.bind (run row11434Orientation.signs 33 0x3182813282312130321082bab276218381322130321082ba76b997b6b276218381722130321082ba76b9218797b6b2768792213082ba76b9b2767695829532959765) = box11434_12_gram32_run32 :=
  run_from_eq row11434Orientation.signs 32 1 0x3182813282312130321082bab276218381322130321082ba76b997b6b276218381722130321082ba76b9218797b6b2768792213082ba76b9b2767695829532959765 box11434_12_gram32_run0_eq (box11434_12_gram32_run32_eq)

def box11434_12_gram32 : Tree 12 := .close 33 0x3182813282312130321082bab276218381322130321082ba76b997b6b276218381722130321082ba76b9218797b6b2768792213082ba76b9b2767695829532959765
private theorem box11434_12_gram32_checked : box11434_12_gram32.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram32_run (by decide +kernel)

def box11434_12_gram28 : Tree 12 := .split 10 0x97b676b997b676b997b6437176b997657465a265 5 9 (81517573909646) box11434_12_gram29 box11434_12_gram32
private theorem box11434_12_gram28_checked : box11434_12_gram28.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box11434_12_gram28_run box11434_12_gram28_left_eq box11434_12_gram28_right_eq box11434_12_gram29_checked box11434_12_gram32_checked

def box11434_12_gram20 : Tree 12 := .split 0 0x0 5 6 (91213566849494) box11434_12_gram21 box11434_12_gram28
private theorem box11434_12_gram20_checked : box11434_12_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_12_gram20_run box11434_12_gram20_left_eq box11434_12_gram20_right_eq box11434_12_gram21_checked box11434_12_gram28_checked

def box11434_12_gram4 : Tree 12 := .split 0 0x0 5 9 (63207769767917) box11434_12_gram5 box11434_12_gram20
private theorem box11434_12_gram4_checked : box11434_12_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_12_gram4_run box11434_12_gram4_left_eq box11434_12_gram4_right_eq box11434_12_gram5_checked box11434_12_gram20_checked

def box11434_12_gram2 : Tree 12 := .split 0 0x0 5 6 (69671765061149) box11434_12_gram3 box11434_12_gram4
theorem box11434_12_gram2_checked : box11434_12_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram2_run box11434_12_gram2_left_eq box11434_12_gram2_right_eq box11434_12_gram3_checked box11434_12_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
