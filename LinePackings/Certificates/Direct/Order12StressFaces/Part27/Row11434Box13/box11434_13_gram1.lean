module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box13.Bounds

/-! # Gram checks for row 11434 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11434_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265))).map Grid.toRows)
private def box11434_13_gram1_run0 : Option (Grid 12) := box11434_13_gram1_run0Rows.map Grid.ofRows
private theorem box11434_13_gram1_run0_eq : (box11434_13_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265)) = box11434_13_gram1_run0 := by decide +kernel

private theorem box11434_13_gram1_run : box11434_13_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265) = box11434_13_gram1_run0 :=
  box11434_13_gram1_run0_eq

private def box11434_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram1_run0 0 0 5 9 (99659235298484) false).map Grid.toRows)
private def box11434_13_gram1_left : Option (Grid 12) := box11434_13_gram1_leftRows.map Grid.ofRows
private theorem box11434_13_gram1_left_eq : splitChild? row11434Orientation.signs box11434_13_gram1_run0 0 0 5 9 (99659235298484) false = box11434_13_gram1_left := by decide +kernel

private def box11434_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram1_run0 0 0 5 9 (99659235298484) true).map Grid.toRows)
private def box11434_13_gram1_right : Option (Grid 12) := box11434_13_gram1_rightRows.map Grid.ofRows
private theorem box11434_13_gram1_right_eq : splitChild? row11434Orientation.signs box11434_13_gram1_run0 0 0 5 9 (99659235298484) true = box11434_13_gram1_right := by decide +kernel

private theorem box11434_13_gram2_run : box11434_13_gram1_left.bind (run row11434Orientation.signs 0 0x0) = box11434_13_gram1_left :=
  run_from_zero row11434Orientation.signs 0 box11434_13_gram1_left

private def box11434_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram1_left 0 0 5 6 (70009787382967) false).map Grid.toRows)
private def box11434_13_gram2_left : Option (Grid 12) := box11434_13_gram2_leftRows.map Grid.ofRows
private theorem box11434_13_gram2_left_eq : splitChild? row11434Orientation.signs box11434_13_gram1_left 0 0 5 6 (70009787382967) false = box11434_13_gram2_left := by decide +kernel

private def box11434_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram1_left 0 0 5 6 (70009787382967) true).map Grid.toRows)
private def box11434_13_gram2_right : Option (Grid 12) := box11434_13_gram2_rightRows.map Grid.ofRows
private theorem box11434_13_gram2_right_eq : splitChild? row11434Orientation.signs box11434_13_gram1_left 0 0 5 6 (70009787382967) true = box11434_13_gram2_right := by decide +kernel

private def box11434_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram2_left.bind (run row11434Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box11434_13_gram3_run0 : Option (Grid 12) := box11434_13_gram3_run0Rows.map Grid.ofRows
private theorem box11434_13_gram3_run0_eq : (box11434_13_gram2_left.bind (run row11434Orientation.signs 2 0xa652a265)) = box11434_13_gram3_run0 := by decide +kernel

private theorem box11434_13_gram3_run : box11434_13_gram2_left.bind (run row11434Orientation.signs 2 0xa652a265) = box11434_13_gram3_run0 :=
  box11434_13_gram3_run0_eq

def box11434_13_gram3 : Tree 12 := .close 2 0xa652a265
private theorem box11434_13_gram3_checked : box11434_13_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_13_gram3_run (by decide +kernel)

private theorem box11434_13_gram4_run : box11434_13_gram2_right.bind (run row11434Orientation.signs 0 0x0) = box11434_13_gram2_right :=
  run_from_zero row11434Orientation.signs 0 box11434_13_gram2_right

private def box11434_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram2_right 0 0 5 9 (63670763700406) false).map Grid.toRows)
private def box11434_13_gram4_left : Option (Grid 12) := box11434_13_gram4_leftRows.map Grid.ofRows
private theorem box11434_13_gram4_left_eq : splitChild? row11434Orientation.signs box11434_13_gram2_right 0 0 5 9 (63670763700406) false = box11434_13_gram4_left := by decide +kernel

private def box11434_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram2_right 0 0 5 9 (63670763700406) true).map Grid.toRows)
private def box11434_13_gram4_right : Option (Grid 12) := box11434_13_gram4_rightRows.map Grid.ofRows
private theorem box11434_13_gram4_right_eq : splitChild? row11434Orientation.signs box11434_13_gram2_right 0 0 5 9 (63670763700406) true = box11434_13_gram4_right := by decide +kernel

private theorem box11434_13_gram5_run : box11434_13_gram4_left.bind (run row11434Orientation.signs 0 0x0) = box11434_13_gram4_left :=
  run_from_zero row11434Orientation.signs 0 box11434_13_gram4_left

private def box11434_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram4_left 0 0 5 6 (91173535023286) false).map Grid.toRows)
private def box11434_13_gram5_left : Option (Grid 12) := box11434_13_gram5_leftRows.map Grid.ofRows
private theorem box11434_13_gram5_left_eq : splitChild? row11434Orientation.signs box11434_13_gram4_left 0 0 5 6 (91173535023286) false = box11434_13_gram5_left := by decide +kernel

private def box11434_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram4_left 0 0 5 6 (91173535023286) true).map Grid.toRows)
private def box11434_13_gram5_right : Option (Grid 12) := box11434_13_gram5_rightRows.map Grid.ofRows
private theorem box11434_13_gram5_right_eq : splitChild? row11434Orientation.signs box11434_13_gram4_left 0 0 5 6 (91173535023286) true = box11434_13_gram5_right := by decide +kernel

private def box11434_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram5_left.bind (run row11434Orientation.signs 1 0xa265))).map Grid.toRows)
private def box11434_13_gram6_run0 : Option (Grid 12) := box11434_13_gram6_run0Rows.map Grid.ofRows
private theorem box11434_13_gram6_run0_eq : (box11434_13_gram5_left.bind (run row11434Orientation.signs 1 0xa265)) = box11434_13_gram6_run0 := by decide +kernel

private theorem box11434_13_gram6_run : box11434_13_gram5_left.bind (run row11434Orientation.signs 1 0xa265) = box11434_13_gram6_run0 :=
  box11434_13_gram6_run0_eq

private def box11434_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram6_run0 0 0 5 9 (45676527901367) false).map Grid.toRows)
private def box11434_13_gram6_left : Option (Grid 12) := box11434_13_gram6_leftRows.map Grid.ofRows
private theorem box11434_13_gram6_left_eq : splitChild? row11434Orientation.signs box11434_13_gram6_run0 0 0 5 9 (45676527901367) false = box11434_13_gram6_left := by decide +kernel

private def box11434_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram6_run0 0 0 5 9 (45676527901367) true).map Grid.toRows)
private def box11434_13_gram6_right : Option (Grid 12) := box11434_13_gram6_rightRows.map Grid.ofRows
private theorem box11434_13_gram6_right_eq : splitChild? row11434Orientation.signs box11434_13_gram6_run0 0 0 5 9 (45676527901367) true = box11434_13_gram6_right := by decide +kernel

private def box11434_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram6_left.bind (run row11434Orientation.signs 6 0x42a6403164b9b495b596a952))).map Grid.toRows)
private def box11434_13_gram7_run0 : Option (Grid 12) := box11434_13_gram7_run0Rows.map Grid.ofRows
private theorem box11434_13_gram7_run0_eq : (box11434_13_gram6_left.bind (run row11434Orientation.signs 6 0x42a6403164b9b495b596a952)) = box11434_13_gram7_run0 := by decide +kernel

private theorem box11434_13_gram7_run : box11434_13_gram6_left.bind (run row11434Orientation.signs 6 0x42a6403164b9b495b596a952) = box11434_13_gram7_run0 :=
  box11434_13_gram7_run0_eq

private def box11434_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram7_run0 0 0 5 6 (80591661203126) false).map Grid.toRows)
private def box11434_13_gram7_left : Option (Grid 12) := box11434_13_gram7_leftRows.map Grid.ofRows
private theorem box11434_13_gram7_left_eq : splitChild? row11434Orientation.signs box11434_13_gram7_run0 0 0 5 6 (80591661203126) false = box11434_13_gram7_left := by decide +kernel

private def box11434_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram7_run0 0 0 5 6 (80591661203126) true).map Grid.toRows)
private def box11434_13_gram7_right : Option (Grid 12) := box11434_13_gram7_rightRows.map Grid.ofRows
private theorem box11434_13_gram7_right_eq : splitChild? row11434Orientation.signs box11434_13_gram7_run0 0 0 5 6 (80591661203126) true = box11434_13_gram7_right := by decide +kernel

private def box11434_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram7_left.bind (run row11434Orientation.signs 31 0x71828732813282312130321082ba72952183b8928792817232412130432082bab2a697b5b295879232414031432082ba92a6ba96b596b295a965a2654265))).map Grid.toRows)
private def box11434_13_gram8_run0 : Option (Grid 12) := box11434_13_gram8_run0Rows.map Grid.ofRows
private theorem box11434_13_gram8_run0_eq : (box11434_13_gram7_left.bind (run row11434Orientation.signs 31 0x71828732813282312130321082ba72952183b8928792817232412130432082bab2a697b5b295879232414031432082ba92a6ba96b596b295a965a2654265)) = box11434_13_gram8_run0 := by decide +kernel

private theorem box11434_13_gram8_run : box11434_13_gram7_left.bind (run row11434Orientation.signs 31 0x71828732813282312130321082ba72952183b8928792817232412130432082bab2a697b5b295879232414031432082ba92a6ba96b596b295a965a2654265) = box11434_13_gram8_run0 :=
  box11434_13_gram8_run0_eq

def box11434_13_gram8 : Tree 12 := .close 31 0x71828732813282312130321082ba72952183b8928792817232412130432082bab2a697b5b295879232414031432082ba92a6ba96b596b295a965a2654265
private theorem box11434_13_gram8_checked : box11434_13_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box11434_13_gram8_run (by decide +kernel)

private def box11434_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram7_right.bind (run row11434Orientation.signs 22 0x8231213032102183321021838172324121304320879232414031432082bab2a6ba96b295a965a26592654265))).map Grid.toRows)
private def box11434_13_gram9_run0 : Option (Grid 12) := box11434_13_gram9_run0Rows.map Grid.ofRows
private theorem box11434_13_gram9_run0_eq : (box11434_13_gram7_right.bind (run row11434Orientation.signs 22 0x8231213032102183321021838172324121304320879232414031432082bab2a6ba96b295a965a26592654265)) = box11434_13_gram9_run0 := by decide +kernel

private theorem box11434_13_gram9_run : box11434_13_gram7_right.bind (run row11434Orientation.signs 22 0x8231213032102183321021838172324121304320879232414031432082bab2a6ba96b295a965a26592654265) = box11434_13_gram9_run0 :=
  box11434_13_gram9_run0_eq

def box11434_13_gram9 : Tree 12 := .close 22 0x8231213032102183321021838172324121304320879232414031432082bab2a6ba96b295a965a26592654265
private theorem box11434_13_gram9_checked : box11434_13_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram9_run (by decide +kernel)

def box11434_13_gram7 : Tree 12 := .split 6 0x42a6403164b9b495b596a952 5 6 (80591661203126) box11434_13_gram8 box11434_13_gram9
private theorem box11434_13_gram7_checked : box11434_13_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram7_run box11434_13_gram7_left_eq box11434_13_gram7_right_eq box11434_13_gram8_checked box11434_13_gram9_checked

private def box11434_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram6_right.bind (run row11434Orientation.signs 7 0x4031a952437142a6b59674956495))).map Grid.toRows)
private def box11434_13_gram10_run0 : Option (Grid 12) := box11434_13_gram10_run0Rows.map Grid.ofRows
private theorem box11434_13_gram10_run0_eq : (box11434_13_gram6_right.bind (run row11434Orientation.signs 7 0x4031a952437142a6b59674956495)) = box11434_13_gram10_run0 := by decide +kernel

private theorem box11434_13_gram10_run : box11434_13_gram6_right.bind (run row11434Orientation.signs 7 0x4031a952437142a6b59674956495) = box11434_13_gram10_run0 :=
  box11434_13_gram10_run0_eq

private def box11434_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram10_run0 0 0 5 6 (80591661203126) false).map Grid.toRows)
private def box11434_13_gram10_left : Option (Grid 12) := box11434_13_gram10_leftRows.map Grid.ofRows
private theorem box11434_13_gram10_left_eq : splitChild? row11434Orientation.signs box11434_13_gram10_run0 0 0 5 6 (80591661203126) false = box11434_13_gram10_left := by decide +kernel

private def box11434_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram10_run0 0 0 5 6 (80591661203126) true).map Grid.toRows)
private def box11434_13_gram10_right : Option (Grid 12) := box11434_13_gram10_rightRows.map Grid.ofRows
private theorem box11434_13_gram10_right_eq : splitChild? row11434Orientation.signs box11434_13_gram10_run0 0 0 5 6 (80591661203126) true = box11434_13_gram10_right := by decide +kernel

private def box11434_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram10_left.bind (run row11434Orientation.signs 28 0x318281328231213032102183321021838172873232412130432082bab2954295879232414031432082ba92a6ba96b596b295a965a2654265))).map Grid.toRows)
private def box11434_13_gram11_run0 : Option (Grid 12) := box11434_13_gram11_run0Rows.map Grid.ofRows
private theorem box11434_13_gram11_run0_eq : (box11434_13_gram10_left.bind (run row11434Orientation.signs 28 0x318281328231213032102183321021838172873232412130432082bab2954295879232414031432082ba92a6ba96b596b295a965a2654265)) = box11434_13_gram11_run0 := by decide +kernel

private theorem box11434_13_gram11_run : box11434_13_gram10_left.bind (run row11434Orientation.signs 28 0x318281328231213032102183321021838172873232412130432082bab2954295879232414031432082ba92a6ba96b596b295a965a2654265) = box11434_13_gram11_run0 :=
  box11434_13_gram11_run0_eq

def box11434_13_gram11 : Tree 12 := .close 28 0x318281328231213032102183321021838172873232412130432082bab2954295879232414031432082ba92a6ba96b596b295a965a2654265
private theorem box11434_13_gram11_checked : box11434_13_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box11434_13_gram11_run (by decide +kernel)

private def box11434_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram10_right.bind (run row11434Orientation.signs 32 0x82a5a29585a28592a982823121303210218381723241213043208792324140312130432082bab295429532414031432092a6ba96b5964295a965a26592654265))).map Grid.toRows)
private def box11434_13_gram12_run0 : Option (Grid 12) := box11434_13_gram12_run0Rows.map Grid.ofRows
private theorem box11434_13_gram12_run0_eq : (box11434_13_gram10_right.bind (run row11434Orientation.signs 32 0x82a5a29585a28592a982823121303210218381723241213043208792324140312130432082bab295429532414031432092a6ba96b5964295a965a26592654265)) = box11434_13_gram12_run0 := by decide +kernel

private theorem box11434_13_gram12_run : box11434_13_gram10_right.bind (run row11434Orientation.signs 32 0x82a5a29585a28592a982823121303210218381723241213043208792324140312130432082bab295429532414031432092a6ba96b5964295a965a26592654265) = box11434_13_gram12_run0 :=
  box11434_13_gram12_run0_eq

def box11434_13_gram12 : Tree 12 := .close 32 0x82a5a29585a28592a982823121303210218381723241213043208792324140312130432082bab295429532414031432092a6ba96b5964295a965a26592654265
private theorem box11434_13_gram12_checked : box11434_13_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram12_run (by decide +kernel)

def box11434_13_gram10 : Tree 12 := .split 7 0x4031a952437142a6b59674956495 5 6 (80591661203126) box11434_13_gram11 box11434_13_gram12
private theorem box11434_13_gram10_checked : box11434_13_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box11434_13_gram10_run box11434_13_gram10_left_eq box11434_13_gram10_right_eq box11434_13_gram11_checked box11434_13_gram12_checked

def box11434_13_gram6 : Tree 12 := .split 1 0xa265 5 9 (45676527901367) box11434_13_gram7 box11434_13_gram10
private theorem box11434_13_gram6_checked : box11434_13_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram6_run box11434_13_gram6_left_eq box11434_13_gram6_right_eq box11434_13_gram7_checked box11434_13_gram10_checked

private def box11434_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram5_right.bind (run row11434Orientation.signs 4 0x40314371b2767465))).map Grid.toRows)
private def box11434_13_gram13_run0 : Option (Grid 12) := box11434_13_gram13_run0Rows.map Grid.ofRows
private theorem box11434_13_gram13_run0_eq : (box11434_13_gram5_right.bind (run row11434Orientation.signs 4 0x40314371b2767465)) = box11434_13_gram13_run0 := by decide +kernel

private theorem box11434_13_gram13_run : box11434_13_gram5_right.bind (run row11434Orientation.signs 4 0x40314371b2767465) = box11434_13_gram13_run0 :=
  box11434_13_gram13_run0_eq

private def box11434_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram13_run0 0 0 5 9 (45676527901367) false).map Grid.toRows)
private def box11434_13_gram13_left : Option (Grid 12) := box11434_13_gram13_leftRows.map Grid.ofRows
private theorem box11434_13_gram13_left_eq : splitChild? row11434Orientation.signs box11434_13_gram13_run0 0 0 5 9 (45676527901367) false = box11434_13_gram13_left := by decide +kernel

private def box11434_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram13_run0 0 0 5 9 (45676527901367) true).map Grid.toRows)
private def box11434_13_gram13_right : Option (Grid 12) := box11434_13_gram13_rightRows.map Grid.ofRows
private theorem box11434_13_gram13_right_eq : splitChild? row11434Orientation.signs box11434_13_gram13_run0 0 0 5 9 (45676527901367) true = box11434_13_gram13_right := by decide +kernel

private def box11434_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram13_left.bind (run row11434Orientation.signs 2 0x859282ba))).map Grid.toRows)
private def box11434_13_gram14_run0 : Option (Grid 12) := box11434_13_gram14_run0Rows.map Grid.ofRows
private theorem box11434_13_gram14_run0_eq : (box11434_13_gram13_left.bind (run row11434Orientation.signs 2 0x859282ba)) = box11434_13_gram14_run0 := by decide +kernel

private theorem box11434_13_gram14_run : box11434_13_gram13_left.bind (run row11434Orientation.signs 2 0x859282ba) = box11434_13_gram14_run0 :=
  box11434_13_gram14_run0_eq

private def box11434_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram14_run0 0 0 5 6 (101755408843446) false).map Grid.toRows)
private def box11434_13_gram14_left : Option (Grid 12) := box11434_13_gram14_leftRows.map Grid.ofRows
private theorem box11434_13_gram14_left_eq : splitChild? row11434Orientation.signs box11434_13_gram14_run0 0 0 5 6 (101755408843446) false = box11434_13_gram14_left := by decide +kernel

private def box11434_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram14_run0 0 0 5 6 (101755408843446) true).map Grid.toRows)
private def box11434_13_gram14_right : Option (Grid 12) := box11434_13_gram14_rightRows.map Grid.ofRows
private theorem box11434_13_gram14_right_eq : splitChild? row11434Orientation.signs box11434_13_gram14_run0 0 0 5 6 (101755408843446) true = box11434_13_gram14_right := by decide +kernel

private def box11434_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram14_left.bind (run row11434Orientation.signs 32 0x8132329121309120321090a8218391728172a0623241213072956095908560859054908393825082504232414031432082ba97b58695b295426585ba92a642a6ba96b596a965a265))).map Grid.toRows)
private def box11434_13_gram15_run0 : Option (Grid 12) := box11434_13_gram15_run0Rows.map Grid.ofRows
private theorem box11434_13_gram15_run0_eq : (box11434_13_gram14_left.bind (run row11434Orientation.signs 32 0x8132329121309120321090a8218391728172a0623241213072956095908560859054908393825082504232414031432082ba97b58695b295426585ba92a642a6ba96b596a965a265)) = box11434_13_gram15_run0 := by decide +kernel

private def box11434_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram15_run0.bind (run row11434Orientation.signs 4 0x8132329121309120))).map Grid.toRows)
private def box11434_13_gram15_run32 : Option (Grid 12) := box11434_13_gram15_run32Rows.map Grid.ofRows
private theorem box11434_13_gram15_run32_eq : (box11434_13_gram15_run0.bind (run row11434Orientation.signs 4 0x8132329121309120)) = box11434_13_gram15_run32 := by decide +kernel

private theorem box11434_13_gram15_run : box11434_13_gram14_left.bind (run row11434Orientation.signs 36 0x8132329121309120321090a8218391728172a0623241213072956095908560859054908393825082504232414031432082ba97b58695b295426585ba92a642a6ba96b596a965a265) = box11434_13_gram15_run32 :=
  run_from_eq row11434Orientation.signs 32 4 0x8132329121309120321090a8218391728172a0623241213072956095908560859054908393825082504232414031432082ba97b58695b295426585ba92a642a6ba96b596a965a265 box11434_13_gram15_run0_eq (box11434_13_gram15_run32_eq)

def box11434_13_gram15 : Tree 12 := .close 36 0x8132329121309120321090a8218391728172a0623241213072956095908560859054908393825082504232414031432082ba97b58695b295426585ba92a642a6ba96b596a965a265
private theorem box11434_13_gram15_checked : box11434_13_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box11434_13_gram15_run (by decide +kernel)

private def box11434_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram14_right.bind (run row11434Orientation.signs 32 0x3120219551942183819281729132324121309120512090a890839382a062a952324160854265508285ba82ba86a992a642a6ba96b596b276a965a465a26576545062))).map Grid.toRows)
private def box11434_13_gram16_run0 : Option (Grid 12) := box11434_13_gram16_run0Rows.map Grid.ofRows
private theorem box11434_13_gram16_run0_eq : (box11434_13_gram14_right.bind (run row11434Orientation.signs 32 0x3120219551942183819281729132324121309120512090a890839382a062a952324160854265508285ba82ba86a992a642a6ba96b596b276a965a465a26576545062)) = box11434_13_gram16_run0 := by decide +kernel

private def box11434_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram16_run0.bind (run row11434Orientation.signs 1 0x3120))).map Grid.toRows)
private def box11434_13_gram16_run32 : Option (Grid 12) := box11434_13_gram16_run32Rows.map Grid.ofRows
private theorem box11434_13_gram16_run32_eq : (box11434_13_gram16_run0.bind (run row11434Orientation.signs 1 0x3120)) = box11434_13_gram16_run32 := by decide +kernel

private theorem box11434_13_gram16_run : box11434_13_gram14_right.bind (run row11434Orientation.signs 33 0x3120219551942183819281729132324121309120512090a890839382a062a952324160854265508285ba82ba86a992a642a6ba96b596b276a965a465a26576545062) = box11434_13_gram16_run32 :=
  run_from_eq row11434Orientation.signs 32 1 0x3120219551942183819281729132324121309120512090a890839382a062a952324160854265508285ba82ba86a992a642a6ba96b596b276a965a465a26576545062 box11434_13_gram16_run0_eq (box11434_13_gram16_run32_eq)

def box11434_13_gram16 : Tree 12 := .close 33 0x3120219551942183819281729132324121309120512090a890839382a062a952324160854265508285ba82ba86a992a642a6ba96b596b276a965a465a26576545062
private theorem box11434_13_gram16_checked : box11434_13_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram16_run (by decide +kernel)

def box11434_13_gram14 : Tree 12 := .split 2 0x859282ba 5 6 (101755408843446) box11434_13_gram15 box11434_13_gram16
private theorem box11434_13_gram14_checked : box11434_13_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram14_run box11434_13_gram14_left_eq box11434_13_gram14_right_eq box11434_13_gram15_checked box11434_13_gram16_checked

private def box11434_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram13_right.bind (run row11434Orientation.signs 1 0x9765))).map Grid.toRows)
private def box11434_13_gram17_run0 : Option (Grid 12) := box11434_13_gram17_run0Rows.map Grid.ofRows
private theorem box11434_13_gram17_run0_eq : (box11434_13_gram13_right.bind (run row11434Orientation.signs 1 0x9765)) = box11434_13_gram17_run0 := by decide +kernel

private theorem box11434_13_gram17_run : box11434_13_gram13_right.bind (run row11434Orientation.signs 1 0x9765) = box11434_13_gram17_run0 :=
  box11434_13_gram17_run0_eq

private def box11434_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram17_run0 0 0 5 6 (101755408843446) false).map Grid.toRows)
private def box11434_13_gram17_left : Option (Grid 12) := box11434_13_gram17_leftRows.map Grid.ofRows
private theorem box11434_13_gram17_left_eq : splitChild? row11434Orientation.signs box11434_13_gram17_run0 0 0 5 6 (101755408843446) false = box11434_13_gram17_left := by decide +kernel

private def box11434_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram17_run0 0 0 5 6 (101755408843446) true).map Grid.toRows)
private def box11434_13_gram17_right : Option (Grid 12) := box11434_13_gram17_rightRows.map Grid.ofRows
private theorem box11434_13_gram17_right_eq : splitChild? row11434Orientation.signs box11434_13_gram17_run0 0 0 5 6 (101755408843446) true = box11434_13_gram17_right := by decide +kernel

private def box11434_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram17_left.bind (run row11434Orientation.signs 32 0x31202183324121304320321082bab276769521838172324140312130432082bab27697b542957654879232414031432082ba92a642a6ba96b5966495a965a465a265))).map Grid.toRows)
private def box11434_13_gram18_run0 : Option (Grid 12) := box11434_13_gram18_run0Rows.map Grid.ofRows
private theorem box11434_13_gram18_run0_eq : (box11434_13_gram17_left.bind (run row11434Orientation.signs 32 0x31202183324121304320321082bab276769521838172324140312130432082bab27697b542957654879232414031432082ba92a642a6ba96b5966495a965a465a265)) = box11434_13_gram18_run0 := by decide +kernel

private def box11434_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram18_run0.bind (run row11434Orientation.signs 1 0x3120))).map Grid.toRows)
private def box11434_13_gram18_run32 : Option (Grid 12) := box11434_13_gram18_run32Rows.map Grid.ofRows
private theorem box11434_13_gram18_run32_eq : (box11434_13_gram18_run0.bind (run row11434Orientation.signs 1 0x3120)) = box11434_13_gram18_run32 := by decide +kernel

private theorem box11434_13_gram18_run : box11434_13_gram17_left.bind (run row11434Orientation.signs 33 0x31202183324121304320321082bab276769521838172324140312130432082bab27697b542957654879232414031432082ba92a642a6ba96b5966495a965a465a265) = box11434_13_gram18_run32 :=
  run_from_eq row11434Orientation.signs 32 1 0x31202183324121304320321082bab276769521838172324140312130432082bab27697b542957654879232414031432082ba92a642a6ba96b5966495a965a465a265 box11434_13_gram18_run0_eq (box11434_13_gram18_run32_eq)

def box11434_13_gram18 : Tree 12 := .close 33 0x31202183324121304320321082bab276769521838172324140312130432082bab27697b542957654879232414031432082ba92a642a6ba96b5966495a965a465a265
private theorem box11434_13_gram18_checked : box11434_13_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box11434_13_gram18_run (by decide +kernel)

private def box11434_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram17_right.bind (run row11434Orientation.signs 23 0x823121303210218381723241213043203210218742954265879282ba82a642a6b27686959765a465a26592657654))).map Grid.toRows)
private def box11434_13_gram19_run0 : Option (Grid 12) := box11434_13_gram19_run0Rows.map Grid.ofRows
private theorem box11434_13_gram19_run0_eq : (box11434_13_gram17_right.bind (run row11434Orientation.signs 23 0x823121303210218381723241213043203210218742954265879282ba82a642a6b27686959765a465a26592657654)) = box11434_13_gram19_run0 := by decide +kernel

private theorem box11434_13_gram19_run : box11434_13_gram17_right.bind (run row11434Orientation.signs 23 0x823121303210218381723241213043203210218742954265879282ba82a642a6b27686959765a465a26592657654) = box11434_13_gram19_run0 :=
  box11434_13_gram19_run0_eq

def box11434_13_gram19 : Tree 12 := .close 23 0x823121303210218381723241213043203210218742954265879282ba82a642a6b27686959765a465a26592657654
private theorem box11434_13_gram19_checked : box11434_13_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram19_run (by decide +kernel)

def box11434_13_gram17 : Tree 12 := .split 1 0x9765 5 6 (101755408843446) box11434_13_gram18 box11434_13_gram19
private theorem box11434_13_gram17_checked : box11434_13_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box11434_13_gram17_run box11434_13_gram17_left_eq box11434_13_gram17_right_eq box11434_13_gram18_checked box11434_13_gram19_checked

def box11434_13_gram13 : Tree 12 := .split 4 0x40314371b2767465 5 9 (45676527901367) box11434_13_gram14 box11434_13_gram17
private theorem box11434_13_gram13_checked : box11434_13_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11434_13_gram13_run box11434_13_gram13_left_eq box11434_13_gram13_right_eq box11434_13_gram14_checked box11434_13_gram17_checked

def box11434_13_gram5 : Tree 12 := .split 0 0x0 5 6 (91173535023286) box11434_13_gram6 box11434_13_gram13
private theorem box11434_13_gram5_checked : box11434_13_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram5_run box11434_13_gram5_left_eq box11434_13_gram5_right_eq box11434_13_gram6_checked box11434_13_gram13_checked

private theorem box11434_13_gram20_run : box11434_13_gram4_right.bind (run row11434Orientation.signs 0 0x0) = box11434_13_gram4_right :=
  run_from_zero row11434Orientation.signs 0 box11434_13_gram4_right

private def box11434_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram4_right 0 0 5 6 (91173535023286) false).map Grid.toRows)
private def box11434_13_gram20_left : Option (Grid 12) := box11434_13_gram20_leftRows.map Grid.ofRows
private theorem box11434_13_gram20_left_eq : splitChild? row11434Orientation.signs box11434_13_gram4_right 0 0 5 6 (91173535023286) false = box11434_13_gram20_left := by decide +kernel

private def box11434_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram4_right 0 0 5 6 (91173535023286) true).map Grid.toRows)
private def box11434_13_gram20_right : Option (Grid 12) := box11434_13_gram20_rightRows.map Grid.ofRows
private theorem box11434_13_gram20_right_eq : splitChild? row11434Orientation.signs box11434_13_gram4_right 0 0 5 6 (91173535023286) true = box11434_13_gram20_right := by decide +kernel

private def box11434_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram20_left.bind (run row11434Orientation.signs 2 0x4031a265))).map Grid.toRows)
private def box11434_13_gram21_run0 : Option (Grid 12) := box11434_13_gram21_run0Rows.map Grid.ofRows
private theorem box11434_13_gram21_run0_eq : (box11434_13_gram20_left.bind (run row11434Orientation.signs 2 0x4031a265)) = box11434_13_gram21_run0 := by decide +kernel

private theorem box11434_13_gram21_run : box11434_13_gram20_left.bind (run row11434Orientation.signs 2 0x4031a265) = box11434_13_gram21_run0 :=
  box11434_13_gram21_run0_eq

private def box11434_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram21_run0 0 0 5 9 (81664999499445) false).map Grid.toRows)
private def box11434_13_gram21_left : Option (Grid 12) := box11434_13_gram21_leftRows.map Grid.ofRows
private theorem box11434_13_gram21_left_eq : splitChild? row11434Orientation.signs box11434_13_gram21_run0 0 0 5 9 (81664999499445) false = box11434_13_gram21_left := by decide +kernel

private def box11434_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram21_run0 0 0 5 9 (81664999499445) true).map Grid.toRows)
private def box11434_13_gram21_right : Option (Grid 12) := box11434_13_gram21_rightRows.map Grid.ofRows
private theorem box11434_13_gram21_right_eq : splitChild? row11434Orientation.signs box11434_13_gram21_run0 0 0 5 9 (81664999499445) true = box11434_13_gram21_right := by decide +kernel

private def box11434_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram21_left.bind (run row11434Orientation.signs 32 0x519481729132324140312130432032414031213043203241403121304320324140312130432087929382324140312130432082bab27676953241403121304320973232414031213043203241403121304320324140312130432032414031432042954031432042a6649582959265))).map Grid.toRows)
private def box11434_13_gram22_run0 : Option (Grid 12) := box11434_13_gram22_run0Rows.map Grid.ofRows
private theorem box11434_13_gram22_run0_eq : (box11434_13_gram21_left.bind (run row11434Orientation.signs 32 0x519481729132324140312130432032414031213043203241403121304320324140312130432087929382324140312130432082bab27676953241403121304320973232414031213043203241403121304320324140312130432032414031432042954031432042a6649582959265)) = box11434_13_gram22_run0 := by decide +kernel

private def box11434_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram22_run0.bind (run row11434Orientation.signs 23 0x51948172913232414031213043203241403121304320324140312130432032414031213043208792938232414031))).map Grid.toRows)
private def box11434_13_gram22_run32 : Option (Grid 12) := box11434_13_gram22_run32Rows.map Grid.ofRows
private theorem box11434_13_gram22_run32_eq : (box11434_13_gram22_run0.bind (run row11434Orientation.signs 23 0x51948172913232414031213043203241403121304320324140312130432032414031213043208792938232414031)) = box11434_13_gram22_run32 := by decide +kernel

private theorem box11434_13_gram22_run : box11434_13_gram21_left.bind (run row11434Orientation.signs 55 0x519481729132324140312130432032414031213043203241403121304320324140312130432087929382324140312130432082bab27676953241403121304320973232414031213043203241403121304320324140312130432032414031432042954031432042a6649582959265) = box11434_13_gram22_run32 :=
  run_from_eq row11434Orientation.signs 32 23 0x519481729132324140312130432032414031213043203241403121304320324140312130432087929382324140312130432082bab27676953241403121304320973232414031213043203241403121304320324140312130432032414031432042954031432042a6649582959265 box11434_13_gram22_run0_eq (box11434_13_gram22_run32_eq)

private def box11434_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram22_run32 0 0 5 6 (80591661203126) false).map Grid.toRows)
private def box11434_13_gram22_left : Option (Grid 12) := box11434_13_gram22_leftRows.map Grid.ofRows
private theorem box11434_13_gram22_left_eq : splitChild? row11434Orientation.signs box11434_13_gram22_run32 0 0 5 6 (80591661203126) false = box11434_13_gram22_left := by decide +kernel

private def box11434_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram22_run32 0 0 5 6 (80591661203126) true).map Grid.toRows)
private def box11434_13_gram22_right : Option (Grid 12) := box11434_13_gram22_rightRows.map Grid.ofRows
private theorem box11434_13_gram22_right_eq : splitChild? row11434Orientation.signs box11434_13_gram22_run32 0 0 5 6 (80591661203126) true = box11434_13_gram22_right := by decide +kernel

private def box11434_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram22_left.bind (run row11434Orientation.signs 32 0x92a892a6a98282312130321082bab265218381323241823121402130432082ba92a6ba96b596b27676954295a965a26592658172973287323241823140314021214021304320))).map Grid.toRows)
private def box11434_13_gram23_run0 : Option (Grid 12) := box11434_13_gram23_run0Rows.map Grid.ofRows
private theorem box11434_13_gram23_run0_eq : (box11434_13_gram22_left.bind (run row11434Orientation.signs 32 0x92a892a6a98282312130321082bab265218381323241823121402130432082ba92a6ba96b596b27676954295a965a26592658172973287323241823140314021214021304320)) = box11434_13_gram23_run0 := by decide +kernel

private def box11434_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram23_run0.bind (run row11434Orientation.signs 3 0x92a892a6a982))).map Grid.toRows)
private def box11434_13_gram23_run32 : Option (Grid 12) := box11434_13_gram23_run32Rows.map Grid.ofRows
private theorem box11434_13_gram23_run32_eq : (box11434_13_gram23_run0.bind (run row11434Orientation.signs 3 0x92a892a6a982)) = box11434_13_gram23_run32 := by decide +kernel

private theorem box11434_13_gram23_run : box11434_13_gram22_left.bind (run row11434Orientation.signs 35 0x92a892a6a98282312130321082bab265218381323241823121402130432082ba92a6ba96b596b27676954295a965a26592658172973287323241823140314021214021304320) = box11434_13_gram23_run32 :=
  run_from_eq row11434Orientation.signs 32 3 0x92a892a6a98282312130321082bab265218381323241823121402130432082ba92a6ba96b596b27676954295a965a26592658172973287323241823140314021214021304320 box11434_13_gram23_run0_eq (box11434_13_gram23_run32_eq)

def box11434_13_gram23 : Tree 12 := .close 35 0x92a892a6a98282312130321082bab265218381323241823121402130432082ba92a6ba96b596b27676954295a965a26592658172973287323241823140314021214021304320
private theorem box11434_13_gram23_checked : box11434_13_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box11434_13_gram23_run (by decide +kernel)

private def box11434_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram22_right.bind (run row11434Orientation.signs 31 0x318281323241823121304320321082bab27642652183765132414031432082baba96b276769564954295a965a26592658172615297328732823121402130))).map Grid.toRows)
private def box11434_13_gram24_run0 : Option (Grid 12) := box11434_13_gram24_run0Rows.map Grid.ofRows
private theorem box11434_13_gram24_run0_eq : (box11434_13_gram22_right.bind (run row11434Orientation.signs 31 0x318281323241823121304320321082bab27642652183765132414031432082baba96b276769564954295a965a26592658172615297328732823121402130)) = box11434_13_gram24_run0 := by decide +kernel

private theorem box11434_13_gram24_run : box11434_13_gram22_right.bind (run row11434Orientation.signs 31 0x318281323241823121304320321082bab27642652183765132414031432082baba96b276769564954295a965a26592658172615297328732823121402130) = box11434_13_gram24_run0 :=
  box11434_13_gram24_run0_eq

def box11434_13_gram24 : Tree 12 := .close 31 0x318281323241823121304320321082bab27642652183765132414031432082baba96b276769564954295a965a26592658172615297328732823121402130
private theorem box11434_13_gram24_checked : box11434_13_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram24_run (by decide +kernel)

def box11434_13_gram22 : Tree 12 := .split 55 0x519481729132324140312130432032414031213043203241403121304320324140312130432087929382324140312130432082bab27676953241403121304320973232414031213043203241403121304320324140312130432032414031432042954031432042a6649582959265 5 6 (80591661203126) box11434_13_gram23 box11434_13_gram24
private theorem box11434_13_gram22_checked : box11434_13_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram22_run box11434_13_gram22_left_eq box11434_13_gram22_right_eq box11434_13_gram23_checked box11434_13_gram24_checked

private def box11434_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram21_right.bind (run row11434Orientation.signs 32 0x82ba324140312130432076b997323241403121304320324140312130432032414031213043203241403121304320b2763241403121304320426532414031432042954031432042a664959765))).map Grid.toRows)
private def box11434_13_gram25_run0 : Option (Grid 12) := box11434_13_gram25_run0Rows.map Grid.ofRows
private theorem box11434_13_gram25_run0_eq : (box11434_13_gram21_right.bind (run row11434Orientation.signs 32 0x82ba324140312130432076b997323241403121304320324140312130432032414031213043203241403121304320b2763241403121304320426532414031432042954031432042a664959765)) = box11434_13_gram25_run0 := by decide +kernel

private def box11434_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram25_run0.bind (run row11434Orientation.signs 6 0x82ba324140312130432076b9))).map Grid.toRows)
private def box11434_13_gram25_run32 : Option (Grid 12) := box11434_13_gram25_run32Rows.map Grid.ofRows
private theorem box11434_13_gram25_run32_eq : (box11434_13_gram25_run0.bind (run row11434Orientation.signs 6 0x82ba324140312130432076b9)) = box11434_13_gram25_run32 := by decide +kernel

private theorem box11434_13_gram25_run : box11434_13_gram21_right.bind (run row11434Orientation.signs 38 0x82ba324140312130432076b997323241403121304320324140312130432032414031213043203241403121304320b2763241403121304320426532414031432042954031432042a664959765) = box11434_13_gram25_run32 :=
  run_from_eq row11434Orientation.signs 32 6 0x82ba324140312130432076b997323241403121304320324140312130432032414031213043203241403121304320b2763241403121304320426532414031432042954031432042a664959765 box11434_13_gram25_run0_eq (box11434_13_gram25_run32_eq)

private def box11434_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram25_run32 0 0 5 6 (80591661203126) false).map Grid.toRows)
private def box11434_13_gram25_left : Option (Grid 12) := box11434_13_gram25_leftRows.map Grid.ofRows
private theorem box11434_13_gram25_left_eq : splitChild? row11434Orientation.signs box11434_13_gram25_run32 0 0 5 6 (80591661203126) false = box11434_13_gram25_left := by decide +kernel

private def box11434_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram25_run32 0 0 5 6 (80591661203126) true).map Grid.toRows)
private def box11434_13_gram25_right : Option (Grid 12) := box11434_13_gram25_rightRows.map Grid.ofRows
private theorem box11434_13_gram25_right_eq : splitChild? row11434Orientation.signs box11434_13_gram25_run32 0 0 5 6 (80591661203126) true = box11434_13_gram25_right := by decide +kernel

private def box11434_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram25_left.bind (run row11434Orientation.signs 32 0x318281323241823121304320321082bab27621833241403121304320321082ba76b9b27697b5426521838172324140312130432082ba76b9ba96b596b27664954295a9659765a265926587923241403121304320))).map Grid.toRows)
private def box11434_13_gram26_run0 : Option (Grid 12) := box11434_13_gram26_run0Rows.map Grid.ofRows
private theorem box11434_13_gram26_run0_eq : (box11434_13_gram25_left.bind (run row11434Orientation.signs 32 0x318281323241823121304320321082bab27621833241403121304320321082ba76b9b27697b5426521838172324140312130432082ba76b9ba96b596b27664954295a9659765a265926587923241403121304320)) = box11434_13_gram26_run0 := by decide +kernel

private def box11434_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram26_run0.bind (run row11434Orientation.signs 10 0x318281323241823121304320321082bab2762183))).map Grid.toRows)
private def box11434_13_gram26_run32 : Option (Grid 12) := box11434_13_gram26_run32Rows.map Grid.ofRows
private theorem box11434_13_gram26_run32_eq : (box11434_13_gram26_run0.bind (run row11434Orientation.signs 10 0x318281323241823121304320321082bab2762183)) = box11434_13_gram26_run32 := by decide +kernel

private theorem box11434_13_gram26_run : box11434_13_gram25_left.bind (run row11434Orientation.signs 42 0x318281323241823121304320321082bab27621833241403121304320321082ba76b9b27697b5426521838172324140312130432082ba76b9ba96b596b27664954295a9659765a265926587923241403121304320) = box11434_13_gram26_run32 :=
  run_from_eq row11434Orientation.signs 32 10 0x318281323241823121304320321082bab27621833241403121304320321082ba76b9b27697b5426521838172324140312130432082ba76b9ba96b596b27664954295a9659765a265926587923241403121304320 box11434_13_gram26_run0_eq (box11434_13_gram26_run32_eq)

def box11434_13_gram26 : Tree 12 := .close 42 0x318281323241823121304320321082bab27621833241403121304320321082ba76b9b27697b5426521838172324140312130432082ba76b9ba96b596b27664954295a9659765a265926587923241403121304320
private theorem box11434_13_gram26_checked : box11434_13_gram26.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box11434_13_gram26_run (by decide +kernel)

private def box11434_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram25_right.bind (run row11434Orientation.signs 32 0x82312130321082ba2183ba823241823121304320321082bab27621833241403121304320321082ba76b997b6b27642652183817232412130432082ba76b9b2a9b276769564954295a9659765a26592658792))).map Grid.toRows)
private def box11434_13_gram27_run0 : Option (Grid 12) := box11434_13_gram27_run0Rows.map Grid.ofRows
private theorem box11434_13_gram27_run0_eq : (box11434_13_gram25_right.bind (run row11434Orientation.signs 32 0x82312130321082ba2183ba823241823121304320321082bab27621833241403121304320321082ba76b997b6b27642652183817232412130432082ba76b9b2a9b276769564954295a9659765a26592658792)) = box11434_13_gram27_run0 := by decide +kernel

private def box11434_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram27_run0.bind (run row11434Orientation.signs 9 0x82312130321082ba2183ba82324182312130))).map Grid.toRows)
private def box11434_13_gram27_run32 : Option (Grid 12) := box11434_13_gram27_run32Rows.map Grid.ofRows
private theorem box11434_13_gram27_run32_eq : (box11434_13_gram27_run0.bind (run row11434Orientation.signs 9 0x82312130321082ba2183ba82324182312130)) = box11434_13_gram27_run32 := by decide +kernel

private theorem box11434_13_gram27_run : box11434_13_gram25_right.bind (run row11434Orientation.signs 41 0x82312130321082ba2183ba823241823121304320321082bab27621833241403121304320321082ba76b997b6b27642652183817232412130432082ba76b9b2a9b276769564954295a9659765a26592658792) = box11434_13_gram27_run32 :=
  run_from_eq row11434Orientation.signs 32 9 0x82312130321082ba2183ba823241823121304320321082bab27621833241403121304320321082ba76b997b6b27642652183817232412130432082ba76b9b2a9b276769564954295a9659765a26592658792 box11434_13_gram27_run0_eq (box11434_13_gram27_run32_eq)

def box11434_13_gram27 : Tree 12 := .close 41 0x82312130321082ba2183ba823241823121304320321082bab27621833241403121304320321082ba76b997b6b27642652183817232412130432082ba76b9b2a9b276769564954295a9659765a26592658792
private theorem box11434_13_gram27_checked : box11434_13_gram27.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram27_run (by decide +kernel)

def box11434_13_gram25 : Tree 12 := .split 38 0x82ba324140312130432076b997323241403121304320324140312130432032414031213043203241403121304320b2763241403121304320426532414031432042954031432042a664959765 5 6 (80591661203126) box11434_13_gram26 box11434_13_gram27
private theorem box11434_13_gram25_checked : box11434_13_gram25.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box11434_13_gram25_run box11434_13_gram25_left_eq box11434_13_gram25_right_eq box11434_13_gram26_checked box11434_13_gram27_checked

def box11434_13_gram21 : Tree 12 := .split 2 0x4031a265 5 9 (81664999499445) box11434_13_gram22 box11434_13_gram25
private theorem box11434_13_gram21_checked : box11434_13_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram21_run box11434_13_gram21_left_eq box11434_13_gram21_right_eq box11434_13_gram22_checked box11434_13_gram25_checked

private def box11434_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram20_right.bind (run row11434Orientation.signs 12 0x97b676b997b676b997b676b997b6437176b997657465a265))).map Grid.toRows)
private def box11434_13_gram28_run0 : Option (Grid 12) := box11434_13_gram28_run0Rows.map Grid.ofRows
private theorem box11434_13_gram28_run0_eq : (box11434_13_gram20_right.bind (run row11434Orientation.signs 12 0x97b676b997b676b997b676b997b6437176b997657465a265)) = box11434_13_gram28_run0 := by decide +kernel

private theorem box11434_13_gram28_run : box11434_13_gram20_right.bind (run row11434Orientation.signs 12 0x97b676b997b676b997b676b997b6437176b997657465a265) = box11434_13_gram28_run0 :=
  box11434_13_gram28_run0_eq

private def box11434_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram28_run0 0 0 5 9 (81664999499445) false).map Grid.toRows)
private def box11434_13_gram28_left : Option (Grid 12) := box11434_13_gram28_leftRows.map Grid.ofRows
private theorem box11434_13_gram28_left_eq : splitChild? row11434Orientation.signs box11434_13_gram28_run0 0 0 5 9 (81664999499445) false = box11434_13_gram28_left := by decide +kernel

private def box11434_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram28_run0 0 0 5 9 (81664999499445) true).map Grid.toRows)
private def box11434_13_gram28_right : Option (Grid 12) := box11434_13_gram28_rightRows.map Grid.ofRows
private theorem box11434_13_gram28_right_eq : splitChild? row11434Orientation.signs box11434_13_gram28_run0 0 0 5 9 (81664999499445) true = box11434_13_gram28_right := by decide +kernel

private def box11434_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram28_left.bind (run row11434Orientation.signs 10 0x327076b997b670838792703282ba76b9b2768295))).map Grid.toRows)
private def box11434_13_gram29_run0 : Option (Grid 12) := box11434_13_gram29_run0Rows.map Grid.ofRows
private theorem box11434_13_gram29_run0_eq : (box11434_13_gram28_left.bind (run row11434Orientation.signs 10 0x327076b997b670838792703282ba76b9b2768295)) = box11434_13_gram29_run0 := by decide +kernel

private theorem box11434_13_gram29_run : box11434_13_gram28_left.bind (run row11434Orientation.signs 10 0x327076b997b670838792703282ba76b9b2768295) = box11434_13_gram29_run0 :=
  box11434_13_gram29_run0_eq

private def box11434_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram29_run0 0 0 5 6 (101755408843446) false).map Grid.toRows)
private def box11434_13_gram29_left : Option (Grid 12) := box11434_13_gram29_leftRows.map Grid.ofRows
private theorem box11434_13_gram29_left_eq : splitChild? row11434Orientation.signs box11434_13_gram29_run0 0 0 5 6 (101755408843446) false = box11434_13_gram29_left := by decide +kernel

private def box11434_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram29_run0 0 0 5 6 (101755408843446) true).map Grid.toRows)
private def box11434_13_gram29_right : Option (Grid 12) := box11434_13_gram29_rightRows.map Grid.ofRows
private theorem box11434_13_gram29_right_eq : splitChild? row11434Orientation.signs box11434_13_gram29_run0 0 0 5 6 (101755408843446) true = box11434_13_gram29_right := by decide +kernel

private def box11434_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram29_left.bind (run row11434Orientation.signs 30 0x3182813232418231213043203210429521838172324140312130432082ba92a6ba96a96542658792a9523241403142a6b2766495a465a26592652130))).map Grid.toRows)
private def box11434_13_gram30_run0 : Option (Grid 12) := box11434_13_gram30_run0Rows.map Grid.ofRows
private theorem box11434_13_gram30_run0_eq : (box11434_13_gram29_left.bind (run row11434Orientation.signs 30 0x3182813232418231213043203210429521838172324140312130432082ba92a6ba96a96542658792a9523241403142a6b2766495a465a26592652130)) = box11434_13_gram30_run0 := by decide +kernel

private theorem box11434_13_gram30_run : box11434_13_gram29_left.bind (run row11434Orientation.signs 30 0x3182813232418231213043203210429521838172324140312130432082ba92a6ba96a96542658792a9523241403142a6b2766495a465a26592652130) = box11434_13_gram30_run0 :=
  box11434_13_gram30_run0_eq

def box11434_13_gram30 : Tree 12 := .close 30 0x3182813232418231213043203210429521838172324140312130432082ba92a6ba96a96542658792a9523241403142a6b2766495a465a26592652130
private theorem box11434_13_gram30_checked : box11434_13_gram30.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box11434_13_gram30_run (by decide +kernel)

private def box11434_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram29_right.bind (run row11434Orientation.signs 25 0xa972a752975272818231872121308120321082ba218797b692a6ba96b276a965a9b2879282ba76b9a7659765a26592652130))).map Grid.toRows)
private def box11434_13_gram31_run0 : Option (Grid 12) := box11434_13_gram31_run0Rows.map Grid.ofRows
private theorem box11434_13_gram31_run0_eq : (box11434_13_gram29_right.bind (run row11434Orientation.signs 25 0xa972a752975272818231872121308120321082ba218797b692a6ba96b276a965a9b2879282ba76b9a7659765a26592652130)) = box11434_13_gram31_run0 := by decide +kernel

private theorem box11434_13_gram31_run : box11434_13_gram29_right.bind (run row11434Orientation.signs 25 0xa972a752975272818231872121308120321082ba218797b692a6ba96b276a965a9b2879282ba76b9a7659765a26592652130) = box11434_13_gram31_run0 :=
  box11434_13_gram31_run0_eq

def box11434_13_gram31 : Tree 12 := .close 25 0xa972a752975272818231872121308120321082ba218797b692a6ba96b276a965a9b2879282ba76b9a7659765a26592652130
private theorem box11434_13_gram31_checked : box11434_13_gram31.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram31_run (by decide +kernel)

def box11434_13_gram29 : Tree 12 := .split 10 0x327076b997b670838792703282ba76b9b2768295 5 6 (101755408843446) box11434_13_gram30 box11434_13_gram31
private theorem box11434_13_gram29_checked : box11434_13_gram29.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram29_run box11434_13_gram29_left_eq box11434_13_gram29_right_eq box11434_13_gram30_checked box11434_13_gram31_checked

private def box11434_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram28_right.bind (run row11434Orientation.signs 32 0x83212130321082baa2b8ba96b2762183a9b2813282312130321082ba76b997b6ba96b2762183a9b22130321082ba76b9b2a9218797b6b2768792817287322130321082ba76b9218797b6b2768792213082ba76b997b6b276769582953295a9659765))).map Grid.toRows)
private def box11434_13_gram32_run0 : Option (Grid 12) := box11434_13_gram32_run0Rows.map Grid.ofRows
private theorem box11434_13_gram32_run0_eq : (box11434_13_gram28_right.bind (run row11434Orientation.signs 32 0x83212130321082baa2b8ba96b2762183a9b2813282312130321082ba76b997b6ba96b2762183a9b22130321082ba76b9b2a9218797b6b2768792817287322130321082ba76b9218797b6b2768792213082ba76b997b6b276769582953295a9659765)) = box11434_13_gram32_run0 := by decide +kernel

private def box11434_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram32_run0.bind (run row11434Orientation.signs 17 0x83212130321082baa2b8ba96b2762183a9b2813282312130321082ba76b997b6ba96))).map Grid.toRows)
private def box11434_13_gram32_run32 : Option (Grid 12) := box11434_13_gram32_run32Rows.map Grid.ofRows
private theorem box11434_13_gram32_run32_eq : (box11434_13_gram32_run0.bind (run row11434Orientation.signs 17 0x83212130321082baa2b8ba96b2762183a9b2813282312130321082ba76b997b6ba96)) = box11434_13_gram32_run32 := by decide +kernel

private theorem box11434_13_gram32_run : box11434_13_gram28_right.bind (run row11434Orientation.signs 49 0x83212130321082baa2b8ba96b2762183a9b2813282312130321082ba76b997b6ba96b2762183a9b22130321082ba76b9b2a9218797b6b2768792817287322130321082ba76b9218797b6b2768792213082ba76b997b6b276769582953295a9659765) = box11434_13_gram32_run32 :=
  run_from_eq row11434Orientation.signs 32 17 0x83212130321082baa2b8ba96b2762183a9b2813282312130321082ba76b997b6ba96b2762183a9b22130321082ba76b9b2a9218797b6b2768792817287322130321082ba76b9218797b6b2768792213082ba76b997b6b276769582953295a9659765 box11434_13_gram32_run0_eq (box11434_13_gram32_run32_eq)

def box11434_13_gram32 : Tree 12 := .close 49 0x83212130321082baa2b8ba96b2762183a9b2813282312130321082ba76b997b6ba96b2762183a9b22130321082ba76b9b2a9218797b6b2768792817287322130321082ba76b9218797b6b2768792213082ba76b997b6b276769582953295a9659765
private theorem box11434_13_gram32_checked : box11434_13_gram32.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram32_run (by decide +kernel)

def box11434_13_gram28 : Tree 12 := .split 12 0x97b676b997b676b997b676b997b6437176b997657465a265 5 9 (81664999499445) box11434_13_gram29 box11434_13_gram32
private theorem box11434_13_gram28_checked : box11434_13_gram28.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box11434_13_gram28_run box11434_13_gram28_left_eq box11434_13_gram28_right_eq box11434_13_gram29_checked box11434_13_gram32_checked

def box11434_13_gram20 : Tree 12 := .split 0 0x0 5 6 (91173535023286) box11434_13_gram21 box11434_13_gram28
private theorem box11434_13_gram20_checked : box11434_13_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_13_gram20_run box11434_13_gram20_left_eq box11434_13_gram20_right_eq box11434_13_gram21_checked box11434_13_gram28_checked

def box11434_13_gram4 : Tree 12 := .split 0 0x0 5 9 (63670763700406) box11434_13_gram5 box11434_13_gram20
private theorem box11434_13_gram4_checked : box11434_13_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_13_gram4_run box11434_13_gram4_left_eq box11434_13_gram4_right_eq box11434_13_gram5_checked box11434_13_gram20_checked

def box11434_13_gram2 : Tree 12 := .split 0 0x0 5 6 (70009787382967) box11434_13_gram3 box11434_13_gram4
private theorem box11434_13_gram2_checked : box11434_13_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram2_run box11434_13_gram2_left_eq box11434_13_gram2_right_eq box11434_13_gram3_checked box11434_13_gram4_checked

private def box11434_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram1_right.bind (run row11434Orientation.signs 1 0x8295))).map Grid.toRows)
private def box11434_13_gram33_run0 : Option (Grid 12) := box11434_13_gram33_run0Rows.map Grid.ofRows
private theorem box11434_13_gram33_run0_eq : (box11434_13_gram1_right.bind (run row11434Orientation.signs 1 0x8295)) = box11434_13_gram33_run0 := by decide +kernel

private theorem box11434_13_gram33_run : box11434_13_gram1_right.bind (run row11434Orientation.signs 1 0x8295) = box11434_13_gram33_run0 :=
  box11434_13_gram33_run0_eq

private def box11434_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram33_run0 0 0 5 6 (70009787382967) false).map Grid.toRows)
private def box11434_13_gram33_left : Option (Grid 12) := box11434_13_gram33_leftRows.map Grid.ofRows
private theorem box11434_13_gram33_left_eq : splitChild? row11434Orientation.signs box11434_13_gram33_run0 0 0 5 6 (70009787382967) false = box11434_13_gram33_left := by decide +kernel

private def box11434_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram33_run0 0 0 5 6 (70009787382967) true).map Grid.toRows)
private def box11434_13_gram33_right : Option (Grid 12) := box11434_13_gram33_rightRows.map Grid.ofRows
private theorem box11434_13_gram33_right_eq : splitChild? row11434Orientation.signs box11434_13_gram33_run0 0 0 5 6 (70009787382967) true = box11434_13_gram33_right := by decide +kernel

private def box11434_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram33_left.bind (run row11434Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box11434_13_gram34_run0 : Option (Grid 12) := box11434_13_gram34_run0Rows.map Grid.ofRows
private theorem box11434_13_gram34_run0_eq : (box11434_13_gram33_left.bind (run row11434Orientation.signs 2 0xa652a265)) = box11434_13_gram34_run0 := by decide +kernel

private theorem box11434_13_gram34_run : box11434_13_gram33_left.bind (run row11434Orientation.signs 2 0xa652a265) = box11434_13_gram34_run0 :=
  box11434_13_gram34_run0_eq

def box11434_13_gram34 : Tree 12 := .close 2 0xa652a265
private theorem box11434_13_gram34_checked : box11434_13_gram34.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box11434_13_gram34_run (by decide +kernel)

private def box11434_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram33_right.bind (run row11434Orientation.signs 22 0x97b676b997b676b997b676b997b676b997b676b997b676b997b676b997b676b997b676b997b6937276b99765))).map Grid.toRows)
private def box11434_13_gram35_run0 : Option (Grid 12) := box11434_13_gram35_run0Rows.map Grid.ofRows
private theorem box11434_13_gram35_run0_eq : (box11434_13_gram33_right.bind (run row11434Orientation.signs 22 0x97b676b997b676b997b676b997b676b997b676b997b676b997b676b997b676b997b676b997b6937276b99765)) = box11434_13_gram35_run0 := by decide +kernel

private theorem box11434_13_gram35_run : box11434_13_gram33_right.bind (run row11434Orientation.signs 22 0x97b676b997b676b997b676b997b676b997b676b997b676b997b676b997b676b997b676b997b6937276b99765) = box11434_13_gram35_run0 :=
  box11434_13_gram35_run0_eq

private def box11434_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram35_run0 0 0 5 9 (125184736935235) false).map Grid.toRows)
private def box11434_13_gram35_left : Option (Grid 12) := box11434_13_gram35_leftRows.map Grid.ofRows
private theorem box11434_13_gram35_left_eq : splitChild? row11434Orientation.signs box11434_13_gram35_run0 0 0 5 9 (125184736935235) false = box11434_13_gram35_left := by decide +kernel

private def box11434_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram35_run0 0 0 5 9 (125184736935235) true).map Grid.toRows)
private def box11434_13_gram35_right : Option (Grid 12) := box11434_13_gram35_rightRows.map Grid.ofRows
private theorem box11434_13_gram35_right_eq : splitChild? row11434Orientation.signs box11434_13_gram35_run0 0 0 5 9 (125184736935235) true = box11434_13_gram35_right := by decide +kernel

private theorem box11434_13_gram36_run : box11434_13_gram35_left.bind (run row11434Orientation.signs 0 0x0) = box11434_13_gram35_left :=
  run_from_zero row11434Orientation.signs 0 box11434_13_gram35_left

private def box11434_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram35_left 0 0 5 6 (91173535023286) false).map Grid.toRows)
private def box11434_13_gram36_left : Option (Grid 12) := box11434_13_gram36_leftRows.map Grid.ofRows
private theorem box11434_13_gram36_left_eq : splitChild? row11434Orientation.signs box11434_13_gram35_left 0 0 5 6 (91173535023286) false = box11434_13_gram36_left := by decide +kernel

private def box11434_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram35_left 0 0 5 6 (91173535023286) true).map Grid.toRows)
private def box11434_13_gram36_right : Option (Grid 12) := box11434_13_gram36_rightRows.map Grid.ofRows
private theorem box11434_13_gram36_right_eq : splitChild? row11434Orientation.signs box11434_13_gram35_left 0 0 5 6 (91173535023286) true = box11434_13_gram36_right := by decide +kernel

private def box11434_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram36_left.bind (run row11434Orientation.signs 16 0x4031432040314320403143204031432042758172403182bab27674958796a265))).map Grid.toRows)
private def box11434_13_gram37_run0 : Option (Grid 12) := box11434_13_gram37_run0Rows.map Grid.ofRows
private theorem box11434_13_gram37_run0_eq : (box11434_13_gram36_left.bind (run row11434Orientation.signs 16 0x4031432040314320403143204031432042758172403182bab27674958796a265)) = box11434_13_gram37_run0 := by decide +kernel

private theorem box11434_13_gram37_run : box11434_13_gram36_left.bind (run row11434Orientation.signs 16 0x4031432040314320403143204031432042758172403182bab27674958796a265) = box11434_13_gram37_run0 :=
  box11434_13_gram37_run0_eq

private def box11434_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram37_run0 0 0 5 9 (112421986116859) false).map Grid.toRows)
private def box11434_13_gram37_left : Option (Grid 12) := box11434_13_gram37_leftRows.map Grid.ofRows
private theorem box11434_13_gram37_left_eq : splitChild? row11434Orientation.signs box11434_13_gram37_run0 0 0 5 9 (112421986116859) false = box11434_13_gram37_left := by decide +kernel

private def box11434_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_13_gram37_run0 0 0 5 9 (112421986116859) true).map Grid.toRows)
private def box11434_13_gram37_right : Option (Grid 12) := box11434_13_gram37_rightRows.map Grid.ofRows
private theorem box11434_13_gram37_right_eq : splitChild? row11434Orientation.signs box11434_13_gram37_run0 0 0 5 9 (112421986116859) true = box11434_13_gram37_right := by decide +kernel

private def box11434_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram37_left.bind (run row11434Orientation.signs 32 0x953193212130321021989175539451949154518391328132932121303210219853949154518381522130432053945194518391323241403121304320539432414031213043204295859253928172324140312130432092b64265324140312130432082bab2a9ba9642953295a96540314320))).map Grid.toRows)
private def box11434_13_gram38_run0 : Option (Grid 12) := box11434_13_gram38_run0Rows.map Grid.ofRows
private theorem box11434_13_gram38_run0_eq : (box11434_13_gram37_left.bind (run row11434Orientation.signs 32 0x953193212130321021989175539451949154518391328132932121303210219853949154518381522130432053945194518391323241403121304320539432414031213043204295859253928172324140312130432092b64265324140312130432082bab2a9ba9642953295a96540314320)) = box11434_13_gram38_run0 := by decide +kernel

private def box11434_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram38_run0.bind (run row11434Orientation.signs 25 0x9531932121303210219891755394519491545183913281329321213032102198539491545183815221304320539451945183))).map Grid.toRows)
private def box11434_13_gram38_run32 : Option (Grid 12) := box11434_13_gram38_run32Rows.map Grid.ofRows
private theorem box11434_13_gram38_run32_eq : (box11434_13_gram38_run0.bind (run row11434Orientation.signs 25 0x9531932121303210219891755394519491545183913281329321213032102198539491545183815221304320539451945183)) = box11434_13_gram38_run32 := by decide +kernel

private theorem box11434_13_gram38_run : box11434_13_gram37_left.bind (run row11434Orientation.signs 57 0x953193212130321021989175539451949154518391328132932121303210219853949154518381522130432053945194518391323241403121304320539432414031213043204295859253928172324140312130432092b64265324140312130432082bab2a9ba9642953295a96540314320) = box11434_13_gram38_run32 :=
  run_from_eq row11434Orientation.signs 32 25 0x953193212130321021989175539451949154518391328132932121303210219853949154518381522130432053945194518391323241403121304320539432414031213043204295859253928172324140312130432092b64265324140312130432082bab2a9ba9642953295a96540314320 box11434_13_gram38_run0_eq (box11434_13_gram38_run32_eq)

def box11434_13_gram38 : Tree 12 := .close 57 0x953193212130321021989175539451949154518391328132932121303210219853949154518381522130432053945194518391323241403121304320539432414031213043204295859253928172324140312130432092b64265324140312130432082bab2a9ba9642953295a96540314320
private theorem box11434_13_gram38_checked : box11434_13_gram38.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box11434_13_gram38_run (by decide +kernel)

private def box11434_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram37_right.bind (run row11434Orientation.signs 11 0x932121303210219797b6769592859154518385925392))).map Grid.toRows)
private def box11434_13_gram39_run0 : Option (Grid 12) := box11434_13_gram39_run0Rows.map Grid.ofRows
private theorem box11434_13_gram39_run0_eq : (box11434_13_gram37_right.bind (run row11434Orientation.signs 11 0x932121303210219797b6769592859154518385925392)) = box11434_13_gram39_run0 := by decide +kernel

private theorem box11434_13_gram39_run : box11434_13_gram37_right.bind (run row11434Orientation.signs 11 0x932121303210219797b6769592859154518385925392) = box11434_13_gram39_run0 :=
  box11434_13_gram39_run0_eq

def box11434_13_gram39 : Tree 12 := .close 11 0x932121303210219797b6769592859154518385925392
private theorem box11434_13_gram39_checked : box11434_13_gram39.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram39_run (by decide +kernel)

def box11434_13_gram37 : Tree 12 := .split 16 0x4031432040314320403143204031432042758172403182bab27674958796a265 5 9 (112421986116859) box11434_13_gram38 box11434_13_gram39
private theorem box11434_13_gram37_checked : box11434_13_gram37.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram37_run box11434_13_gram37_left_eq box11434_13_gram37_right_eq box11434_13_gram38_checked box11434_13_gram39_checked

private def box11434_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram36_right.bind (run row11434Orientation.signs 3 0x97b676959765))).map Grid.toRows)
private def box11434_13_gram40_run0 : Option (Grid 12) := box11434_13_gram40_run0Rows.map Grid.ofRows
private theorem box11434_13_gram40_run0_eq : (box11434_13_gram36_right.bind (run row11434Orientation.signs 3 0x97b676959765)) = box11434_13_gram40_run0 := by decide +kernel

private theorem box11434_13_gram40_run : box11434_13_gram36_right.bind (run row11434Orientation.signs 3 0x97b676959765) = box11434_13_gram40_run0 :=
  box11434_13_gram40_run0_eq

def box11434_13_gram40 : Tree 12 := .close 3 0x97b676959765
private theorem box11434_13_gram40_checked : box11434_13_gram40.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram40_run (by decide +kernel)

def box11434_13_gram36 : Tree 12 := .split 0 0x0 5 6 (91173535023286) box11434_13_gram37 box11434_13_gram40
private theorem box11434_13_gram36_checked : box11434_13_gram36.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram36_run box11434_13_gram36_left_eq box11434_13_gram36_right_eq box11434_13_gram37_checked box11434_13_gram40_checked

private def box11434_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_13_gram35_right.bind (run row11434Orientation.signs 1 0x9765))).map Grid.toRows)
private def box11434_13_gram41_run0 : Option (Grid 12) := box11434_13_gram41_run0Rows.map Grid.ofRows
private theorem box11434_13_gram41_run0_eq : (box11434_13_gram35_right.bind (run row11434Orientation.signs 1 0x9765)) = box11434_13_gram41_run0 := by decide +kernel

private theorem box11434_13_gram41_run : box11434_13_gram35_right.bind (run row11434Orientation.signs 1 0x9765) = box11434_13_gram41_run0 :=
  box11434_13_gram41_run0_eq

def box11434_13_gram41 : Tree 12 := .close 1 0x9765
private theorem box11434_13_gram41_checked : box11434_13_gram41.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box11434_13_gram41_run (by decide +kernel)

def box11434_13_gram35 : Tree 12 := .split 22 0x97b676b997b676b997b676b997b676b997b676b997b676b997b676b997b676b997b676b997b6937276b99765 5 9 (125184736935235) box11434_13_gram36 box11434_13_gram41
private theorem box11434_13_gram35_checked : box11434_13_gram35.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box11434_13_gram35_run box11434_13_gram35_left_eq box11434_13_gram35_right_eq box11434_13_gram36_checked box11434_13_gram41_checked

def box11434_13_gram33 : Tree 12 := .split 1 0x8295 5 6 (70009787382967) box11434_13_gram34 box11434_13_gram35
private theorem box11434_13_gram33_checked : box11434_13_gram33.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_13_gram33_run box11434_13_gram33_left_eq box11434_13_gram33_right_eq box11434_13_gram34_checked box11434_13_gram35_checked

def box11434_13_gram1 : Tree 12 := .split 2 0x82a6a265 5 9 (99659235298484) box11434_13_gram2 box11434_13_gram33
theorem box11434_13_gram1_checked : box11434_13_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_13_gram1_run box11434_13_gram1_left_eq box11434_13_gram1_right_eq box11434_13_gram2_checked box11434_13_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
