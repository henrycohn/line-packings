module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box10.Bounds

/-! # Gram checks for row 11434 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11434_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265))).map Grid.toRows)
private def box11434_10_gram1_run0 : Option (Grid 12) := box11434_10_gram1_run0Rows.map Grid.ofRows
private theorem box11434_10_gram1_run0_eq : (box11434_10_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265)) = box11434_10_gram1_run0 := by decide +kernel

private theorem box11434_10_gram1_run : box11434_10_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265) = box11434_10_gram1_run0 :=
  box11434_10_gram1_run0_eq

private def box11434_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram1_run0 0 0 5 9 (100100677718321) false).map Grid.toRows)
private def box11434_10_gram1_left : Option (Grid 12) := box11434_10_gram1_leftRows.map Grid.ofRows
private theorem box11434_10_gram1_left_eq : splitChild? row11434Orientation.signs box11434_10_gram1_run0 0 0 5 9 (100100677718321) false = box11434_10_gram1_left := by decide +kernel

private def box11434_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram1_run0 0 0 5 9 (100100677718321) true).map Grid.toRows)
private def box11434_10_gram1_right : Option (Grid 12) := box11434_10_gram1_rightRows.map Grid.ofRows
private theorem box11434_10_gram1_right_eq : splitChild? row11434Orientation.signs box11434_10_gram1_run0 0 0 5 9 (100100677718321) true = box11434_10_gram1_right := by decide +kernel

private theorem box11434_10_gram2_run : box11434_10_gram1_left.bind (run row11434Orientation.signs 0 0x0) = box11434_10_gram1_left :=
  run_from_zero row11434Orientation.signs 0 box11434_10_gram1_left

private def box11434_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram1_left 0 0 5 6 (68988071763726) false).map Grid.toRows)
private def box11434_10_gram2_left : Option (Grid 12) := box11434_10_gram2_leftRows.map Grid.ofRows
private theorem box11434_10_gram2_left_eq : splitChild? row11434Orientation.signs box11434_10_gram1_left 0 0 5 6 (68988071763726) false = box11434_10_gram2_left := by decide +kernel

private def box11434_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram1_left 0 0 5 6 (68988071763726) true).map Grid.toRows)
private def box11434_10_gram2_right : Option (Grid 12) := box11434_10_gram2_rightRows.map Grid.ofRows
private theorem box11434_10_gram2_right_eq : splitChild? row11434Orientation.signs box11434_10_gram1_left 0 0 5 6 (68988071763726) true = box11434_10_gram2_right := by decide +kernel

private def box11434_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram2_left.bind (run row11434Orientation.signs 4 0xa652a26565a2a265))).map Grid.toRows)
private def box11434_10_gram3_run0 : Option (Grid 12) := box11434_10_gram3_run0Rows.map Grid.ofRows
private theorem box11434_10_gram3_run0_eq : (box11434_10_gram2_left.bind (run row11434Orientation.signs 4 0xa652a26565a2a265)) = box11434_10_gram3_run0 := by decide +kernel

private theorem box11434_10_gram3_run : box11434_10_gram2_left.bind (run row11434Orientation.signs 4 0xa652a26565a2a265) = box11434_10_gram3_run0 :=
  box11434_10_gram3_run0_eq

def box11434_10_gram3 : Tree 12 := .close 4 0xa652a26565a2a265
private theorem box11434_10_gram3_checked : box11434_10_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_10_gram3_run (by decide +kernel)

private theorem box11434_10_gram4_run : box11434_10_gram2_right.bind (run row11434Orientation.signs 0 0x0) = box11434_10_gram2_right :=
  run_from_zero row11434Orientation.signs 0 box11434_10_gram2_right

private def box11434_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram2_right 0 0 5 9 (62253198291285) false).map Grid.toRows)
private def box11434_10_gram4_left : Option (Grid 12) := box11434_10_gram4_leftRows.map Grid.ofRows
private theorem box11434_10_gram4_left_eq : splitChild? row11434Orientation.signs box11434_10_gram2_right 0 0 5 9 (62253198291285) false = box11434_10_gram4_left := by decide +kernel

private def box11434_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram2_right 0 0 5 9 (62253198291285) true).map Grid.toRows)
private def box11434_10_gram4_right : Option (Grid 12) := box11434_10_gram4_rightRows.map Grid.ofRows
private theorem box11434_10_gram4_right_eq : splitChild? row11434Orientation.signs box11434_10_gram2_right 0 0 5 9 (62253198291285) true = box11434_10_gram4_right := by decide +kernel

private theorem box11434_10_gram5_run : box11434_10_gram4_left.bind (run row11434Orientation.signs 0 0x0) = box11434_10_gram4_left :=
  run_from_zero row11434Orientation.signs 0 box11434_10_gram4_left

private def box11434_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram4_left 0 0 5 6 (91279248213464) false).map Grid.toRows)
private def box11434_10_gram5_left : Option (Grid 12) := box11434_10_gram5_leftRows.map Grid.ofRows
private theorem box11434_10_gram5_left_eq : splitChild? row11434Orientation.signs box11434_10_gram4_left 0 0 5 6 (91279248213464) false = box11434_10_gram5_left := by decide +kernel

private def box11434_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram4_left 0 0 5 6 (91279248213464) true).map Grid.toRows)
private def box11434_10_gram5_right : Option (Grid 12) := box11434_10_gram5_rightRows.map Grid.ofRows
private theorem box11434_10_gram5_right_eq : splitChild? row11434Orientation.signs box11434_10_gram4_left 0 0 5 6 (91279248213464) true = box11434_10_gram5_right := by decide +kernel

private def box11434_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram5_left.bind (run row11434Orientation.signs 3 0xa95242a6a265))).map Grid.toRows)
private def box11434_10_gram6_run0 : Option (Grid 12) := box11434_10_gram6_run0Rows.map Grid.ofRows
private theorem box11434_10_gram6_run0_eq : (box11434_10_gram5_left.bind (run row11434Orientation.signs 3 0xa95242a6a265)) = box11434_10_gram6_run0 := by decide +kernel

private theorem box11434_10_gram6_run : box11434_10_gram5_left.bind (run row11434Orientation.signs 3 0xa95242a6a265) = box11434_10_gram6_run0 :=
  box11434_10_gram6_run0_eq

private def box11434_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram6_run0 0 0 5 9 (43329458577767) false).map Grid.toRows)
private def box11434_10_gram6_left : Option (Grid 12) := box11434_10_gram6_leftRows.map Grid.ofRows
private theorem box11434_10_gram6_left_eq : splitChild? row11434Orientation.signs box11434_10_gram6_run0 0 0 5 9 (43329458577767) false = box11434_10_gram6_left := by decide +kernel

private def box11434_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram6_run0 0 0 5 9 (43329458577767) true).map Grid.toRows)
private def box11434_10_gram6_right : Option (Grid 12) := box11434_10_gram6_rightRows.map Grid.ofRows
private theorem box11434_10_gram6_right_eq : splitChild? row11434Orientation.signs box11434_10_gram6_run0 0 0 5 9 (43329458577767) true = box11434_10_gram6_right := by decide +kernel

private def box11434_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram6_left.bind (run row11434Orientation.signs 32 0xa094a98282312130321021832130321021838172324182312140213043203241403121304320817232414031213043203241403121304320324140314320729542658792403182ba64b997b5b495b29592a6ba96b596a965a952))).map Grid.toRows)
private def box11434_10_gram7_run0 : Option (Grid 12) := box11434_10_gram7_run0Rows.map Grid.ofRows
private theorem box11434_10_gram7_run0_eq : (box11434_10_gram6_left.bind (run row11434Orientation.signs 32 0xa094a98282312130321021832130321021838172324182312140213043203241403121304320817232414031213043203241403121304320324140314320729542658792403182ba64b997b5b495b29592a6ba96b596a965a952)) = box11434_10_gram7_run0 := by decide +kernel

private def box11434_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram7_run0.bind (run row11434Orientation.signs 13 0xa094a98282312130321021832130321021838172324182312140))).map Grid.toRows)
private def box11434_10_gram7_run32 : Option (Grid 12) := box11434_10_gram7_run32Rows.map Grid.ofRows
private theorem box11434_10_gram7_run32_eq : (box11434_10_gram7_run0.bind (run row11434Orientation.signs 13 0xa094a98282312130321021832130321021838172324182312140)) = box11434_10_gram7_run32 := by decide +kernel

private theorem box11434_10_gram7_run : box11434_10_gram6_left.bind (run row11434Orientation.signs 45 0xa094a98282312130321021832130321021838172324182312140213043203241403121304320817232414031213043203241403121304320324140314320729542658792403182ba64b997b5b495b29592a6ba96b596a965a952) = box11434_10_gram7_run32 :=
  run_from_eq row11434Orientation.signs 32 13 0xa094a98282312130321021832130321021838172324182312140213043203241403121304320817232414031213043203241403121304320324140314320729542658792403182ba64b997b5b495b29592a6ba96b596a965a952 box11434_10_gram7_run0_eq (box11434_10_gram7_run32_eq)

def box11434_10_gram7 : Tree 12 := .close 45 0xa094a98282312130321021832130321021838172324182312140213043203241403121304320817232414031213043203241403121304320324140314320729542658792403182ba64b997b5b495b29592a6ba96b596a965a952
private theorem box11434_10_gram7_checked : box11434_10_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box11434_10_gram7_run (by decide +kernel)

private def box11434_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram6_right.bind (run row11434Orientation.signs 11 0x40314320403143204031432040314320403143204031))).map Grid.toRows)
private def box11434_10_gram8_run0 : Option (Grid 12) := box11434_10_gram8_run0Rows.map Grid.ofRows
private theorem box11434_10_gram8_run0_eq : (box11434_10_gram6_right.bind (run row11434Orientation.signs 11 0x40314320403143204031432040314320403143204031)) = box11434_10_gram8_run0 := by decide +kernel

private theorem box11434_10_gram8_run : box11434_10_gram6_right.bind (run row11434Orientation.signs 11 0x40314320403143204031432040314320403143204031) = box11434_10_gram8_run0 :=
  box11434_10_gram8_run0_eq

private def box11434_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram8_run0 0 0 5 6 (80133659988595) false).map Grid.toRows)
private def box11434_10_gram8_left : Option (Grid 12) := box11434_10_gram8_leftRows.map Grid.ofRows
private theorem box11434_10_gram8_left_eq : splitChild? row11434Orientation.signs box11434_10_gram8_run0 0 0 5 6 (80133659988595) false = box11434_10_gram8_left := by decide +kernel

private def box11434_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram8_run0 0 0 5 6 (80133659988595) true).map Grid.toRows)
private def box11434_10_gram8_right : Option (Grid 12) := box11434_10_gram8_rightRows.map Grid.ofRows
private theorem box11434_10_gram8_right_eq : splitChild? row11434Orientation.signs box11434_10_gram8_run0 0 0 5 6 (80133659988595) true = box11434_10_gram8_right := by decide +kernel

private def box11434_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram8_left.bind (run row11434Orientation.signs 24 0x318281328231213032102183817232412130432082bab295429532414031432092a6ba96b596a965a265426540314320))).map Grid.toRows)
private def box11434_10_gram9_run0 : Option (Grid 12) := box11434_10_gram9_run0Rows.map Grid.ofRows
private theorem box11434_10_gram9_run0_eq : (box11434_10_gram8_left.bind (run row11434Orientation.signs 24 0x318281328231213032102183817232412130432082bab295429532414031432092a6ba96b596a965a265426540314320)) = box11434_10_gram9_run0 := by decide +kernel

private theorem box11434_10_gram9_run : box11434_10_gram8_left.bind (run row11434Orientation.signs 24 0x318281328231213032102183817232412130432082bab295429532414031432092a6ba96b596a965a265426540314320) = box11434_10_gram9_run0 :=
  box11434_10_gram9_run0_eq

def box11434_10_gram9 : Tree 12 := .close 24 0x318281328231213032102183817232412130432082bab295429532414031432092a6ba96b596a965a265426540314320
private theorem box11434_10_gram9_checked : box11434_10_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box11434_10_gram9_run (by decide +kernel)

private def box11434_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram8_right.bind (run row11434Orientation.signs 22 0x318281328231213032102183817232412130432082bab295429532414031432092a6ba96b596a965a2654265))).map Grid.toRows)
private def box11434_10_gram10_run0 : Option (Grid 12) := box11434_10_gram10_run0Rows.map Grid.ofRows
private theorem box11434_10_gram10_run0_eq : (box11434_10_gram8_right.bind (run row11434Orientation.signs 22 0x318281328231213032102183817232412130432082bab295429532414031432092a6ba96b596a965a2654265)) = box11434_10_gram10_run0 := by decide +kernel

private theorem box11434_10_gram10_run : box11434_10_gram8_right.bind (run row11434Orientation.signs 22 0x318281328231213032102183817232412130432082bab295429532414031432092a6ba96b596a965a2654265) = box11434_10_gram10_run0 :=
  box11434_10_gram10_run0_eq

def box11434_10_gram10 : Tree 12 := .close 22 0x318281328231213032102183817232412130432082bab295429532414031432092a6ba96b596a965a2654265
private theorem box11434_10_gram10_checked : box11434_10_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram10_run (by decide +kernel)

def box11434_10_gram8 : Tree 12 := .split 11 0x40314320403143204031432040314320403143204031 5 6 (80133659988595) box11434_10_gram9 box11434_10_gram10
private theorem box11434_10_gram8_checked : box11434_10_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box11434_10_gram8_run box11434_10_gram8_left_eq box11434_10_gram8_right_eq box11434_10_gram9_checked box11434_10_gram10_checked

def box11434_10_gram6 : Tree 12 := .split 3 0xa95242a6a265 5 9 (43329458577767) box11434_10_gram7 box11434_10_gram8
private theorem box11434_10_gram6_checked : box11434_10_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box11434_10_gram6_run box11434_10_gram6_left_eq box11434_10_gram6_right_eq box11434_10_gram7_checked box11434_10_gram8_checked

private def box11434_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram5_right.bind (run row11434Orientation.signs 3 0x403142a6a265))).map Grid.toRows)
private def box11434_10_gram11_run0 : Option (Grid 12) := box11434_10_gram11_run0Rows.map Grid.ofRows
private theorem box11434_10_gram11_run0_eq : (box11434_10_gram5_right.bind (run row11434Orientation.signs 3 0x403142a6a265)) = box11434_10_gram11_run0 := by decide +kernel

private theorem box11434_10_gram11_run : box11434_10_gram5_right.bind (run row11434Orientation.signs 3 0x403142a6a265) = box11434_10_gram11_run0 :=
  box11434_10_gram11_run0_eq

private def box11434_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram11_run0 0 0 5 9 (43329458577767) false).map Grid.toRows)
private def box11434_10_gram11_left : Option (Grid 12) := box11434_10_gram11_leftRows.map Grid.ofRows
private theorem box11434_10_gram11_left_eq : splitChild? row11434Orientation.signs box11434_10_gram11_run0 0 0 5 9 (43329458577767) false = box11434_10_gram11_left := by decide +kernel

private def box11434_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram11_run0 0 0 5 9 (43329458577767) true).map Grid.toRows)
private def box11434_10_gram11_right : Option (Grid 12) := box11434_10_gram11_rightRows.map Grid.ofRows
private theorem box11434_10_gram11_right_eq : splitChild? row11434Orientation.signs box11434_10_gram11_run0 0 0 5 9 (43329458577767) true = box11434_10_gram11_right := by decide +kernel

private def box11434_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram11_left.bind (run row11434Orientation.signs 6 0x879282bab27692a6a965a952))).map Grid.toRows)
private def box11434_10_gram12_run0 : Option (Grid 12) := box11434_10_gram12_run0Rows.map Grid.ofRows
private theorem box11434_10_gram12_run0_eq : (box11434_10_gram11_left.bind (run row11434Orientation.signs 6 0x879282bab27692a6a965a952)) = box11434_10_gram12_run0 := by decide +kernel

private theorem box11434_10_gram12_run : box11434_10_gram11_left.bind (run row11434Orientation.signs 6 0x879282bab27692a6a965a952) = box11434_10_gram12_run0 :=
  box11434_10_gram12_run0_eq

private def box11434_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram12_run0 0 0 5 6 (102424836438333) false).map Grid.toRows)
private def box11434_10_gram12_left : Option (Grid 12) := box11434_10_gram12_leftRows.map Grid.ofRows
private theorem box11434_10_gram12_left_eq : splitChild? row11434Orientation.signs box11434_10_gram12_run0 0 0 5 6 (102424836438333) false = box11434_10_gram12_left := by decide +kernel

private def box11434_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram12_run0 0 0 5 6 (102424836438333) true).map Grid.toRows)
private def box11434_10_gram12_right : Option (Grid 12) := box11434_10_gram12_rightRows.map Grid.ofRows
private theorem box11434_10_gram12_right_eq : splitChild? row11434Orientation.signs box11434_10_gram12_run0 0 0 5 6 (102424836438333) true = box11434_10_gram12_right := by decide +kernel

private def box11434_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram12_left.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265))).map Grid.toRows)
private def box11434_10_gram13_run0 : Option (Grid 12) := box11434_10_gram13_run0Rows.map Grid.ofRows
private theorem box11434_10_gram13_run0_eq : (box11434_10_gram12_left.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265)) = box11434_10_gram13_run0 := by decide +kernel

private theorem box11434_10_gram13_run : box11434_10_gram12_left.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265) = box11434_10_gram13_run0 :=
  box11434_10_gram13_run0_eq

def box11434_10_gram13 : Tree 12 := .close 13 0x823121303210218381723241432082bab2a6ba96a965a2654265
private theorem box11434_10_gram13_checked : box11434_10_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box11434_10_gram13_run (by decide +kernel)

private def box11434_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram12_right.bind (run row11434Orientation.signs 18 0x823121303210218381723241432082bab2954265879282ba92a642a6ba96b596a965a265))).map Grid.toRows)
private def box11434_10_gram14_run0 : Option (Grid 12) := box11434_10_gram14_run0Rows.map Grid.ofRows
private theorem box11434_10_gram14_run0_eq : (box11434_10_gram12_right.bind (run row11434Orientation.signs 18 0x823121303210218381723241432082bab2954265879282ba92a642a6ba96b596a965a265)) = box11434_10_gram14_run0 := by decide +kernel

private theorem box11434_10_gram14_run : box11434_10_gram12_right.bind (run row11434Orientation.signs 18 0x823121303210218381723241432082bab2954265879282ba92a642a6ba96b596a965a265) = box11434_10_gram14_run0 :=
  box11434_10_gram14_run0_eq

def box11434_10_gram14 : Tree 12 := .close 18 0x823121303210218381723241432082bab2954265879282ba92a642a6ba96b596a965a265
private theorem box11434_10_gram14_checked : box11434_10_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram14_run (by decide +kernel)

def box11434_10_gram12 : Tree 12 := .split 6 0x879282bab27692a6a965a952 5 6 (102424836438333) box11434_10_gram13 box11434_10_gram14
private theorem box11434_10_gram12_checked : box11434_10_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box11434_10_gram12_run box11434_10_gram12_left_eq box11434_10_gram12_right_eq box11434_10_gram13_checked box11434_10_gram14_checked

private def box11434_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram11_right.bind (run row11434Orientation.signs 1 0xa952))).map Grid.toRows)
private def box11434_10_gram15_run0 : Option (Grid 12) := box11434_10_gram15_run0Rows.map Grid.ofRows
private theorem box11434_10_gram15_run0_eq : (box11434_10_gram11_right.bind (run row11434Orientation.signs 1 0xa952)) = box11434_10_gram15_run0 := by decide +kernel

private theorem box11434_10_gram15_run : box11434_10_gram11_right.bind (run row11434Orientation.signs 1 0xa952) = box11434_10_gram15_run0 :=
  box11434_10_gram15_run0_eq

private def box11434_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram15_run0 0 0 5 6 (102424836438333) false).map Grid.toRows)
private def box11434_10_gram15_left : Option (Grid 12) := box11434_10_gram15_leftRows.map Grid.ofRows
private theorem box11434_10_gram15_left_eq : splitChild? row11434Orientation.signs box11434_10_gram15_run0 0 0 5 6 (102424836438333) false = box11434_10_gram15_left := by decide +kernel

private def box11434_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram15_run0 0 0 5 6 (102424836438333) true).map Grid.toRows)
private def box11434_10_gram15_right : Option (Grid 12) := box11434_10_gram15_rightRows.map Grid.ofRows
private theorem box11434_10_gram15_right_eq : splitChild? row11434Orientation.signs box11434_10_gram15_run0 0 0 5 6 (102424836438333) true = box11434_10_gram15_right := by decide +kernel

private def box11434_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram15_left.bind (run row11434Orientation.signs 19 0x8231213032102183817232412130432082bab29532414031432092a6ba96b596a965a2654265))).map Grid.toRows)
private def box11434_10_gram16_run0 : Option (Grid 12) := box11434_10_gram16_run0Rows.map Grid.ofRows
private theorem box11434_10_gram16_run0_eq : (box11434_10_gram15_left.bind (run row11434Orientation.signs 19 0x8231213032102183817232412130432082bab29532414031432092a6ba96b596a965a2654265)) = box11434_10_gram16_run0 := by decide +kernel

private theorem box11434_10_gram16_run : box11434_10_gram15_left.bind (run row11434Orientation.signs 19 0x8231213032102183817232412130432082bab29532414031432092a6ba96b596a965a2654265) = box11434_10_gram16_run0 :=
  box11434_10_gram16_run0_eq

def box11434_10_gram16 : Tree 12 := .close 19 0x8231213032102183817232412130432082bab29532414031432092a6ba96b596a965a2654265
private theorem box11434_10_gram16_checked : box11434_10_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box11434_10_gram16_run (by decide +kernel)

private def box11434_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram15_right.bind (run row11434Orientation.signs 20 0x3120218381723241213043203210218742954265879282ba92a642a6ba96b276a9659765a2657654))).map Grid.toRows)
private def box11434_10_gram17_run0 : Option (Grid 12) := box11434_10_gram17_run0Rows.map Grid.ofRows
private theorem box11434_10_gram17_run0_eq : (box11434_10_gram15_right.bind (run row11434Orientation.signs 20 0x3120218381723241213043203210218742954265879282ba92a642a6ba96b276a9659765a2657654)) = box11434_10_gram17_run0 := by decide +kernel

private theorem box11434_10_gram17_run : box11434_10_gram15_right.bind (run row11434Orientation.signs 20 0x3120218381723241213043203210218742954265879282ba92a642a6ba96b276a9659765a2657654) = box11434_10_gram17_run0 :=
  box11434_10_gram17_run0_eq

def box11434_10_gram17 : Tree 12 := .close 20 0x3120218381723241213043203210218742954265879282ba92a642a6ba96b276a9659765a2657654
private theorem box11434_10_gram17_checked : box11434_10_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram17_run (by decide +kernel)

def box11434_10_gram15 : Tree 12 := .split 1 0xa952 5 6 (102424836438333) box11434_10_gram16 box11434_10_gram17
private theorem box11434_10_gram15_checked : box11434_10_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box11434_10_gram15_run box11434_10_gram15_left_eq box11434_10_gram15_right_eq box11434_10_gram16_checked box11434_10_gram17_checked

def box11434_10_gram11 : Tree 12 := .split 3 0x403142a6a265 5 9 (43329458577767) box11434_10_gram12 box11434_10_gram15
private theorem box11434_10_gram11_checked : box11434_10_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box11434_10_gram11_run box11434_10_gram11_left_eq box11434_10_gram11_right_eq box11434_10_gram12_checked box11434_10_gram15_checked

def box11434_10_gram5 : Tree 12 := .split 0 0x0 5 6 (91279248213464) box11434_10_gram6 box11434_10_gram11
private theorem box11434_10_gram5_checked : box11434_10_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_10_gram5_run box11434_10_gram5_left_eq box11434_10_gram5_right_eq box11434_10_gram6_checked box11434_10_gram11_checked

private theorem box11434_10_gram18_run : box11434_10_gram4_right.bind (run row11434Orientation.signs 0 0x0) = box11434_10_gram4_right :=
  run_from_zero row11434Orientation.signs 0 box11434_10_gram4_right

private def box11434_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram4_right 0 0 5 6 (91279248213464) false).map Grid.toRows)
private def box11434_10_gram18_left : Option (Grid 12) := box11434_10_gram18_leftRows.map Grid.ofRows
private theorem box11434_10_gram18_left_eq : splitChild? row11434Orientation.signs box11434_10_gram4_right 0 0 5 6 (91279248213464) false = box11434_10_gram18_left := by decide +kernel

private def box11434_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram4_right 0 0 5 6 (91279248213464) true).map Grid.toRows)
private def box11434_10_gram18_right : Option (Grid 12) := box11434_10_gram18_rightRows.map Grid.ofRows
private theorem box11434_10_gram18_right_eq : splitChild? row11434Orientation.signs box11434_10_gram4_right 0 0 5 6 (91279248213464) true = box11434_10_gram18_right := by decide +kernel

private def box11434_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram18_left.bind (run row11434Orientation.signs 5 0x40314320403142a6a265))).map Grid.toRows)
private def box11434_10_gram19_run0 : Option (Grid 12) := box11434_10_gram19_run0Rows.map Grid.ofRows
private theorem box11434_10_gram19_run0_eq : (box11434_10_gram18_left.bind (run row11434Orientation.signs 5 0x40314320403142a6a265)) = box11434_10_gram19_run0 := by decide +kernel

private theorem box11434_10_gram19_run : box11434_10_gram18_left.bind (run row11434Orientation.signs 5 0x40314320403142a6a265) = box11434_10_gram19_run0 :=
  box11434_10_gram19_run0_eq

private def box11434_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram19_run0 0 0 5 9 (81176938004803) false).map Grid.toRows)
private def box11434_10_gram19_left : Option (Grid 12) := box11434_10_gram19_leftRows.map Grid.ofRows
private theorem box11434_10_gram19_left_eq : splitChild? row11434Orientation.signs box11434_10_gram19_run0 0 0 5 9 (81176938004803) false = box11434_10_gram19_left := by decide +kernel

private def box11434_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram19_run0 0 0 5 9 (81176938004803) true).map Grid.toRows)
private def box11434_10_gram19_right : Option (Grid 12) := box11434_10_gram19_rightRows.map Grid.ofRows
private theorem box11434_10_gram19_right_eq : splitChild? row11434Orientation.signs box11434_10_gram19_run0 0 0 5 9 (81176938004803) true = box11434_10_gram19_right := by decide +kernel

private def box11434_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram19_left.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321051942183938261529132324182312130432032105194218393828172873291323241823140312140213043209382817232418231403121402130432082bab276765481723241403140212130432082bab276769574958792324140312130432082bab27697b5324140314320b59664954295926540314320))).map Grid.toRows)
private def box11434_10_gram20_run0 : Option (Grid 12) := box11434_10_gram20_run0Rows.map Grid.ofRows
private theorem box11434_10_gram20_run0_eq : (box11434_10_gram19_left.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321051942183938261529132324182312130432032105194218393828172873291323241823140312140213043209382817232418231403121402130432082bab276765481723241403140212130432082bab276769574958792324140312130432082bab27697b5324140314320b59664954295926540314320)) = box11434_10_gram20_run0 := by decide +kernel

private def box11434_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram20_run0.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276218376512130321082bab27651942183615291327651213032105194218393826152913232418231213043203210519421839382817287329132324182314031214021304320938281723241823140312140))).map Grid.toRows)
private def box11434_10_gram20_run32 : Option (Grid 12) := box11434_10_gram20_run32Rows.map Grid.ofRows
private theorem box11434_10_gram20_run32_eq : (box11434_10_gram20_run0.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276218376512130321082bab27651942183615291327651213032105194218393826152913232418231213043203210519421839382817287329132324182314031214021304320938281723241823140312140)) = box11434_10_gram20_run32 := by decide +kernel

private def box11434_10_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram20_run32.bind (run row11434Orientation.signs 16 0x3182813282312130321082bab276218376512130321082bab276519421836152))).map Grid.toRows)
private def box11434_10_gram20_run64 : Option (Grid 12) := box11434_10_gram20_run64Rows.map Grid.ofRows
private theorem box11434_10_gram20_run64_eq : (box11434_10_gram20_run32.bind (run row11434Orientation.signs 16 0x3182813282312130321082bab276218376512130321082bab276519421836152)) = box11434_10_gram20_run64 := by decide +kernel

private theorem box11434_10_gram20_run : box11434_10_gram19_left.bind (run row11434Orientation.signs 80 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321051942183938261529132324182312130432032105194218393828172873291323241823140312140213043209382817232418231403121402130432082bab276765481723241403140212130432082bab276769574958792324140312130432082bab27697b5324140314320b59664954295926540314320) = box11434_10_gram20_run64 :=
  run_from_eq row11434Orientation.signs 32 48 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321051942183938261529132324182312130432032105194218393828172873291323241823140312140213043209382817232418231403121402130432082bab276765481723241403140212130432082bab276769574958792324140312130432082bab27697b5324140314320b59664954295926540314320 box11434_10_gram20_run0_eq (run_from_eq row11434Orientation.signs 32 16 0x3182813282312130321082bab276218376512130321082bab27651942183615291327651213032105194218393826152913232418231213043203210519421839382817287329132324182314031214021304320938281723241823140312140 box11434_10_gram20_run32_eq (box11434_10_gram20_run64_eq))

def box11434_10_gram20 : Tree 12 := .close 80 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321051942183938261529132324182312130432032105194218393828172873291323241823140312140213043209382817232418231403121402130432082bab276765481723241403140212130432082bab276769574958792324140312130432082bab27697b5324140314320b59664954295926540314320
private theorem box11434_10_gram20_checked : box11434_10_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box11434_10_gram20_run (by decide +kernel)

private def box11434_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram19_right.bind (run row11434Orientation.signs 32 0x82ba324140312130432076b932414031213043209732324140312130324121304320b276324140312130432076b987929732324140312130432082ba3241403121304320b276426593723241403143206495829542959765))).map Grid.toRows)
private def box11434_10_gram21_run0 : Option (Grid 12) := box11434_10_gram21_run0Rows.map Grid.ofRows
private theorem box11434_10_gram21_run0_eq : (box11434_10_gram19_right.bind (run row11434Orientation.signs 32 0x82ba324140312130432076b932414031213043209732324140312130324121304320b276324140312130432076b987929732324140312130432082ba3241403121304320b276426593723241403143206495829542959765)) = box11434_10_gram21_run0 := by decide +kernel

private def box11434_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram21_run0.bind (run row11434Orientation.signs 12 0x82ba324140312130432076b9324140312130432097323241))).map Grid.toRows)
private def box11434_10_gram21_run32 : Option (Grid 12) := box11434_10_gram21_run32Rows.map Grid.ofRows
private theorem box11434_10_gram21_run32_eq : (box11434_10_gram21_run0.bind (run row11434Orientation.signs 12 0x82ba324140312130432076b9324140312130432097323241)) = box11434_10_gram21_run32 := by decide +kernel

private theorem box11434_10_gram21_run : box11434_10_gram19_right.bind (run row11434Orientation.signs 44 0x82ba324140312130432076b932414031213043209732324140312130324121304320b276324140312130432076b987929732324140312130432082ba3241403121304320b276426593723241403143206495829542959765) = box11434_10_gram21_run32 :=
  run_from_eq row11434Orientation.signs 32 12 0x82ba324140312130432076b932414031213043209732324140312130324121304320b276324140312130432076b987929732324140312130432082ba3241403121304320b276426593723241403143206495829542959765 box11434_10_gram21_run0_eq (box11434_10_gram21_run32_eq)

private def box11434_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram21_run32 0 0 5 6 (80133659988595) false).map Grid.toRows)
private def box11434_10_gram21_left : Option (Grid 12) := box11434_10_gram21_leftRows.map Grid.ofRows
private theorem box11434_10_gram21_left_eq : splitChild? row11434Orientation.signs box11434_10_gram21_run32 0 0 5 6 (80133659988595) false = box11434_10_gram21_left := by decide +kernel

private def box11434_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram21_run32 0 0 5 6 (80133659988595) true).map Grid.toRows)
private def box11434_10_gram21_right : Option (Grid 12) := box11434_10_gram21_rightRows.map Grid.ofRows
private theorem box11434_10_gram21_right_eq : splitChild? row11434Orientation.signs box11434_10_gram21_run32 0 0 5 6 (80133659988595) true = box11434_10_gram21_right := by decide +kernel

private def box11434_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram21_left.bind (run row11434Orientation.signs 32 0x51b7b185b1755194914385a285929382b1329132813271323241823121304320321082bab3a8b276b195b37542655394519476542183a392539293829132813232418231403121402130432082bab2a9ba96b596b276749564954295a965a26592658172873232414031402121304320))).map Grid.toRows)
private def box11434_10_gram22_run0 : Option (Grid 12) := box11434_10_gram22_run0Rows.map Grid.ofRows
private theorem box11434_10_gram22_run0_eq : (box11434_10_gram21_left.bind (run row11434Orientation.signs 32 0x51b7b185b1755194914385a285929382b1329132813271323241823121304320321082bab3a8b276b195b37542655394519476542183a392539293829132813232418231403121402130432082bab2a9ba96b596b276749564954295a965a26592658172873232414031402121304320)) = box11434_10_gram22_run0 := by decide +kernel

private def box11434_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram22_run0.bind (run row11434Orientation.signs 24 0x51b7b185b1755194914385a285929382b1329132813271323241823121304320321082bab3a8b276b195b37542655394))).map Grid.toRows)
private def box11434_10_gram22_run32 : Option (Grid 12) := box11434_10_gram22_run32Rows.map Grid.ofRows
private theorem box11434_10_gram22_run32_eq : (box11434_10_gram22_run0.bind (run row11434Orientation.signs 24 0x51b7b185b1755194914385a285929382b1329132813271323241823121304320321082bab3a8b276b195b37542655394)) = box11434_10_gram22_run32 := by decide +kernel

private theorem box11434_10_gram22_run : box11434_10_gram21_left.bind (run row11434Orientation.signs 56 0x51b7b185b1755194914385a285929382b1329132813271323241823121304320321082bab3a8b276b195b37542655394519476542183a392539293829132813232418231403121402130432082bab2a9ba96b596b276749564954295a965a26592658172873232414031402121304320) = box11434_10_gram22_run32 :=
  run_from_eq row11434Orientation.signs 32 24 0x51b7b185b1755194914385a285929382b1329132813271323241823121304320321082bab3a8b276b195b37542655394519476542183a392539293829132813232418231403121402130432082bab2a9ba96b596b276749564954295a965a26592658172873232414031402121304320 box11434_10_gram22_run0_eq (box11434_10_gram22_run32_eq)

def box11434_10_gram22 : Tree 12 := .close 56 0x51b7b185b1755194914385a285929382b1329132813271323241823121304320321082bab3a8b276b195b37542655394519476542183a392539293829132813232418231403121402130432082bab2a9ba96b596b276749564954295a965a26592658172873232414031402121304320
private theorem box11434_10_gram22_checked : box11434_10_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box11434_10_gram22_run (by decide +kernel)

private def box11434_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram21_right.bind (run row11434Orientation.signs 17 0x3182813232418231213043203210426521833241432082ba64954295a26592658172))).map Grid.toRows)
private def box11434_10_gram23_run0 : Option (Grid 12) := box11434_10_gram23_run0Rows.map Grid.ofRows
private theorem box11434_10_gram23_run0_eq : (box11434_10_gram21_right.bind (run row11434Orientation.signs 17 0x3182813232418231213043203210426521833241432082ba64954295a26592658172)) = box11434_10_gram23_run0 := by decide +kernel

private theorem box11434_10_gram23_run : box11434_10_gram21_right.bind (run row11434Orientation.signs 17 0x3182813232418231213043203210426521833241432082ba64954295a26592658172) = box11434_10_gram23_run0 :=
  box11434_10_gram23_run0_eq

def box11434_10_gram23 : Tree 12 := .close 17 0x3182813232418231213043203210426521833241432082ba64954295a26592658172
private theorem box11434_10_gram23_checked : box11434_10_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram23_run (by decide +kernel)

def box11434_10_gram21 : Tree 12 := .split 44 0x82ba324140312130432076b932414031213043209732324140312130324121304320b276324140312130432076b987929732324140312130432082ba3241403121304320b276426593723241403143206495829542959765 5 6 (80133659988595) box11434_10_gram22 box11434_10_gram23
private theorem box11434_10_gram21_checked : box11434_10_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box11434_10_gram21_run box11434_10_gram21_left_eq box11434_10_gram21_right_eq box11434_10_gram22_checked box11434_10_gram23_checked

def box11434_10_gram19 : Tree 12 := .split 5 0x40314320403142a6a265 5 9 (81176938004803) box11434_10_gram20 box11434_10_gram21
private theorem box11434_10_gram19_checked : box11434_10_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box11434_10_gram19_run box11434_10_gram19_left_eq box11434_10_gram19_right_eq box11434_10_gram20_checked box11434_10_gram21_checked

private def box11434_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram18_right.bind (run row11434Orientation.signs 7 0x9782403182a642a686959765a265))).map Grid.toRows)
private def box11434_10_gram24_run0 : Option (Grid 12) := box11434_10_gram24_run0Rows.map Grid.ofRows
private theorem box11434_10_gram24_run0_eq : (box11434_10_gram18_right.bind (run row11434Orientation.signs 7 0x9782403182a642a686959765a265)) = box11434_10_gram24_run0 := by decide +kernel

private theorem box11434_10_gram24_run : box11434_10_gram18_right.bind (run row11434Orientation.signs 7 0x9782403182a642a686959765a265) = box11434_10_gram24_run0 :=
  box11434_10_gram24_run0_eq

private def box11434_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram24_run0 0 0 5 9 (81176938004803) false).map Grid.toRows)
private def box11434_10_gram24_left : Option (Grid 12) := box11434_10_gram24_leftRows.map Grid.ofRows
private theorem box11434_10_gram24_left_eq : splitChild? row11434Orientation.signs box11434_10_gram24_run0 0 0 5 9 (81176938004803) false = box11434_10_gram24_left := by decide +kernel

private def box11434_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram24_run0 0 0 5 9 (81176938004803) true).map Grid.toRows)
private def box11434_10_gram24_right : Option (Grid 12) := box11434_10_gram24_rightRows.map Grid.ofRows
private theorem box11434_10_gram24_right_eq : splitChild? row11434Orientation.signs box11434_10_gram24_run0 0 0 5 9 (81176938004803) true = box11434_10_gram24_right := by decide +kernel

private def box11434_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram24_left.bind (run row11434Orientation.signs 21 0x213097b68792327082ba76b997b6b2767082703282ba76b997b6b276879282ba76b997b6b27676b98295))).map Grid.toRows)
private def box11434_10_gram25_run0 : Option (Grid 12) := box11434_10_gram25_run0Rows.map Grid.ofRows
private theorem box11434_10_gram25_run0_eq : (box11434_10_gram24_left.bind (run row11434Orientation.signs 21 0x213097b68792327082ba76b997b6b2767082703282ba76b997b6b276879282ba76b997b6b27676b98295)) = box11434_10_gram25_run0 := by decide +kernel

private theorem box11434_10_gram25_run : box11434_10_gram24_left.bind (run row11434Orientation.signs 21 0x213097b68792327082ba76b997b6b2767082703282ba76b997b6b276879282ba76b997b6b27676b98295) = box11434_10_gram25_run0 :=
  box11434_10_gram25_run0_eq

private def box11434_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram25_run0 0 0 5 6 (102424836438333) false).map Grid.toRows)
private def box11434_10_gram25_left : Option (Grid 12) := box11434_10_gram25_leftRows.map Grid.ofRows
private theorem box11434_10_gram25_left_eq : splitChild? row11434Orientation.signs box11434_10_gram25_run0 0 0 5 6 (102424836438333) false = box11434_10_gram25_left := by decide +kernel

private def box11434_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram25_run0 0 0 5 6 (102424836438333) true).map Grid.toRows)
private def box11434_10_gram25_right : Option (Grid 12) := box11434_10_gram25_rightRows.map Grid.ofRows
private theorem box11434_10_gram25_right_eq : splitChild? row11434Orientation.signs box11434_10_gram25_run0 0 0 5 6 (102424836438333) true = box11434_10_gram25_right := by decide +kernel

private def box11434_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram25_left.bind (run row11434Orientation.signs 16 0x823121303210218381723241213082baba96a965a95232414320a26592654265))).map Grid.toRows)
private def box11434_10_gram26_run0 : Option (Grid 12) := box11434_10_gram26_run0Rows.map Grid.ofRows
private theorem box11434_10_gram26_run0_eq : (box11434_10_gram25_left.bind (run row11434Orientation.signs 16 0x823121303210218381723241213082baba96a965a95232414320a26592654265)) = box11434_10_gram26_run0 := by decide +kernel

private theorem box11434_10_gram26_run : box11434_10_gram25_left.bind (run row11434Orientation.signs 16 0x823121303210218381723241213082baba96a965a95232414320a26592654265) = box11434_10_gram26_run0 :=
  box11434_10_gram26_run0_eq

def box11434_10_gram26 : Tree 12 := .close 16 0x823121303210218381723241213082baba96a965a95232414320a26592654265
private theorem box11434_10_gram26_checked : box11434_10_gram26.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box11434_10_gram26_run (by decide +kernel)

private def box11434_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram25_right.bind (run row11434Orientation.signs 27 0x8752873272818231872182302130321085ba82ba2187ba96b276a965a9b28792817282ba76b997b685a6b596b27676959765a2659265))).map Grid.toRows)
private def box11434_10_gram27_run0 : Option (Grid 12) := box11434_10_gram27_run0Rows.map Grid.ofRows
private theorem box11434_10_gram27_run0_eq : (box11434_10_gram25_right.bind (run row11434Orientation.signs 27 0x8752873272818231872182302130321085ba82ba2187ba96b276a965a9b28792817282ba76b997b685a6b596b27676959765a2659265)) = box11434_10_gram27_run0 := by decide +kernel

private theorem box11434_10_gram27_run : box11434_10_gram25_right.bind (run row11434Orientation.signs 27 0x8752873272818231872182302130321085ba82ba2187ba96b276a965a9b28792817282ba76b997b685a6b596b27676959765a2659265) = box11434_10_gram27_run0 :=
  box11434_10_gram27_run0_eq

def box11434_10_gram27 : Tree 12 := .close 27 0x8752873272818231872182302130321085ba82ba2187ba96b276a965a9b28792817282ba76b997b685a6b596b27676959765a2659265
private theorem box11434_10_gram27_checked : box11434_10_gram27.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram27_run (by decide +kernel)

def box11434_10_gram25 : Tree 12 := .split 21 0x213097b68792327082ba76b997b6b2767082703282ba76b997b6b276879282ba76b997b6b27676b98295 5 6 (102424836438333) box11434_10_gram26 box11434_10_gram27
private theorem box11434_10_gram25_checked : box11434_10_gram25.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box11434_10_gram25_run box11434_10_gram25_left_eq box11434_10_gram25_right_eq box11434_10_gram26_checked box11434_10_gram27_checked

private def box11434_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram24_right.bind (run row11434Orientation.signs 27 0x8321213032102183813282312130321082bab276218381722130321082ba76b9218797b6b276879282ba76b997b6b276769582959765))).map Grid.toRows)
private def box11434_10_gram28_run0 : Option (Grid 12) := box11434_10_gram28_run0Rows.map Grid.ofRows
private theorem box11434_10_gram28_run0_eq : (box11434_10_gram24_right.bind (run row11434Orientation.signs 27 0x8321213032102183813282312130321082bab276218381722130321082ba76b9218797b6b276879282ba76b997b6b276769582959765)) = box11434_10_gram28_run0 := by decide +kernel

private theorem box11434_10_gram28_run : box11434_10_gram24_right.bind (run row11434Orientation.signs 27 0x8321213032102183813282312130321082bab276218381722130321082ba76b9218797b6b276879282ba76b997b6b276769582959765) = box11434_10_gram28_run0 :=
  box11434_10_gram28_run0_eq

def box11434_10_gram28 : Tree 12 := .close 27 0x8321213032102183813282312130321082bab276218381722130321082ba76b9218797b6b276879282ba76b997b6b276769582959765
private theorem box11434_10_gram28_checked : box11434_10_gram28.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram28_run (by decide +kernel)

def box11434_10_gram24 : Tree 12 := .split 7 0x9782403182a642a686959765a265 5 9 (81176938004803) box11434_10_gram25 box11434_10_gram28
private theorem box11434_10_gram24_checked : box11434_10_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box11434_10_gram24_run box11434_10_gram24_left_eq box11434_10_gram24_right_eq box11434_10_gram25_checked box11434_10_gram28_checked

def box11434_10_gram18 : Tree 12 := .split 0 0x0 5 6 (91279248213464) box11434_10_gram19 box11434_10_gram24
private theorem box11434_10_gram18_checked : box11434_10_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_10_gram18_run box11434_10_gram18_left_eq box11434_10_gram18_right_eq box11434_10_gram19_checked box11434_10_gram24_checked

def box11434_10_gram4 : Tree 12 := .split 0 0x0 5 9 (62253198291285) box11434_10_gram5 box11434_10_gram18
private theorem box11434_10_gram4_checked : box11434_10_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_10_gram4_run box11434_10_gram4_left_eq box11434_10_gram4_right_eq box11434_10_gram5_checked box11434_10_gram18_checked

def box11434_10_gram2 : Tree 12 := .split 0 0x0 5 6 (68988071763726) box11434_10_gram3 box11434_10_gram4
private theorem box11434_10_gram2_checked : box11434_10_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_10_gram2_run box11434_10_gram2_left_eq box11434_10_gram2_right_eq box11434_10_gram3_checked box11434_10_gram4_checked

private def box11434_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram1_right.bind (run row11434Orientation.signs 1 0x5392))).map Grid.toRows)
private def box11434_10_gram29_run0 : Option (Grid 12) := box11434_10_gram29_run0Rows.map Grid.ofRows
private theorem box11434_10_gram29_run0_eq : (box11434_10_gram1_right.bind (run row11434Orientation.signs 1 0x5392)) = box11434_10_gram29_run0 := by decide +kernel

private theorem box11434_10_gram29_run : box11434_10_gram1_right.bind (run row11434Orientation.signs 1 0x5392) = box11434_10_gram29_run0 :=
  box11434_10_gram29_run0_eq

private def box11434_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram29_run0 0 0 5 6 (68988071763726) false).map Grid.toRows)
private def box11434_10_gram29_left : Option (Grid 12) := box11434_10_gram29_leftRows.map Grid.ofRows
private theorem box11434_10_gram29_left_eq : splitChild? row11434Orientation.signs box11434_10_gram29_run0 0 0 5 6 (68988071763726) false = box11434_10_gram29_left := by decide +kernel

private def box11434_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram29_run0 0 0 5 6 (68988071763726) true).map Grid.toRows)
private def box11434_10_gram29_right : Option (Grid 12) := box11434_10_gram29_rightRows.map Grid.ofRows
private theorem box11434_10_gram29_right_eq : splitChild? row11434Orientation.signs box11434_10_gram29_run0 0 0 5 6 (68988071763726) true = box11434_10_gram29_right := by decide +kernel

private def box11434_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram29_left.bind (run row11434Orientation.signs 4 0xa652a26565a2a265))).map Grid.toRows)
private def box11434_10_gram30_run0 : Option (Grid 12) := box11434_10_gram30_run0Rows.map Grid.ofRows
private theorem box11434_10_gram30_run0_eq : (box11434_10_gram29_left.bind (run row11434Orientation.signs 4 0xa652a26565a2a265)) = box11434_10_gram30_run0 := by decide +kernel

private theorem box11434_10_gram30_run : box11434_10_gram29_left.bind (run row11434Orientation.signs 4 0xa652a26565a2a265) = box11434_10_gram30_run0 :=
  box11434_10_gram30_run0_eq

def box11434_10_gram30 : Tree 12 := .close 4 0xa652a26565a2a265
private theorem box11434_10_gram30_checked : box11434_10_gram30.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box11434_10_gram30_run (by decide +kernel)

private def box11434_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram29_right.bind (run row11434Orientation.signs 27 0x327082ba97b6b27682957083879295827032327082ba76b997b6b2767032327076b997b676b997b67083879276b982a686959765a265))).map Grid.toRows)
private def box11434_10_gram31_run0 : Option (Grid 12) := box11434_10_gram31_run0Rows.map Grid.ofRows
private theorem box11434_10_gram31_run0_eq : (box11434_10_gram29_right.bind (run row11434Orientation.signs 27 0x327082ba97b6b27682957083879295827032327082ba76b997b6b2767032327076b997b676b997b67083879276b982a686959765a265)) = box11434_10_gram31_run0 := by decide +kernel

private theorem box11434_10_gram31_run : box11434_10_gram29_right.bind (run row11434Orientation.signs 27 0x327082ba97b6b27682957083879295827032327082ba76b997b6b2767032327076b997b676b997b67083879276b982a686959765a265) = box11434_10_gram31_run0 :=
  box11434_10_gram31_run0_eq

private def box11434_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram31_run0 0 0 5 9 (128975723643011) false).map Grid.toRows)
private def box11434_10_gram31_left : Option (Grid 12) := box11434_10_gram31_leftRows.map Grid.ofRows
private theorem box11434_10_gram31_left_eq : splitChild? row11434Orientation.signs box11434_10_gram31_run0 0 0 5 9 (128975723643011) false = box11434_10_gram31_left := by decide +kernel

private def box11434_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram31_run0 0 0 5 9 (128975723643011) true).map Grid.toRows)
private def box11434_10_gram31_right : Option (Grid 12) := box11434_10_gram31_rightRows.map Grid.ofRows
private theorem box11434_10_gram31_right_eq : splitChild? row11434Orientation.signs box11434_10_gram31_run0 0 0 5 9 (128975723643011) true = box11434_10_gram31_right := by decide +kernel

private def box11434_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram31_left.bind (run row11434Orientation.signs 32 0x42756072403143204031432074954275708387924031432082ba97b6b276749542754031432076b997b6749542754031432076b997b674954031432076b997b64275403176b97495b072))).map Grid.toRows)
private def box11434_10_gram32_run0 : Option (Grid 12) := box11434_10_gram32_run0Rows.map Grid.ofRows
private theorem box11434_10_gram32_run0_eq : (box11434_10_gram31_left.bind (run row11434Orientation.signs 32 0x42756072403143204031432074954275708387924031432082ba97b6b276749542754031432076b997b6749542754031432076b997b674954031432076b997b64275403176b97495b072)) = box11434_10_gram32_run0 := by decide +kernel

private def box11434_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram32_run0.bind (run row11434Orientation.signs 5 0x42756072403143204031))).map Grid.toRows)
private def box11434_10_gram32_run32 : Option (Grid 12) := box11434_10_gram32_run32Rows.map Grid.ofRows
private theorem box11434_10_gram32_run32_eq : (box11434_10_gram32_run0.bind (run row11434Orientation.signs 5 0x42756072403143204031)) = box11434_10_gram32_run32 := by decide +kernel

private theorem box11434_10_gram32_run : box11434_10_gram31_left.bind (run row11434Orientation.signs 37 0x42756072403143204031432074954275708387924031432082ba97b6b276749542754031432076b997b6749542754031432076b997b674954031432076b997b64275403176b97495b072) = box11434_10_gram32_run32 :=
  run_from_eq row11434Orientation.signs 32 5 0x42756072403143204031432074954275708387924031432082ba97b6b276749542754031432076b997b6749542754031432076b997b674954031432076b997b64275403176b97495b072 box11434_10_gram32_run0_eq (box11434_10_gram32_run32_eq)

private def box11434_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram32_run32 0 0 5 6 (91279248213464) false).map Grid.toRows)
private def box11434_10_gram32_left : Option (Grid 12) := box11434_10_gram32_leftRows.map Grid.ofRows
private theorem box11434_10_gram32_left_eq : splitChild? row11434Orientation.signs box11434_10_gram32_run32 0 0 5 6 (91279248213464) false = box11434_10_gram32_left := by decide +kernel

private def box11434_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram32_run32 0 0 5 6 (91279248213464) true).map Grid.toRows)
private def box11434_10_gram32_right : Option (Grid 12) := box11434_10_gram32_rightRows.map Grid.ofRows
private theorem box11434_10_gram32_right_eq : splitChild? row11434Orientation.signs box11434_10_gram32_run32 0 0 5 6 (91279248213464) true = box11434_10_gram32_right := by decide +kernel

private def box11434_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram32_left.bind (run row11434Orientation.signs 19 0x76b997b6b0a44031432076b997b6b4959372a0624031432076b942a6b5969765a26540314320))).map Grid.toRows)
private def box11434_10_gram33_run0 : Option (Grid 12) := box11434_10_gram33_run0Rows.map Grid.ofRows
private theorem box11434_10_gram33_run0_eq : (box11434_10_gram32_left.bind (run row11434Orientation.signs 19 0x76b997b6b0a44031432076b997b6b4959372a0624031432076b942a6b5969765a26540314320)) = box11434_10_gram33_run0 := by decide +kernel

private theorem box11434_10_gram33_run : box11434_10_gram32_left.bind (run row11434Orientation.signs 19 0x76b997b6b0a44031432076b997b6b4959372a0624031432076b942a6b5969765a26540314320) = box11434_10_gram33_run0 :=
  box11434_10_gram33_run0_eq

private def box11434_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram33_run0 0 0 5 9 (114538200680666) false).map Grid.toRows)
private def box11434_10_gram33_left : Option (Grid 12) := box11434_10_gram33_leftRows.map Grid.ofRows
private theorem box11434_10_gram33_left_eq : splitChild? row11434Orientation.signs box11434_10_gram33_run0 0 0 5 9 (114538200680666) false = box11434_10_gram33_left := by decide +kernel

private def box11434_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram33_run0 0 0 5 9 (114538200680666) true).map Grid.toRows)
private def box11434_10_gram33_right : Option (Grid 12) := box11434_10_gram33_rightRows.map Grid.ofRows
private theorem box11434_10_gram33_right_eq : splitChild? row11434Orientation.signs box11434_10_gram33_run0 0 0 5 9 (114538200680666) true = box11434_10_gram33_right := by decide +kernel

private def box11434_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram33_left.bind (run row11434Orientation.signs 32 0x4031402121304320321043b742a521a5b4957495b395a4755194a7519751b32121303210a1b8b195b18591755194915451832183b5713210a19897b6b195b18591755394519491545183218385929382a152b571324121304320321082bab2767495b195b1859175539451945183218393828152324140312130432076b997b69175539451949382324140312130432076b997b6b195917551948592913232414031b13021304320b082324140312130432082ba76b997b6b2764265324140312130432076b9b2a997b6b596829542953295a965))).map Grid.toRows)
private def box11434_10_gram34_run0 : Option (Grid 12) := box11434_10_gram34_run0Rows.map Grid.ofRows
private theorem box11434_10_gram34_run0_eq : (box11434_10_gram33_left.bind (run row11434Orientation.signs 32 0x4031402121304320321043b742a521a5b4957495b395a4755194a7519751b32121303210a1b8b195b18591755194915451832183b5713210a19897b6b195b18591755394519491545183218385929382a152b571324121304320321082bab2767495b195b1859175539451945183218393828152324140312130432076b997b69175539451949382324140312130432076b997b6b195917551948592913232414031b13021304320b082324140312130432082ba76b997b6b2764265324140312130432076b9b2a997b6b596829542953295a965)) = box11434_10_gram34_run0 := by decide +kernel

private def box11434_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram34_run0.bind (run row11434Orientation.signs 32 0x4031402121304320321043b742a521a5b4957495b395a4755194a7519751b32121303210a1b8b195b18591755194915451832183b5713210a19897b6b195b18591755394519491545183218385929382a152b571324121304320321082bab2767495b195b1859175539451945183218393828152324140312130432076b997b69175539451949382324140312130432076b997b6))).map Grid.toRows)
private def box11434_10_gram34_run32 : Option (Grid 12) := box11434_10_gram34_run32Rows.map Grid.ofRows
private theorem box11434_10_gram34_run32_eq : (box11434_10_gram34_run0.bind (run row11434Orientation.signs 32 0x4031402121304320321043b742a521a5b4957495b395a4755194a7519751b32121303210a1b8b195b18591755194915451832183b5713210a19897b6b195b18591755394519491545183218385929382a152b571324121304320321082bab2767495b195b1859175539451945183218393828152324140312130432076b997b69175539451949382324140312130432076b997b6)) = box11434_10_gram34_run32 := by decide +kernel

private def box11434_10_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram34_run32.bind (run row11434Orientation.signs 32 0x4031402121304320321043b742a521a5b4957495b395a4755194a7519751b32121303210a1b8b195b18591755194915451832183b5713210a19897b6b195b18591755394519491545183218385929382a152b571))).map Grid.toRows)
private def box11434_10_gram34_run64 : Option (Grid 12) := box11434_10_gram34_run64Rows.map Grid.ofRows
private theorem box11434_10_gram34_run64_eq : (box11434_10_gram34_run32.bind (run row11434Orientation.signs 32 0x4031402121304320321043b742a521a5b4957495b395a4755194a7519751b32121303210a1b8b195b18591755194915451832183b5713210a19897b6b195b18591755394519491545183218385929382a152b571)) = box11434_10_gram34_run64 := by decide +kernel

private def box11434_10_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram34_run64.bind (run row11434Orientation.signs 10 0x4031402121304320321043b742a521a5b4957495))).map Grid.toRows)
private def box11434_10_gram34_run96 : Option (Grid 12) := box11434_10_gram34_run96Rows.map Grid.ofRows
private theorem box11434_10_gram34_run96_eq : (box11434_10_gram34_run64.bind (run row11434Orientation.signs 10 0x4031402121304320321043b742a521a5b4957495)) = box11434_10_gram34_run96 := by decide +kernel

private theorem box11434_10_gram34_run : box11434_10_gram33_left.bind (run row11434Orientation.signs 106 0x4031402121304320321043b742a521a5b4957495b395a4755194a7519751b32121303210a1b8b195b18591755194915451832183b5713210a19897b6b195b18591755394519491545183218385929382a152b571324121304320321082bab2767495b195b1859175539451945183218393828152324140312130432076b997b69175539451949382324140312130432076b997b6b195917551948592913232414031b13021304320b082324140312130432082ba76b997b6b2764265324140312130432076b9b2a997b6b596829542953295a965) = box11434_10_gram34_run96 :=
  run_from_eq row11434Orientation.signs 32 74 0x4031402121304320321043b742a521a5b4957495b395a4755194a7519751b32121303210a1b8b195b18591755194915451832183b5713210a19897b6b195b18591755394519491545183218385929382a152b571324121304320321082bab2767495b195b1859175539451945183218393828152324140312130432076b997b69175539451949382324140312130432076b997b6b195917551948592913232414031b13021304320b082324140312130432082ba76b997b6b2764265324140312130432076b9b2a997b6b596829542953295a965 box11434_10_gram34_run0_eq (run_from_eq row11434Orientation.signs 32 42 0x4031402121304320321043b742a521a5b4957495b395a4755194a7519751b32121303210a1b8b195b18591755194915451832183b5713210a19897b6b195b18591755394519491545183218385929382a152b571324121304320321082bab2767495b195b1859175539451945183218393828152324140312130432076b997b69175539451949382324140312130432076b997b6 box11434_10_gram34_run32_eq (run_from_eq row11434Orientation.signs 32 10 0x4031402121304320321043b742a521a5b4957495b395a4755194a7519751b32121303210a1b8b195b18591755194915451832183b5713210a19897b6b195b18591755394519491545183218385929382a152b571 box11434_10_gram34_run64_eq (box11434_10_gram34_run96_eq)))

def box11434_10_gram34 : Tree 12 := .close 106 0x4031402121304320321043b742a521a5b4957495b395a4755194a7519751b32121303210a1b8b195b18591755194915451832183b5713210a19897b6b195b18591755394519491545183218385929382a152b571324121304320321082bab2767495b195b1859175539451945183218393828152324140312130432076b997b69175539451949382324140312130432076b997b6b195917551948592913232414031b13021304320b082324140312130432082ba76b997b6b2764265324140312130432076b9b2a997b6b596829542953295a965
private theorem box11434_10_gram34_checked : box11434_10_gram34.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box11434_10_gram34_run (by decide +kernel)

private def box11434_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram33_right.bind (run row11434Orientation.signs 13 0x932121303210219797b676959765915451838592539291728172))).map Grid.toRows)
private def box11434_10_gram35_run0 : Option (Grid 12) := box11434_10_gram35_run0Rows.map Grid.ofRows
private theorem box11434_10_gram35_run0_eq : (box11434_10_gram33_right.bind (run row11434Orientation.signs 13 0x932121303210219797b676959765915451838592539291728172)) = box11434_10_gram35_run0 := by decide +kernel

private theorem box11434_10_gram35_run : box11434_10_gram33_right.bind (run row11434Orientation.signs 13 0x932121303210219797b676959765915451838592539291728172) = box11434_10_gram35_run0 :=
  box11434_10_gram35_run0_eq

def box11434_10_gram35 : Tree 12 := .close 13 0x932121303210219797b676959765915451838592539291728172
private theorem box11434_10_gram35_checked : box11434_10_gram35.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram35_run (by decide +kernel)

def box11434_10_gram33 : Tree 12 := .split 19 0x76b997b6b0a44031432076b997b6b4959372a0624031432076b942a6b5969765a26540314320 5 9 (114538200680666) box11434_10_gram34 box11434_10_gram35
private theorem box11434_10_gram33_checked : box11434_10_gram33.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box11434_10_gram33_run box11434_10_gram33_left_eq box11434_10_gram33_right_eq box11434_10_gram34_checked box11434_10_gram35_checked

private def box11434_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram32_right.bind (run row11434Orientation.signs 4 0x96b797b676959765))).map Grid.toRows)
private def box11434_10_gram36_run0 : Option (Grid 12) := box11434_10_gram36_run0Rows.map Grid.ofRows
private theorem box11434_10_gram36_run0_eq : (box11434_10_gram32_right.bind (run row11434Orientation.signs 4 0x96b797b676959765)) = box11434_10_gram36_run0 := by decide +kernel

private theorem box11434_10_gram36_run : box11434_10_gram32_right.bind (run row11434Orientation.signs 4 0x96b797b676959765) = box11434_10_gram36_run0 :=
  box11434_10_gram36_run0_eq

def box11434_10_gram36 : Tree 12 := .close 4 0x96b797b676959765
private theorem box11434_10_gram36_checked : box11434_10_gram36.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram36_run (by decide +kernel)

def box11434_10_gram32 : Tree 12 := .split 37 0x42756072403143204031432074954275708387924031432082ba97b6b276749542754031432076b997b6749542754031432076b997b674954031432076b997b64275403176b97495b072 5 6 (91279248213464) box11434_10_gram33 box11434_10_gram36
private theorem box11434_10_gram32_checked : box11434_10_gram32.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box11434_10_gram32_run box11434_10_gram32_left_eq box11434_10_gram32_right_eq box11434_10_gram33_checked box11434_10_gram36_checked

private def box11434_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram31_right.bind (run row11434Orientation.signs 12 0x917597655194915451838592539295829172817287322130))).map Grid.toRows)
private def box11434_10_gram37_run0 : Option (Grid 12) := box11434_10_gram37_run0Rows.map Grid.ofRows
private theorem box11434_10_gram37_run0_eq : (box11434_10_gram31_right.bind (run row11434Orientation.signs 12 0x917597655194915451838592539295829172817287322130)) = box11434_10_gram37_run0 := by decide +kernel

private theorem box11434_10_gram37_run : box11434_10_gram31_right.bind (run row11434Orientation.signs 12 0x917597655194915451838592539295829172817287322130) = box11434_10_gram37_run0 :=
  box11434_10_gram37_run0_eq

def box11434_10_gram37 : Tree 12 := .close 12 0x917597655194915451838592539295829172817287322130
private theorem box11434_10_gram37_checked : box11434_10_gram37.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram37_run (by decide +kernel)

def box11434_10_gram31 : Tree 12 := .split 27 0x327082ba97b6b27682957083879295827032327082ba76b997b6b2767032327076b997b676b997b67083879276b982a686959765a265 5 9 (128975723643011) box11434_10_gram32 box11434_10_gram37
private theorem box11434_10_gram31_checked : box11434_10_gram31.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box11434_10_gram31_run box11434_10_gram31_left_eq box11434_10_gram31_right_eq box11434_10_gram32_checked box11434_10_gram37_checked

def box11434_10_gram29 : Tree 12 := .split 1 0x5392 5 6 (68988071763726) box11434_10_gram30 box11434_10_gram31
private theorem box11434_10_gram29_checked : box11434_10_gram29.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_10_gram29_run box11434_10_gram29_left_eq box11434_10_gram29_right_eq box11434_10_gram30_checked box11434_10_gram31_checked

def box11434_10_gram1 : Tree 12 := .split 2 0x82a6a265 5 9 (100100677718321) box11434_10_gram2 box11434_10_gram29
theorem box11434_10_gram1_checked : box11434_10_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_10_gram1_run box11434_10_gram1_left_eq box11434_10_gram1_right_eq box11434_10_gram2_checked box11434_10_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
