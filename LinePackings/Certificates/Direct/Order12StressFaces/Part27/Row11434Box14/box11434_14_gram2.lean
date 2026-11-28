module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box14.Bounds

/-! # Gram checks for row 11434 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11434_14_gram2_run : box11434_14_gram1_left.bind (run row11434Orientation.signs 0 0x0) = box11434_14_gram1_left :=
  run_from_zero row11434Orientation.signs 0 box11434_14_gram1_left

private def box11434_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram1_left 0 0 5 6 (70345198297967) false).map Grid.toRows)
private def box11434_14_gram2_left : Option (Grid 12) := box11434_14_gram2_leftRows.map Grid.ofRows
private theorem box11434_14_gram2_left_eq : splitChild? row11434Orientation.signs box11434_14_gram1_left 0 0 5 6 (70345198297967) false = box11434_14_gram2_left := by decide +kernel

private def box11434_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram1_left 0 0 5 6 (70345198297967) true).map Grid.toRows)
private def box11434_14_gram2_right : Option (Grid 12) := box11434_14_gram2_rightRows.map Grid.ofRows
private theorem box11434_14_gram2_right_eq : splitChild? row11434Orientation.signs box11434_14_gram1_left 0 0 5 6 (70345198297967) true = box11434_14_gram2_right := by decide +kernel

private def box11434_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram2_left.bind (run row11434Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box11434_14_gram3_run0 : Option (Grid 12) := box11434_14_gram3_run0Rows.map Grid.ofRows
private theorem box11434_14_gram3_run0_eq : (box11434_14_gram2_left.bind (run row11434Orientation.signs 2 0xa652a265)) = box11434_14_gram3_run0 := by decide +kernel

private theorem box11434_14_gram3_run : box11434_14_gram2_left.bind (run row11434Orientation.signs 2 0xa652a265) = box11434_14_gram3_run0 :=
  box11434_14_gram3_run0_eq

def box11434_14_gram3 : Tree 12 := .close 2 0xa652a265
private theorem box11434_14_gram3_checked : box11434_14_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_14_gram3_run (by decide +kernel)

private theorem box11434_14_gram4_run : box11434_14_gram2_right.bind (run row11434Orientation.signs 0 0x0) = box11434_14_gram2_right :=
  run_from_zero row11434Orientation.signs 0 box11434_14_gram2_right

private def box11434_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram2_right 0 0 5 9 (64123828137852) false).map Grid.toRows)
private def box11434_14_gram4_left : Option (Grid 12) := box11434_14_gram4_leftRows.map Grid.ofRows
private theorem box11434_14_gram4_left_eq : splitChild? row11434Orientation.signs box11434_14_gram2_right 0 0 5 9 (64123828137852) false = box11434_14_gram4_left := by decide +kernel

private def box11434_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram2_right 0 0 5 9 (64123828137852) true).map Grid.toRows)
private def box11434_14_gram4_right : Option (Grid 12) := box11434_14_gram4_rightRows.map Grid.ofRows
private theorem box11434_14_gram4_right_eq : splitChild? row11434Orientation.signs box11434_14_gram2_right 0 0 5 9 (64123828137852) true = box11434_14_gram4_right := by decide +kernel

private theorem box11434_14_gram5_run : box11434_14_gram4_left.bind (run row11434Orientation.signs 0 0x0) = box11434_14_gram4_left :=
  run_from_zero row11434Orientation.signs 0 box11434_14_gram4_left

private def box11434_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram4_left 0 0 5 6 (91128616317596) false).map Grid.toRows)
private def box11434_14_gram5_left : Option (Grid 12) := box11434_14_gram5_leftRows.map Grid.ofRows
private theorem box11434_14_gram5_left_eq : splitChild? row11434Orientation.signs box11434_14_gram4_left 0 0 5 6 (91128616317596) false = box11434_14_gram5_left := by decide +kernel

private def box11434_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram4_left 0 0 5 6 (91128616317596) true).map Grid.toRows)
private def box11434_14_gram5_right : Option (Grid 12) := box11434_14_gram5_rightRows.map Grid.ofRows
private theorem box11434_14_gram5_right_eq : splitChild? row11434Orientation.signs box11434_14_gram4_left 0 0 5 6 (91128616317596) true = box11434_14_gram5_right := by decide +kernel

private def box11434_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram5_left.bind (run row11434Orientation.signs 1 0xa265))).map Grid.toRows)
private def box11434_14_gram6_run0 : Option (Grid 12) := box11434_14_gram6_run0Rows.map Grid.ofRows
private theorem box11434_14_gram6_run0_eq : (box11434_14_gram5_left.bind (run row11434Orientation.signs 1 0xa265)) = box11434_14_gram6_run0 := by decide +kernel

private theorem box11434_14_gram6_run : box11434_14_gram5_left.bind (run row11434Orientation.signs 1 0xa265) = box11434_14_gram6_run0 :=
  box11434_14_gram6_run0_eq

private def box11434_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram6_run0 0 0 5 9 (46451095198281) false).map Grid.toRows)
private def box11434_14_gram6_left : Option (Grid 12) := box11434_14_gram6_leftRows.map Grid.ofRows
private theorem box11434_14_gram6_left_eq : splitChild? row11434Orientation.signs box11434_14_gram6_run0 0 0 5 9 (46451095198281) false = box11434_14_gram6_left := by decide +kernel

private def box11434_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram6_run0 0 0 5 9 (46451095198281) true).map Grid.toRows)
private def box11434_14_gram6_right : Option (Grid 12) := box11434_14_gram6_rightRows.map Grid.ofRows
private theorem box11434_14_gram6_right_eq : splitChild? row11434Orientation.signs box11434_14_gram6_run0 0 0 5 9 (46451095198281) true = box11434_14_gram6_right := by decide +kernel

private def box11434_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram6_left.bind (run row11434Orientation.signs 4 0x403143717495a952))).map Grid.toRows)
private def box11434_14_gram7_run0 : Option (Grid 12) := box11434_14_gram7_run0Rows.map Grid.ofRows
private theorem box11434_14_gram7_run0_eq : (box11434_14_gram6_left.bind (run row11434Orientation.signs 4 0x403143717495a952)) = box11434_14_gram7_run0 := by decide +kernel

private theorem box11434_14_gram7_run : box11434_14_gram6_left.bind (run row11434Orientation.signs 4 0x403143717495a952) = box11434_14_gram7_run0 :=
  box11434_14_gram7_run0_eq

private def box11434_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram7_run0 0 0 5 6 (80736907307781) false).map Grid.toRows)
private def box11434_14_gram7_left : Option (Grid 12) := box11434_14_gram7_leftRows.map Grid.ofRows
private theorem box11434_14_gram7_left_eq : splitChild? row11434Orientation.signs box11434_14_gram7_run0 0 0 5 6 (80736907307781) false = box11434_14_gram7_left := by decide +kernel

private def box11434_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram7_run0 0 0 5 6 (80736907307781) true).map Grid.toRows)
private def box11434_14_gram7_right : Option (Grid 12) := box11434_14_gram7_rightRows.map Grid.ofRows
private theorem box11434_14_gram7_right_eq : splitChild? row11434Orientation.signs box11434_14_gram7_run0 0 0 5 6 (80736907307781) true = box11434_14_gram7_right := by decide +kernel

private def box11434_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram7_left.bind (run row11434Orientation.signs 32 0x3182813282312130321021baa1b8a198b194a1b291728172a1522130321082ba21b851b77295b194b8929172817282ba97b5b495b29592a6ba96b596a965a265))).map Grid.toRows)
private def box11434_14_gram8_run0 : Option (Grid 12) := box11434_14_gram8_run0Rows.map Grid.ofRows
private theorem box11434_14_gram8_run0_eq : (box11434_14_gram7_left.bind (run row11434Orientation.signs 32 0x3182813282312130321021baa1b8a198b194a1b291728172a1522130321082ba21b851b77295b194b8929172817282ba97b5b495b29592a6ba96b596a965a265)) = box11434_14_gram8_run0 := by decide +kernel

private theorem box11434_14_gram8_run : box11434_14_gram7_left.bind (run row11434Orientation.signs 32 0x3182813282312130321021baa1b8a198b194a1b291728172a1522130321082ba21b851b77295b194b8929172817282ba97b5b495b29592a6ba96b596a965a265) = box11434_14_gram8_run0 :=
  box11434_14_gram8_run0_eq

def box11434_14_gram8 : Tree 12 := .close 32 0x3182813282312130321021baa1b8a198b194a1b291728172a1522130321082ba21b851b77295b194b8929172817282ba97b5b495b29592a6ba96b596a965a265
private theorem box11434_14_gram8_checked : box11434_14_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box11434_14_gram8_run (by decide +kernel)

private def box11434_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram7_right.bind (run row11434Orientation.signs 29 0x31828132823121303210218321303210218381723241213043207295879232414031432082ba97b5b295426592a642a6ba96b596a965a465a265))).map Grid.toRows)
private def box11434_14_gram9_run0 : Option (Grid 12) := box11434_14_gram9_run0Rows.map Grid.ofRows
private theorem box11434_14_gram9_run0_eq : (box11434_14_gram7_right.bind (run row11434Orientation.signs 29 0x31828132823121303210218321303210218381723241213043207295879232414031432082ba97b5b295426592a642a6ba96b596a965a465a265)) = box11434_14_gram9_run0 := by decide +kernel

private theorem box11434_14_gram9_run : box11434_14_gram7_right.bind (run row11434Orientation.signs 29 0x31828132823121303210218321303210218381723241213043207295879232414031432082ba97b5b295426592a642a6ba96b596a965a465a265) = box11434_14_gram9_run0 :=
  box11434_14_gram9_run0_eq

def box11434_14_gram9 : Tree 12 := .close 29 0x31828132823121303210218321303210218381723241213043207295879232414031432082ba97b5b295426592a642a6ba96b596a965a465a265
private theorem box11434_14_gram9_checked : box11434_14_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram9_run (by decide +kernel)

def box11434_14_gram7 : Tree 12 := .split 4 0x403143717495a952 5 6 (80736907307781) box11434_14_gram8 box11434_14_gram9
private theorem box11434_14_gram7_checked : box11434_14_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram7_run box11434_14_gram7_left_eq box11434_14_gram7_right_eq box11434_14_gram8_checked box11434_14_gram9_checked

private def box11434_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram6_right.bind (run row11434Orientation.signs 6 0x4031a952437142a674956495))).map Grid.toRows)
private def box11434_14_gram10_run0 : Option (Grid 12) := box11434_14_gram10_run0Rows.map Grid.ofRows
private theorem box11434_14_gram10_run0_eq : (box11434_14_gram6_right.bind (run row11434Orientation.signs 6 0x4031a952437142a674956495)) = box11434_14_gram10_run0 := by decide +kernel

private theorem box11434_14_gram10_run : box11434_14_gram6_right.bind (run row11434Orientation.signs 6 0x4031a952437142a674956495) = box11434_14_gram10_run0 :=
  box11434_14_gram10_run0_eq

private def box11434_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram10_run0 0 0 5 6 (80736907307781) false).map Grid.toRows)
private def box11434_14_gram10_left : Option (Grid 12) := box11434_14_gram10_leftRows.map Grid.ofRows
private theorem box11434_14_gram10_left_eq : splitChild? row11434Orientation.signs box11434_14_gram10_run0 0 0 5 6 (80736907307781) false = box11434_14_gram10_left := by decide +kernel

private def box11434_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram10_run0 0 0 5 6 (80736907307781) true).map Grid.toRows)
private def box11434_14_gram10_right : Option (Grid 12) := box11434_14_gram10_rightRows.map Grid.ofRows
private theorem box11434_14_gram10_right_eq : splitChild? row11434Orientation.signs box11434_14_gram10_run0 0 0 5 6 (80736907307781) true = box11434_14_gram10_right := by decide +kernel

private def box11434_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram10_left.bind (run row11434Orientation.signs 32 0x31828132823121303210218332412130432032102183817232414031213043207295879232414031432082ba97b5b2954295426592a642a6ba96b5966495a965))).map Grid.toRows)
private def box11434_14_gram11_run0 : Option (Grid 12) := box11434_14_gram11_run0Rows.map Grid.ofRows
private theorem box11434_14_gram11_run0_eq : (box11434_14_gram10_left.bind (run row11434Orientation.signs 32 0x31828132823121303210218332412130432032102183817232414031213043207295879232414031432082ba97b5b2954295426592a642a6ba96b5966495a965)) = box11434_14_gram11_run0 := by decide +kernel

private theorem box11434_14_gram11_run : box11434_14_gram10_left.bind (run row11434Orientation.signs 32 0x31828132823121303210218332412130432032102183817232414031213043207295879232414031432082ba97b5b2954295426592a642a6ba96b5966495a965) = box11434_14_gram11_run0 :=
  box11434_14_gram11_run0_eq

def box11434_14_gram11 : Tree 12 := .close 32 0x31828132823121303210218332412130432032102183817232414031213043207295879232414031432082ba97b5b2954295426592a642a6ba96b5966495a965
private theorem box11434_14_gram11_checked : box11434_14_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box11434_14_gram11_run (by decide +kernel)

private def box11434_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram10_right.bind (run row11434Orientation.signs 32 0x31828132823121303210218321303210218381723241213043208792324140312130432082bab295429532414031432092a6ba96b5964295a965a26592654265))).map Grid.toRows)
private def box11434_14_gram12_run0 : Option (Grid 12) := box11434_14_gram12_run0Rows.map Grid.ofRows
private theorem box11434_14_gram12_run0_eq : (box11434_14_gram10_right.bind (run row11434Orientation.signs 32 0x31828132823121303210218321303210218381723241213043208792324140312130432082bab295429532414031432092a6ba96b5964295a965a26592654265)) = box11434_14_gram12_run0 := by decide +kernel

private theorem box11434_14_gram12_run : box11434_14_gram10_right.bind (run row11434Orientation.signs 32 0x31828132823121303210218321303210218381723241213043208792324140312130432082bab295429532414031432092a6ba96b5964295a965a26592654265) = box11434_14_gram12_run0 :=
  box11434_14_gram12_run0_eq

def box11434_14_gram12 : Tree 12 := .close 32 0x31828132823121303210218321303210218381723241213043208792324140312130432082bab295429532414031432092a6ba96b5964295a965a26592654265
private theorem box11434_14_gram12_checked : box11434_14_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram12_run (by decide +kernel)

def box11434_14_gram10 : Tree 12 := .split 6 0x4031a952437142a674956495 5 6 (80736907307781) box11434_14_gram11 box11434_14_gram12
private theorem box11434_14_gram10_checked : box11434_14_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box11434_14_gram10_run box11434_14_gram10_left_eq box11434_14_gram10_right_eq box11434_14_gram11_checked box11434_14_gram12_checked

def box11434_14_gram6 : Tree 12 := .split 1 0xa265 5 9 (46451095198281) box11434_14_gram7 box11434_14_gram10
private theorem box11434_14_gram6_checked : box11434_14_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram6_run box11434_14_gram6_left_eq box11434_14_gram6_right_eq box11434_14_gram7_checked box11434_14_gram10_checked

private def box11434_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram5_right.bind (run row11434Orientation.signs 6 0x40318592437182bab2767465))).map Grid.toRows)
private def box11434_14_gram13_run0 : Option (Grid 12) := box11434_14_gram13_run0Rows.map Grid.ofRows
private theorem box11434_14_gram13_run0_eq : (box11434_14_gram5_right.bind (run row11434Orientation.signs 6 0x40318592437182bab2767465)) = box11434_14_gram13_run0 := by decide +kernel

private theorem box11434_14_gram13_run : box11434_14_gram5_right.bind (run row11434Orientation.signs 6 0x40318592437182bab2767465) = box11434_14_gram13_run0 :=
  box11434_14_gram13_run0_eq

private def box11434_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram13_run0 0 0 5 9 (46451095198281) false).map Grid.toRows)
private def box11434_14_gram13_left : Option (Grid 12) := box11434_14_gram13_leftRows.map Grid.ofRows
private theorem box11434_14_gram13_left_eq : splitChild? row11434Orientation.signs box11434_14_gram13_run0 0 0 5 9 (46451095198281) false = box11434_14_gram13_left := by decide +kernel

private def box11434_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram13_run0 0 0 5 9 (46451095198281) true).map Grid.toRows)
private def box11434_14_gram13_right : Option (Grid 12) := box11434_14_gram13_rightRows.map Grid.ofRows
private theorem box11434_14_gram13_right_eq : splitChild? row11434Orientation.signs box11434_14_gram13_run0 0 0 5 9 (46451095198281) true = box11434_14_gram13_right := by decide +kernel

private theorem box11434_14_gram14_run : box11434_14_gram13_left.bind (run row11434Orientation.signs 0 0x0) = box11434_14_gram13_left :=
  run_from_zero row11434Orientation.signs 0 box11434_14_gram13_left

private def box11434_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram13_left 0 0 5 6 (101520325327410) false).map Grid.toRows)
private def box11434_14_gram14_left : Option (Grid 12) := box11434_14_gram14_leftRows.map Grid.ofRows
private theorem box11434_14_gram14_left_eq : splitChild? row11434Orientation.signs box11434_14_gram13_left 0 0 5 6 (101520325327410) false = box11434_14_gram14_left := by decide +kernel

private def box11434_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram13_left 0 0 5 6 (101520325327410) true).map Grid.toRows)
private def box11434_14_gram14_right : Option (Grid 12) := box11434_14_gram14_rightRows.map Grid.ofRows
private theorem box11434_14_gram14_right_eq : splitChild? row11434Orientation.signs box11434_14_gram13_left 0 0 5 6 (101520325327410) true = box11434_14_gram14_right := by decide +kernel

private def box11434_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram14_left.bind (run row11434Orientation.signs 24 0x718287328132823121303210218381723241213072958792324182ba97b5b295426592a642a6ba96b596a965a465a265))).map Grid.toRows)
private def box11434_14_gram15_run0 : Option (Grid 12) := box11434_14_gram15_run0Rows.map Grid.ofRows
private theorem box11434_14_gram15_run0_eq : (box11434_14_gram14_left.bind (run row11434Orientation.signs 24 0x718287328132823121303210218381723241213072958792324182ba97b5b295426592a642a6ba96b596a965a465a265)) = box11434_14_gram15_run0 := by decide +kernel

private theorem box11434_14_gram15_run : box11434_14_gram14_left.bind (run row11434Orientation.signs 24 0x718287328132823121303210218381723241213072958792324182ba97b5b295426592a642a6ba96b596a965a465a265) = box11434_14_gram15_run0 :=
  box11434_14_gram15_run0_eq

def box11434_14_gram15 : Tree 12 := .close 24 0x718287328132823121303210218381723241213072958792324182ba97b5b295426592a642a6ba96b596a965a465a265
private theorem box11434_14_gram15_checked : box11434_14_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box11434_14_gram15_run (by decide +kernel)

private def box11434_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram14_right.bind (run row11434Orientation.signs 32 0x932121309120321090a821955194a06221509120512090a8608550829172a06285ba82ba90b8ba9697b58695b295b08560855082b072a95285ba82ba86a992a6ba96b596a965a2655062))).map Grid.toRows)
private def box11434_14_gram16_run0 : Option (Grid 12) := box11434_14_gram16_run0Rows.map Grid.ofRows
private theorem box11434_14_gram16_run0_eq : (box11434_14_gram14_right.bind (run row11434Orientation.signs 32 0x932121309120321090a821955194a06221509120512090a8608550829172a06285ba82ba90b8ba9697b58695b295b08560855082b072a95285ba82ba86a992a6ba96b596a965a2655062)) = box11434_14_gram16_run0 := by decide +kernel

private def box11434_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram16_run0.bind (run row11434Orientation.signs 5 0x932121309120321090a8))).map Grid.toRows)
private def box11434_14_gram16_run32 : Option (Grid 12) := box11434_14_gram16_run32Rows.map Grid.ofRows
private theorem box11434_14_gram16_run32_eq : (box11434_14_gram16_run0.bind (run row11434Orientation.signs 5 0x932121309120321090a8)) = box11434_14_gram16_run32 := by decide +kernel

private theorem box11434_14_gram16_run : box11434_14_gram14_right.bind (run row11434Orientation.signs 37 0x932121309120321090a821955194a06221509120512090a8608550829172a06285ba82ba90b8ba9697b58695b295b08560855082b072a95285ba82ba86a992a6ba96b596a965a2655062) = box11434_14_gram16_run32 :=
  run_from_eq row11434Orientation.signs 32 5 0x932121309120321090a821955194a06221509120512090a8608550829172a06285ba82ba90b8ba9697b58695b295b08560855082b072a95285ba82ba86a992a6ba96b596a965a2655062 box11434_14_gram16_run0_eq (box11434_14_gram16_run32_eq)

def box11434_14_gram16 : Tree 12 := .close 37 0x932121309120321090a821955194a06221509120512090a8608550829172a06285ba82ba90b8ba9697b58695b295b08560855082b072a95285ba82ba86a992a6ba96b596a965a2655062
private theorem box11434_14_gram16_checked : box11434_14_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram16_run (by decide +kernel)

def box11434_14_gram14 : Tree 12 := .split 0 0x0 5 6 (101520325327410) box11434_14_gram15 box11434_14_gram16
private theorem box11434_14_gram14_checked : box11434_14_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram14_run box11434_14_gram14_left_eq box11434_14_gram14_right_eq box11434_14_gram15_checked box11434_14_gram16_checked

private theorem box11434_14_gram17_run : box11434_14_gram13_right.bind (run row11434Orientation.signs 0 0x0) = box11434_14_gram13_right :=
  run_from_zero row11434Orientation.signs 0 box11434_14_gram13_right

private def box11434_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram13_right 0 0 5 6 (101520325327410) false).map Grid.toRows)
private def box11434_14_gram17_left : Option (Grid 12) := box11434_14_gram17_leftRows.map Grid.ofRows
private theorem box11434_14_gram17_left_eq : splitChild? row11434Orientation.signs box11434_14_gram13_right 0 0 5 6 (101520325327410) false = box11434_14_gram17_left := by decide +kernel

private def box11434_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram13_right 0 0 5 6 (101520325327410) true).map Grid.toRows)
private def box11434_14_gram17_right : Option (Grid 12) := box11434_14_gram17_rightRows.map Grid.ofRows
private theorem box11434_14_gram17_right_eq : splitChild? row11434Orientation.signs box11434_14_gram13_right 0 0 5 6 (101520325327410) true = box11434_14_gram17_right := by decide +kernel

private def box11434_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram17_left.bind (run row11434Orientation.signs 29 0x8231213032102183817232412130432082bab27676958792324140312130432097b5429532414031432092a642a6ba96b5966495a965a465a265))).map Grid.toRows)
private def box11434_14_gram18_run0 : Option (Grid 12) := box11434_14_gram18_run0Rows.map Grid.ofRows
private theorem box11434_14_gram18_run0_eq : (box11434_14_gram17_left.bind (run row11434Orientation.signs 29 0x8231213032102183817232412130432082bab27676958792324140312130432097b5429532414031432092a642a6ba96b5966495a965a465a265)) = box11434_14_gram18_run0 := by decide +kernel

private theorem box11434_14_gram18_run : box11434_14_gram17_left.bind (run row11434Orientation.signs 29 0x8231213032102183817232412130432082bab27676958792324140312130432097b5429532414031432092a642a6ba96b5966495a965a465a265) = box11434_14_gram18_run0 :=
  box11434_14_gram18_run0_eq

def box11434_14_gram18 : Tree 12 := .close 29 0x8231213032102183817232412130432082bab27676958792324140312130432097b5429532414031432092a642a6ba96b5966495a965a465a265
private theorem box11434_14_gram18_checked : box11434_14_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box11434_14_gram18_run (by decide +kernel)

private def box11434_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram17_right.bind (run row11434Orientation.signs 17 0x82312130321021838172213032102187879282ba92a6ba96b276a9659765a2657654))).map Grid.toRows)
private def box11434_14_gram19_run0 : Option (Grid 12) := box11434_14_gram19_run0Rows.map Grid.ofRows
private theorem box11434_14_gram19_run0_eq : (box11434_14_gram17_right.bind (run row11434Orientation.signs 17 0x82312130321021838172213032102187879282ba92a6ba96b276a9659765a2657654)) = box11434_14_gram19_run0 := by decide +kernel

private theorem box11434_14_gram19_run : box11434_14_gram17_right.bind (run row11434Orientation.signs 17 0x82312130321021838172213032102187879282ba92a6ba96b276a9659765a2657654) = box11434_14_gram19_run0 :=
  box11434_14_gram19_run0_eq

def box11434_14_gram19 : Tree 12 := .close 17 0x82312130321021838172213032102187879282ba92a6ba96b276a9659765a2657654
private theorem box11434_14_gram19_checked : box11434_14_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram19_run (by decide +kernel)

def box11434_14_gram17 : Tree 12 := .split 0 0x0 5 6 (101520325327410) box11434_14_gram18 box11434_14_gram19
private theorem box11434_14_gram17_checked : box11434_14_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box11434_14_gram17_run box11434_14_gram17_left_eq box11434_14_gram17_right_eq box11434_14_gram18_checked box11434_14_gram19_checked

def box11434_14_gram13 : Tree 12 := .split 6 0x40318592437182bab2767465 5 9 (46451095198281) box11434_14_gram14 box11434_14_gram17
private theorem box11434_14_gram13_checked : box11434_14_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box11434_14_gram13_run box11434_14_gram13_left_eq box11434_14_gram13_right_eq box11434_14_gram14_checked box11434_14_gram17_checked

def box11434_14_gram5 : Tree 12 := .split 0 0x0 5 6 (91128616317596) box11434_14_gram6 box11434_14_gram13
private theorem box11434_14_gram5_checked : box11434_14_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram5_run box11434_14_gram5_left_eq box11434_14_gram5_right_eq box11434_14_gram6_checked box11434_14_gram13_checked

private theorem box11434_14_gram20_run : box11434_14_gram4_right.bind (run row11434Orientation.signs 0 0x0) = box11434_14_gram4_right :=
  run_from_zero row11434Orientation.signs 0 box11434_14_gram4_right

private def box11434_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram4_right 0 0 5 6 (91128616317596) false).map Grid.toRows)
private def box11434_14_gram20_left : Option (Grid 12) := box11434_14_gram20_leftRows.map Grid.ofRows
private theorem box11434_14_gram20_left_eq : splitChild? row11434Orientation.signs box11434_14_gram4_right 0 0 5 6 (91128616317596) false = box11434_14_gram20_left := by decide +kernel

private def box11434_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram4_right 0 0 5 6 (91128616317596) true).map Grid.toRows)
private def box11434_14_gram20_right : Option (Grid 12) := box11434_14_gram20_rightRows.map Grid.ofRows
private theorem box11434_14_gram20_right_eq : splitChild? row11434Orientation.signs box11434_14_gram4_right 0 0 5 6 (91128616317596) true = box11434_14_gram20_right := by decide +kernel

private def box11434_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram20_left.bind (run row11434Orientation.signs 5 0x4031437142a67465a265))).map Grid.toRows)
private def box11434_14_gram21_run0 : Option (Grid 12) := box11434_14_gram21_run0Rows.map Grid.ofRows
private theorem box11434_14_gram21_run0_eq : (box11434_14_gram20_left.bind (run row11434Orientation.signs 5 0x4031437142a67465a265)) = box11434_14_gram21_run0 := by decide +kernel

private theorem box11434_14_gram21_run : box11434_14_gram20_left.bind (run row11434Orientation.signs 5 0x4031437142a67465a265) = box11434_14_gram21_run0 :=
  box11434_14_gram21_run0_eq

private def box11434_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram21_run0 0 0 5 9 (81796561077423) false).map Grid.toRows)
private def box11434_14_gram21_left : Option (Grid 12) := box11434_14_gram21_leftRows.map Grid.ofRows
private theorem box11434_14_gram21_left_eq : splitChild? row11434Orientation.signs box11434_14_gram21_run0 0 0 5 9 (81796561077423) false = box11434_14_gram21_left := by decide +kernel

private def box11434_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram21_run0 0 0 5 9 (81796561077423) true).map Grid.toRows)
private def box11434_14_gram21_right : Option (Grid 12) := box11434_14_gram21_rightRows.map Grid.ofRows
private theorem box11434_14_gram21_right_eq : splitChild? row11434Orientation.signs box11434_14_gram21_run0 0 0 5 9 (81796561077423) true = box11434_14_gram21_right := by decide +kernel

private def box11434_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram21_left.bind (run row11434Orientation.signs 32 0x324140312130432082bab2767695973232414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320429540312130432042a66495829532959265))).map Grid.toRows)
private def box11434_14_gram22_run0 : Option (Grid 12) := box11434_14_gram22_run0Rows.map Grid.ofRows
private theorem box11434_14_gram22_run0_eq : (box11434_14_gram21_left.bind (run row11434Orientation.signs 32 0x324140312130432082bab2767695973232414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320429540312130432042a66495829532959265)) = box11434_14_gram22_run0 := by decide +kernel

private def box11434_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram22_run0.bind (run row11434Orientation.signs 8 0x324140312130432082bab27676959732))).map Grid.toRows)
private def box11434_14_gram22_run32 : Option (Grid 12) := box11434_14_gram22_run32Rows.map Grid.ofRows
private theorem box11434_14_gram22_run32_eq : (box11434_14_gram22_run0.bind (run row11434Orientation.signs 8 0x324140312130432082bab27676959732)) = box11434_14_gram22_run32 := by decide +kernel

private theorem box11434_14_gram22_run : box11434_14_gram21_left.bind (run row11434Orientation.signs 40 0x324140312130432082bab2767695973232414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320429540312130432042a66495829532959265) = box11434_14_gram22_run32 :=
  run_from_eq row11434Orientation.signs 32 8 0x324140312130432082bab2767695973232414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320429540312130432042a66495829532959265 box11434_14_gram22_run0_eq (box11434_14_gram22_run32_eq)

private def box11434_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram22_run32 0 0 5 6 (80736907307781) false).map Grid.toRows)
private def box11434_14_gram22_left : Option (Grid 12) := box11434_14_gram22_leftRows.map Grid.ofRows
private theorem box11434_14_gram22_left_eq : splitChild? row11434Orientation.signs box11434_14_gram22_run32 0 0 5 6 (80736907307781) false = box11434_14_gram22_left := by decide +kernel

private def box11434_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram22_run32 0 0 5 6 (80736907307781) true).map Grid.toRows)
private def box11434_14_gram22_right : Option (Grid 12) := box11434_14_gram22_rightRows.map Grid.ofRows
private theorem box11434_14_gram22_right_eq : splitChild? row11434Orientation.signs box11434_14_gram22_run32 0 0 5 6 (80736907307781) true = box11434_14_gram22_right := by decide +kernel

private def box11434_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram22_left.bind (run row11434Orientation.signs 28 0x318281323241823121304320321021833241403121304320321082bab2654265218381728732324182baba96b59664954295a965a2659265))).map Grid.toRows)
private def box11434_14_gram23_run0 : Option (Grid 12) := box11434_14_gram23_run0Rows.map Grid.ofRows
private theorem box11434_14_gram23_run0_eq : (box11434_14_gram22_left.bind (run row11434Orientation.signs 28 0x318281323241823121304320321021833241403121304320321082bab2654265218381728732324182baba96b59664954295a965a2659265)) = box11434_14_gram23_run0 := by decide +kernel

private theorem box11434_14_gram23_run : box11434_14_gram22_left.bind (run row11434Orientation.signs 28 0x318281323241823121304320321021833241403121304320321082bab2654265218381728732324182baba96b59664954295a965a2659265) = box11434_14_gram23_run0 :=
  box11434_14_gram23_run0_eq

def box11434_14_gram23 : Tree 12 := .close 28 0x318281323241823121304320321021833241403121304320321082bab2654265218381728732324182baba96b59664954295a965a2659265
private theorem box11434_14_gram23_checked : box11434_14_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box11434_14_gram23_run (by decide +kernel)

private def box11434_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram22_right.bind (run row11434Orientation.signs 32 0x42a1a421213042103210a298a19892a621839143a9829382a1529132813232418231403121304320321082bab2767695a4654265519421839382817297328732913232418231403121402130432082ba92a6ba96b276769564954295a965a26592658792938281729732324140314021214021304320))).map Grid.toRows)
private def box11434_14_gram24_run0 : Option (Grid 12) := box11434_14_gram24_run0Rows.map Grid.ofRows
private theorem box11434_14_gram24_run0_eq : (box11434_14_gram22_right.bind (run row11434Orientation.signs 32 0x42a1a421213042103210a298a19892a621839143a9829382a1529132813232418231403121304320321082bab2767695a4654265519421839382817297328732913232418231403121402130432082ba92a6ba96b276769564954295a965a26592658792938281729732324140314021214021304320)) = box11434_14_gram24_run0 := by decide +kernel

private def box11434_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram24_run0.bind (run row11434Orientation.signs 27 0x42a1a421213042103210a298a19892a621839143a9829382a1529132813232418231403121304320321082bab2767695a46542655194))).map Grid.toRows)
private def box11434_14_gram24_run32 : Option (Grid 12) := box11434_14_gram24_run32Rows.map Grid.ofRows
private theorem box11434_14_gram24_run32_eq : (box11434_14_gram24_run0.bind (run row11434Orientation.signs 27 0x42a1a421213042103210a298a19892a621839143a9829382a1529132813232418231403121304320321082bab2767695a46542655194)) = box11434_14_gram24_run32 := by decide +kernel

private theorem box11434_14_gram24_run : box11434_14_gram22_right.bind (run row11434Orientation.signs 59 0x42a1a421213042103210a298a19892a621839143a9829382a1529132813232418231403121304320321082bab2767695a4654265519421839382817297328732913232418231403121402130432082ba92a6ba96b276769564954295a965a26592658792938281729732324140314021214021304320) = box11434_14_gram24_run32 :=
  run_from_eq row11434Orientation.signs 32 27 0x42a1a421213042103210a298a19892a621839143a9829382a1529132813232418231403121304320321082bab2767695a4654265519421839382817297328732913232418231403121402130432082ba92a6ba96b276769564954295a965a26592658792938281729732324140314021214021304320 box11434_14_gram24_run0_eq (box11434_14_gram24_run32_eq)

def box11434_14_gram24 : Tree 12 := .close 59 0x42a1a421213042103210a298a19892a621839143a9829382a1529132813232418231403121304320321082bab2767695a4654265519421839382817297328732913232418231403121402130432082ba92a6ba96b276769564954295a965a26592658792938281729732324140314021214021304320
private theorem box11434_14_gram24_checked : box11434_14_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram24_run (by decide +kernel)

def box11434_14_gram22 : Tree 12 := .split 40 0x324140312130432082bab2767695973232414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320429540312130432042a66495829532959265 5 6 (80736907307781) box11434_14_gram23 box11434_14_gram24
private theorem box11434_14_gram22_checked : box11434_14_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram22_run box11434_14_gram22_left_eq box11434_14_gram22_right_eq box11434_14_gram23_checked box11434_14_gram24_checked

private def box11434_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram21_right.bind (run row11434Orientation.signs 2 0x21303295))).map Grid.toRows)
private def box11434_14_gram25_run0 : Option (Grid 12) := box11434_14_gram25_run0Rows.map Grid.ofRows
private theorem box11434_14_gram25_run0_eq : (box11434_14_gram21_right.bind (run row11434Orientation.signs 2 0x21303295)) = box11434_14_gram25_run0 := by decide +kernel

private theorem box11434_14_gram25_run : box11434_14_gram21_right.bind (run row11434Orientation.signs 2 0x21303295) = box11434_14_gram25_run0 :=
  box11434_14_gram25_run0_eq

private def box11434_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram25_run0 0 0 5 6 (80736907307781) false).map Grid.toRows)
private def box11434_14_gram25_left : Option (Grid 12) := box11434_14_gram25_leftRows.map Grid.ofRows
private theorem box11434_14_gram25_left_eq : splitChild? row11434Orientation.signs box11434_14_gram25_run0 0 0 5 6 (80736907307781) false = box11434_14_gram25_left := by decide +kernel

private def box11434_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram25_run0 0 0 5 6 (80736907307781) true).map Grid.toRows)
private def box11434_14_gram25_right : Option (Grid 12) := box11434_14_gram25_rightRows.map Grid.ofRows
private theorem box11434_14_gram25_right_eq : splitChild? row11434Orientation.signs box11434_14_gram25_run0 0 0 5 6 (80736907307781) true = box11434_14_gram25_right := by decide +kernel

private def box11434_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram25_left.bind (run row11434Orientation.signs 32 0x51b7b195918571855194915471835183875385a2859253929382873285329132813232418231213043203210539421839382324182314031213043203210218381728732324140312130432082bab276324140312130432076b997b54265324140314320ba96b59664954295a9659765a2659265))).map Grid.toRows)
private def box11434_14_gram26_run0 : Option (Grid 12) := box11434_14_gram26_run0Rows.map Grid.ofRows
private theorem box11434_14_gram26_run0_eq : (box11434_14_gram25_left.bind (run row11434Orientation.signs 32 0x51b7b195918571855194915471835183875385a2859253929382873285329132813232418231213043203210539421839382324182314031213043203210218381728732324140312130432082bab276324140312130432076b997b54265324140314320ba96b59664954295a9659765a2659265)) = box11434_14_gram26_run0 := by decide +kernel

private def box11434_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram26_run0.bind (run row11434Orientation.signs 26 0x51b7b195918571855194915471835183875385a28592539293828732853291328132324182312130432032105394218393823241))).map Grid.toRows)
private def box11434_14_gram26_run32 : Option (Grid 12) := box11434_14_gram26_run32Rows.map Grid.ofRows
private theorem box11434_14_gram26_run32_eq : (box11434_14_gram26_run0.bind (run row11434Orientation.signs 26 0x51b7b195918571855194915471835183875385a28592539293828732853291328132324182312130432032105394218393823241)) = box11434_14_gram26_run32 := by decide +kernel

private theorem box11434_14_gram26_run : box11434_14_gram25_left.bind (run row11434Orientation.signs 58 0x51b7b195918571855194915471835183875385a2859253929382873285329132813232418231213043203210539421839382324182314031213043203210218381728732324140312130432082bab276324140312130432076b997b54265324140314320ba96b59664954295a9659765a2659265) = box11434_14_gram26_run32 :=
  run_from_eq row11434Orientation.signs 32 26 0x51b7b195918571855194915471835183875385a2859253929382873285329132813232418231213043203210539421839382324182314031213043203210218381728732324140312130432082bab276324140312130432076b997b54265324140314320ba96b59664954295a9659765a2659265 box11434_14_gram26_run0_eq (box11434_14_gram26_run32_eq)

def box11434_14_gram26 : Tree 12 := .close 58 0x51b7b195918571855194915471835183875385a2859253929382873285329132813232418231213043203210539421839382324182314031213043203210218381728732324140312130432082bab276324140312130432076b997b54265324140314320ba96b59664954295a9659765a2659265
private theorem box11434_14_gram26_checked : box11434_14_gram26.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box11434_14_gram26_run (by decide +kernel)

private def box11434_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram25_right.bind (run row11434Orientation.signs 32 0xa852853282312130321082ba5394218385a2ba829382823121304320321082bab27621833241403121304320321082ba76b997b6b2762183324140312130432082ba76b997b6b276324140312130432076b997b68172324140312130432082ba76b997b6b27642658792859232414031432082ba76b942a6b27664959765a465a265))).map Grid.toRows)
private def box11434_14_gram27_run0 : Option (Grid 12) := box11434_14_gram27_run0Rows.map Grid.ofRows
private theorem box11434_14_gram27_run0_eq : (box11434_14_gram25_right.bind (run row11434Orientation.signs 32 0xa852853282312130321082ba5394218385a2ba829382823121304320321082bab27621833241403121304320321082ba76b997b6b2762183324140312130432082ba76b997b6b276324140312130432076b997b68172324140312130432082ba76b997b6b27642658792859232414031432082ba76b942a6b27664959765a465a265)) = box11434_14_gram27_run0 := by decide +kernel

private def box11434_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram27_run0.bind (run row11434Orientation.signs 32 0xa852853282312130321082ba5394218385a2ba829382823121304320321082bab27621833241403121304320321082ba76b997b6b2762183324140312130432082ba))).map Grid.toRows)
private def box11434_14_gram27_run32 : Option (Grid 12) := box11434_14_gram27_run32Rows.map Grid.ofRows
private theorem box11434_14_gram27_run32_eq : (box11434_14_gram27_run0.bind (run row11434Orientation.signs 32 0xa852853282312130321082ba5394218385a2ba829382823121304320321082bab27621833241403121304320321082ba76b997b6b2762183324140312130432082ba)) = box11434_14_gram27_run32 := by decide +kernel

private def box11434_14_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram27_run32.bind (run row11434Orientation.signs 1 0xa852))).map Grid.toRows)
private def box11434_14_gram27_run64 : Option (Grid 12) := box11434_14_gram27_run64Rows.map Grid.ofRows
private theorem box11434_14_gram27_run64_eq : (box11434_14_gram27_run32.bind (run row11434Orientation.signs 1 0xa852)) = box11434_14_gram27_run64 := by decide +kernel

private theorem box11434_14_gram27_run : box11434_14_gram25_right.bind (run row11434Orientation.signs 65 0xa852853282312130321082ba5394218385a2ba829382823121304320321082bab27621833241403121304320321082ba76b997b6b2762183324140312130432082ba76b997b6b276324140312130432076b997b68172324140312130432082ba76b997b6b27642658792859232414031432082ba76b942a6b27664959765a465a265) = box11434_14_gram27_run64 :=
  run_from_eq row11434Orientation.signs 32 33 0xa852853282312130321082ba5394218385a2ba829382823121304320321082bab27621833241403121304320321082ba76b997b6b2762183324140312130432082ba76b997b6b276324140312130432076b997b68172324140312130432082ba76b997b6b27642658792859232414031432082ba76b942a6b27664959765a465a265 box11434_14_gram27_run0_eq (run_from_eq row11434Orientation.signs 32 1 0xa852853282312130321082ba5394218385a2ba829382823121304320321082bab27621833241403121304320321082ba76b997b6b2762183324140312130432082ba box11434_14_gram27_run32_eq (box11434_14_gram27_run64_eq))

def box11434_14_gram27 : Tree 12 := .close 65 0xa852853282312130321082ba5394218385a2ba829382823121304320321082bab27621833241403121304320321082ba76b997b6b2762183324140312130432082ba76b997b6b276324140312130432076b997b68172324140312130432082ba76b997b6b27642658792859232414031432082ba76b942a6b27664959765a465a265
private theorem box11434_14_gram27_checked : box11434_14_gram27.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram27_run (by decide +kernel)

def box11434_14_gram25 : Tree 12 := .split 2 0x21303295 5 6 (80736907307781) box11434_14_gram26 box11434_14_gram27
private theorem box11434_14_gram25_checked : box11434_14_gram25.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box11434_14_gram25_run box11434_14_gram25_left_eq box11434_14_gram25_right_eq box11434_14_gram26_checked box11434_14_gram27_checked

def box11434_14_gram21 : Tree 12 := .split 5 0x4031437142a67465a265 5 9 (81796561077423) box11434_14_gram22 box11434_14_gram25
private theorem box11434_14_gram21_checked : box11434_14_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram21_run box11434_14_gram21_left_eq box11434_14_gram21_right_eq box11434_14_gram22_checked box11434_14_gram25_checked

private def box11434_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram20_right.bind (run row11434Orientation.signs 12 0x97b676b997b676b997b676b997b676b997b69765a2657654))).map Grid.toRows)
private def box11434_14_gram28_run0 : Option (Grid 12) := box11434_14_gram28_run0Rows.map Grid.ofRows
private theorem box11434_14_gram28_run0_eq : (box11434_14_gram20_right.bind (run row11434Orientation.signs 12 0x97b676b997b676b997b676b997b676b997b69765a2657654)) = box11434_14_gram28_run0 := by decide +kernel

private theorem box11434_14_gram28_run : box11434_14_gram20_right.bind (run row11434Orientation.signs 12 0x97b676b997b676b997b676b997b676b997b69765a2657654) = box11434_14_gram28_run0 :=
  box11434_14_gram28_run0_eq

private def box11434_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram28_run0 0 0 5 9 (81796561077423) false).map Grid.toRows)
private def box11434_14_gram28_left : Option (Grid 12) := box11434_14_gram28_leftRows.map Grid.ofRows
private theorem box11434_14_gram28_left_eq : splitChild? row11434Orientation.signs box11434_14_gram28_run0 0 0 5 9 (81796561077423) false = box11434_14_gram28_left := by decide +kernel

private def box11434_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram28_run0 0 0 5 9 (81796561077423) true).map Grid.toRows)
private def box11434_14_gram28_right : Option (Grid 12) := box11434_14_gram28_rightRows.map Grid.ofRows
private theorem box11434_14_gram28_right_eq : splitChild? row11434Orientation.signs box11434_14_gram28_run0 0 0 5 9 (81796561077423) true = box11434_14_gram28_right := by decide +kernel

private def box11434_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram28_left.bind (run row11434Orientation.signs 1 0x76b9))).map Grid.toRows)
private def box11434_14_gram29_run0 : Option (Grid 12) := box11434_14_gram29_run0Rows.map Grid.ofRows
private theorem box11434_14_gram29_run0_eq : (box11434_14_gram28_left.bind (run row11434Orientation.signs 1 0x76b9)) = box11434_14_gram29_run0 := by decide +kernel

private theorem box11434_14_gram29_run : box11434_14_gram28_left.bind (run row11434Orientation.signs 1 0x76b9) = box11434_14_gram29_run0 :=
  box11434_14_gram29_run0_eq

private def box11434_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram29_run0 0 0 5 6 (101520325327410) false).map Grid.toRows)
private def box11434_14_gram29_left : Option (Grid 12) := box11434_14_gram29_leftRows.map Grid.ofRows
private theorem box11434_14_gram29_left_eq : splitChild? row11434Orientation.signs box11434_14_gram29_run0 0 0 5 6 (101520325327410) false = box11434_14_gram29_left := by decide +kernel

private def box11434_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_14_gram29_run0 0 0 5 6 (101520325327410) true).map Grid.toRows)
private def box11434_14_gram29_right : Option (Grid 12) := box11434_14_gram29_rightRows.map Grid.ofRows
private theorem box11434_14_gram29_right_eq : splitChild? row11434Orientation.signs box11434_14_gram29_run0 0 0 5 6 (101520325327410) true = box11434_14_gram29_right := by decide +kernel

private def box11434_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram29_left.bind (run row11434Orientation.signs 30 0x3182813232418231213043203210218381723241403121304320429587923241403182ba92a6ba964295a965a952437142a6b276a4657465a2659265))).map Grid.toRows)
private def box11434_14_gram30_run0 : Option (Grid 12) := box11434_14_gram30_run0Rows.map Grid.ofRows
private theorem box11434_14_gram30_run0_eq : (box11434_14_gram29_left.bind (run row11434Orientation.signs 30 0x3182813232418231213043203210218381723241403121304320429587923241403182ba92a6ba964295a965a952437142a6b276a4657465a2659265)) = box11434_14_gram30_run0 := by decide +kernel

private theorem box11434_14_gram30_run : box11434_14_gram29_left.bind (run row11434Orientation.signs 30 0x3182813232418231213043203210218381723241403121304320429587923241403182ba92a6ba964295a965a952437142a6b276a4657465a2659265) = box11434_14_gram30_run0 :=
  box11434_14_gram30_run0_eq

def box11434_14_gram30 : Tree 12 := .close 30 0x3182813232418231213043203210218381723241403121304320429587923241403182ba92a6ba964295a965a952437142a6b276a4657465a2659265
private theorem box11434_14_gram30_checked : box11434_14_gram30.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box11434_14_gram30_run (by decide +kernel)

private def box11434_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram29_right.bind (run row11434Orientation.signs 20 0x31828132823121308120321082ba2187ba96a965a9b2879282ba82a6b276869576959765a2659265))).map Grid.toRows)
private def box11434_14_gram31_run0 : Option (Grid 12) := box11434_14_gram31_run0Rows.map Grid.ofRows
private theorem box11434_14_gram31_run0_eq : (box11434_14_gram29_right.bind (run row11434Orientation.signs 20 0x31828132823121308120321082ba2187ba96a965a9b2879282ba82a6b276869576959765a2659265)) = box11434_14_gram31_run0 := by decide +kernel

private theorem box11434_14_gram31_run : box11434_14_gram29_right.bind (run row11434Orientation.signs 20 0x31828132823121308120321082ba2187ba96a965a9b2879282ba82a6b276869576959765a2659265) = box11434_14_gram31_run0 :=
  box11434_14_gram31_run0_eq

def box11434_14_gram31 : Tree 12 := .close 20 0x31828132823121308120321082ba2187ba96a965a9b2879282ba82a6b276869576959765a2659265
private theorem box11434_14_gram31_checked : box11434_14_gram31.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram31_run (by decide +kernel)

def box11434_14_gram29 : Tree 12 := .split 1 0x76b9 5 6 (101520325327410) box11434_14_gram30 box11434_14_gram31
private theorem box11434_14_gram29_checked : box11434_14_gram29.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram29_run box11434_14_gram29_left_eq box11434_14_gram29_right_eq box11434_14_gram30_checked box11434_14_gram31_checked

private def box11434_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram28_right.bind (run row11434Orientation.signs 32 0x82312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183a9b22130321082ba76b9218797b6ba96b276a9b2879281722130321082ba76b9218797b6b27687928732213082ba76b9b2a997b6b276769582953295a9659765))).map Grid.toRows)
private def box11434_14_gram32_run0 : Option (Grid 12) := box11434_14_gram32_run0Rows.map Grid.ofRows
private theorem box11434_14_gram32_run0_eq : (box11434_14_gram28_right.bind (run row11434Orientation.signs 32 0x82312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183a9b22130321082ba76b9218797b6ba96b276a9b2879281722130321082ba76b9218797b6b27687928732213082ba76b9b2a997b6b276769582953295a9659765)) = box11434_14_gram32_run0 := by decide +kernel

private def box11434_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_14_gram32_run0.bind (run row11434Orientation.signs 16 0x82312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183))).map Grid.toRows)
private def box11434_14_gram32_run32 : Option (Grid 12) := box11434_14_gram32_run32Rows.map Grid.ofRows
private theorem box11434_14_gram32_run32_eq : (box11434_14_gram32_run0.bind (run row11434Orientation.signs 16 0x82312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183)) = box11434_14_gram32_run32 := by decide +kernel

private theorem box11434_14_gram32_run : box11434_14_gram28_right.bind (run row11434Orientation.signs 48 0x82312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183a9b22130321082ba76b9218797b6ba96b276a9b2879281722130321082ba76b9218797b6b27687928732213082ba76b9b2a997b6b276769582953295a9659765) = box11434_14_gram32_run32 :=
  run_from_eq row11434Orientation.signs 32 16 0x82312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183a9b22130321082ba76b9218797b6ba96b276a9b2879281722130321082ba76b9218797b6b27687928732213082ba76b9b2a997b6b276769582953295a9659765 box11434_14_gram32_run0_eq (box11434_14_gram32_run32_eq)

def box11434_14_gram32 : Tree 12 := .close 48 0x82312130321082baba96b2762183a9b22130321082ba76b997b6ba96b2762183a9b22130321082ba76b9218797b6ba96b276a9b2879281722130321082ba76b9218797b6b27687928732213082ba76b9b2a997b6b276769582953295a9659765
private theorem box11434_14_gram32_checked : box11434_14_gram32.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box11434_14_gram32_run (by decide +kernel)

def box11434_14_gram28 : Tree 12 := .split 12 0x97b676b997b676b997b676b997b676b997b69765a2657654 5 9 (81796561077423) box11434_14_gram29 box11434_14_gram32
private theorem box11434_14_gram28_checked : box11434_14_gram28.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box11434_14_gram28_run box11434_14_gram28_left_eq box11434_14_gram28_right_eq box11434_14_gram29_checked box11434_14_gram32_checked

def box11434_14_gram20 : Tree 12 := .split 0 0x0 5 6 (91128616317596) box11434_14_gram21 box11434_14_gram28
private theorem box11434_14_gram20_checked : box11434_14_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_14_gram20_run box11434_14_gram20_left_eq box11434_14_gram20_right_eq box11434_14_gram21_checked box11434_14_gram28_checked

def box11434_14_gram4 : Tree 12 := .split 0 0x0 5 9 (64123828137852) box11434_14_gram5 box11434_14_gram20
private theorem box11434_14_gram4_checked : box11434_14_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_14_gram4_run box11434_14_gram4_left_eq box11434_14_gram4_right_eq box11434_14_gram5_checked box11434_14_gram20_checked

def box11434_14_gram2 : Tree 12 := .split 0 0x0 5 6 (70345198297967) box11434_14_gram3 box11434_14_gram4
theorem box11434_14_gram2_checked : box11434_14_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram2_run box11434_14_gram2_left_eq box11434_14_gram2_right_eq box11434_14_gram3_checked box11434_14_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
