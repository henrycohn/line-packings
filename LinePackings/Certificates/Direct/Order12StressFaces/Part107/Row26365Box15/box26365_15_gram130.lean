module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

/-! # Gram checks for row 26365 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_15_gram130_run : box26365_15_gram60_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram60_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram60_right

private def box26365_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram60_right 0 0 2 4 (-120865473948360) false).map Grid.toRows)
private def box26365_15_gram130_left : Option (Grid 12) := box26365_15_gram130_leftRows.map Grid.ofRows
private theorem box26365_15_gram130_left_eq : splitChild? row26365Orientation.signs box26365_15_gram60_right 0 0 2 4 (-120865473948360) false = box26365_15_gram130_left := by decide +kernel

private def box26365_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram60_right 0 0 2 4 (-120865473948360) true).map Grid.toRows)
private def box26365_15_gram130_right : Option (Grid 12) := box26365_15_gram130_rightRows.map Grid.ofRows
private theorem box26365_15_gram130_right_eq : splitChild? row26365Orientation.signs box26365_15_gram60_right 0 0 2 4 (-120865473948360) true = box26365_15_gram130_right := by decide +kernel

private def box26365_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram130_left.bind (run row26365Orientation.signs 15 0xa186a1656593a82153216340a16563945293654396426042913232402140))).map Grid.toRows)
private def box26365_15_gram131_run0 : Option (Grid 12) := box26365_15_gram131_run0Rows.map Grid.ofRows
private theorem box26365_15_gram131_run0_eq : (box26365_15_gram130_left.bind (run row26365Orientation.signs 15 0xa186a1656593a82153216340a16563945293654396426042913232402140)) = box26365_15_gram131_run0 := by decide +kernel

private theorem box26365_15_gram131_run : box26365_15_gram130_left.bind (run row26365Orientation.signs 15 0xa186a1656593a82153216340a16563945293654396426042913232402140) = box26365_15_gram131_run0 :=
  box26365_15_gram131_run0_eq

private def box26365_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram131_run0 0 0 2 9 (-131026520157511) false).map Grid.toRows)
private def box26365_15_gram131_left : Option (Grid 12) := box26365_15_gram131_leftRows.map Grid.ofRows
private theorem box26365_15_gram131_left_eq : splitChild? row26365Orientation.signs box26365_15_gram131_run0 0 0 2 9 (-131026520157511) false = box26365_15_gram131_left := by decide +kernel

private def box26365_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram131_run0 0 0 2 9 (-131026520157511) true).map Grid.toRows)
private def box26365_15_gram131_right : Option (Grid 12) := box26365_15_gram131_rightRows.map Grid.ofRows
private theorem box26365_15_gram131_right_eq : splitChild? row26365Orientation.signs box26365_15_gram131_run0 0 0 2 9 (-131026520157511) true = box26365_15_gram131_right := by decide +kernel

private def box26365_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram131_left.bind (run row26365Orientation.signs 32 0xa297a165a95365a1a251a3215321a297a386a186a1655293a953a253a8216521a3215321a297a3865293a953a253a951a821a3215321a297a386a1865293a951a8219140a2979042))).map Grid.toRows)
private def box26365_15_gram132_run0 : Option (Grid 12) := box26365_15_gram132_run0Rows.map Grid.ofRows
private theorem box26365_15_gram132_run0_eq : (box26365_15_gram131_left.bind (run row26365Orientation.signs 32 0xa297a165a95365a1a251a3215321a297a386a186a1655293a953a253a8216521a3215321a297a3865293a953a253a951a821a3215321a297a386a1865293a951a8219140a2979042)) = box26365_15_gram132_run0 := by decide +kernel

private def box26365_15_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram132_run0.bind (run row26365Orientation.signs 4 0xa297a165a95365a1))).map Grid.toRows)
private def box26365_15_gram132_run32 : Option (Grid 12) := box26365_15_gram132_run32Rows.map Grid.ofRows
private theorem box26365_15_gram132_run32_eq : (box26365_15_gram132_run0.bind (run row26365Orientation.signs 4 0xa297a165a95365a1)) = box26365_15_gram132_run32 := by decide +kernel

private theorem box26365_15_gram132_run : box26365_15_gram131_left.bind (run row26365Orientation.signs 36 0xa297a165a95365a1a251a3215321a297a386a186a1655293a953a253a8216521a3215321a297a3865293a953a253a951a821a3215321a297a386a1865293a951a8219140a2979042) = box26365_15_gram132_run32 :=
  run_from_eq row26365Orientation.signs 32 4 0xa297a165a95365a1a251a3215321a297a386a186a1655293a953a253a8216521a3215321a297a3865293a953a253a951a821a3215321a297a386a1865293a951a8219140a2979042 box26365_15_gram132_run0_eq (box26365_15_gram132_run32_eq)

private def box26365_15_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram132_run32 0 0 2 4 (-128178432041289) false).map Grid.toRows)
private def box26365_15_gram132_left : Option (Grid 12) := box26365_15_gram132_leftRows.map Grid.ofRows
private theorem box26365_15_gram132_left_eq : splitChild? row26365Orientation.signs box26365_15_gram132_run32 0 0 2 4 (-128178432041289) false = box26365_15_gram132_left := by decide +kernel

private def box26365_15_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram132_run32 0 0 2 4 (-128178432041289) true).map Grid.toRows)
private def box26365_15_gram132_right : Option (Grid 12) := box26365_15_gram132_rightRows.map Grid.ofRows
private theorem box26365_15_gram132_right_eq : splitChild? row26365Orientation.signs box26365_15_gram132_run32 0 0 2 4 (-128178432041289) true = box26365_15_gram132_right := by decide +kernel

private def box26365_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram132_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_15_gram133_run0 : Option (Grid 12) := box26365_15_gram133_run0Rows.map Grid.ofRows
private theorem box26365_15_gram133_run0_eq : (box26365_15_gram132_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_15_gram133_run0 := by decide +kernel

private theorem box26365_15_gram133_run : box26365_15_gram132_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_15_gram133_run0 :=
  box26365_15_gram133_run0_eq

def box26365_15_gram133 : Tree 12 := .close 1 0x4120
private theorem box26365_15_gram133_checked : box26365_15_gram133.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram132_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram133_run (by decide +kernel)

private def box26365_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram132_right.bind (run row26365Orientation.signs 32 0xa081a041a031803181a6a186a395a1956194a962a2519140a297a18691a561945293a953a043a962a062a251904153219140a297a386a18691a5a395639461945293a953a962964263429042a251a321532132402140))).map Grid.toRows)
private def box26365_15_gram134_run0 : Option (Grid 12) := box26365_15_gram134_run0Rows.map Grid.ofRows
private theorem box26365_15_gram134_run0_eq : (box26365_15_gram132_right.bind (run row26365Orientation.signs 32 0xa081a041a031803181a6a186a395a1956194a962a2519140a297a18691a561945293a953a043a962a062a251904153219140a297a386a18691a5a395639461945293a953a962964263429042a251a321532132402140)) = box26365_15_gram134_run0 := by decide +kernel

private def box26365_15_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram134_run0.bind (run row26365Orientation.signs 11 0xa081a041a031803181a6a186a395a1956194a962a251))).map Grid.toRows)
private def box26365_15_gram134_run32 : Option (Grid 12) := box26365_15_gram134_run32Rows.map Grid.ofRows
private theorem box26365_15_gram134_run32_eq : (box26365_15_gram134_run0.bind (run row26365Orientation.signs 11 0xa081a041a031803181a6a186a395a1956194a962a251)) = box26365_15_gram134_run32 := by decide +kernel

private theorem box26365_15_gram134_run : box26365_15_gram132_right.bind (run row26365Orientation.signs 43 0xa081a041a031803181a6a186a395a1956194a962a2519140a297a18691a561945293a953a043a962a062a251904153219140a297a386a18691a5a395639461945293a953a962964263429042a251a321532132402140) = box26365_15_gram134_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0xa081a041a031803181a6a186a395a1956194a962a2519140a297a18691a561945293a953a043a962a062a251904153219140a297a386a18691a5a395639461945293a953a962964263429042a251a321532132402140 box26365_15_gram134_run0_eq (box26365_15_gram134_run32_eq)

def box26365_15_gram134 : Tree 12 := .close 43 0xa081a041a031803181a6a186a395a1956194a962a2519140a297a18691a561945293a953a043a962a062a251904153219140a297a386a18691a5a395639461945293a953a962964263429042a251a321532132402140
private theorem box26365_15_gram134_checked : box26365_15_gram134.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram132_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram134_run (by decide +kernel)

def box26365_15_gram132 : Tree 12 := .split 36 0xa297a165a95365a1a251a3215321a297a386a186a1655293a953a253a8216521a3215321a297a3865293a953a253a951a821a3215321a297a386a1865293a951a8219140a2979042 2 4 (-128178432041289) box26365_15_gram133 box26365_15_gram134
private theorem box26365_15_gram132_checked : box26365_15_gram132.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram131_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram132_run box26365_15_gram132_left_eq box26365_15_gram132_right_eq box26365_15_gram133_checked box26365_15_gram134_checked

private def box26365_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram131_right.bind (run row26365Orientation.signs 32 0xa041a031a321a386a186a1956394a962a061a951a2519341a29781a6a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a3215321a297a386a1865293a953a253a951a821a3215321a386a186a16565935293a253a821934063409140a386a276a1656394609465935293769296429042a261a821))).map Grid.toRows)
private def box26365_15_gram135_run0 : Option (Grid 12) := box26365_15_gram135_run0Rows.map Grid.ofRows
private theorem box26365_15_gram135_run0_eq : (box26365_15_gram131_right.bind (run row26365Orientation.signs 32 0xa041a031a321a386a186a1956394a962a061a951a2519341a29781a6a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a3215321a297a386a1865293a953a253a951a821a3215321a386a186a16565935293a253a821934063409140a386a276a1656394609465935293769296429042a261a821)) = box26365_15_gram135_run0 := by decide +kernel

private def box26365_15_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram135_run0.bind (run row26365Orientation.signs 32 0xa041a031a321a386a186a1956394a962a061a951a2519341a29781a6a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a3215321))).map Grid.toRows)
private def box26365_15_gram135_run32 : Option (Grid 12) := box26365_15_gram135_run32Rows.map Grid.ofRows
private theorem box26365_15_gram135_run32_eq : (box26365_15_gram135_run0.bind (run row26365Orientation.signs 32 0xa041a031a321a386a186a1956394a962a061a951a2519341a29781a6a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a3215321)) = box26365_15_gram135_run32 := by decide +kernel

private def box26365_15_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram135_run32.bind (run row26365Orientation.signs 1 0xa041))).map Grid.toRows)
private def box26365_15_gram135_run64 : Option (Grid 12) := box26365_15_gram135_run64Rows.map Grid.ofRows
private theorem box26365_15_gram135_run64_eq : (box26365_15_gram135_run32.bind (run row26365Orientation.signs 1 0xa041)) = box26365_15_gram135_run64 := by decide +kernel

private theorem box26365_15_gram135_run : box26365_15_gram131_right.bind (run row26365Orientation.signs 65 0xa041a031a321a386a186a1956394a962a061a951a2519341a29781a6a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a3215321a297a386a1865293a953a253a951a821a3215321a386a186a16565935293a253a821934063409140a386a276a1656394609465935293769296429042a261a821) = box26365_15_gram135_run64 :=
  run_from_eq row26365Orientation.signs 32 33 0xa041a031a321a386a186a1956394a962a061a951a2519341a29781a6a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a3215321a297a386a1865293a953a253a951a821a3215321a386a186a16565935293a253a821934063409140a386a276a1656394609465935293769296429042a261a821 box26365_15_gram135_run0_eq (run_from_eq row26365Orientation.signs 32 1 0xa041a031a321a386a186a1956394a962a061a951a2519341a29781a6a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a3215321 box26365_15_gram135_run32_eq (box26365_15_gram135_run64_eq))

def box26365_15_gram135 : Tree 12 := .close 65 0xa041a031a321a386a186a1956394a962a061a951a2519341a29781a6a18691a5a1955293a953a962a251a821a3215321a297a386a1865293a953a251a821a3215321a297a386a1865293a953a253a951a821a3215321a386a186a16565935293a253a821934063409140a386a276a1656394609465935293769296429042a261a821
private theorem box26365_15_gram135_checked : box26365_15_gram135.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram131_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram135_run (by decide +kernel)

def box26365_15_gram131 : Tree 12 := .split 15 0xa186a1656593a82153216340a16563945293654396426042913232402140 2 9 (-131026520157511) box26365_15_gram132 box26365_15_gram135
private theorem box26365_15_gram131_checked : box26365_15_gram131.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram130_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram131_run box26365_15_gram131_left_eq box26365_15_gram131_right_eq box26365_15_gram132_checked box26365_15_gram135_checked

private theorem box26365_15_gram136_run : box26365_15_gram130_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram130_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram130_right

private def box26365_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram130_right 0 0 2 9 (-131026520157511) false).map Grid.toRows)
private def box26365_15_gram136_left : Option (Grid 12) := box26365_15_gram136_leftRows.map Grid.ofRows
private theorem box26365_15_gram136_left_eq : splitChild? row26365Orientation.signs box26365_15_gram130_right 0 0 2 9 (-131026520157511) false = box26365_15_gram136_left := by decide +kernel

private def box26365_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram130_right 0 0 2 9 (-131026520157511) true).map Grid.toRows)
private def box26365_15_gram136_right : Option (Grid 12) := box26365_15_gram136_rightRows.map Grid.ofRows
private theorem box26365_15_gram136_right_eq : splitChild? row26365Orientation.signs box26365_15_gram130_right 0 0 2 9 (-131026520157511) true = box26365_15_gram136_right := by decide +kernel

private def box26365_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram136_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_15_gram137_run0 : Option (Grid 12) := box26365_15_gram137_run0Rows.map Grid.ofRows
private theorem box26365_15_gram137_run0_eq : (box26365_15_gram136_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_15_gram137_run0 := by decide +kernel

private theorem box26365_15_gram137_run : box26365_15_gram136_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_15_gram137_run0 :=
  box26365_15_gram137_run0_eq

private def box26365_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram137_run0 0 0 2 4 (-113552515855432) false).map Grid.toRows)
private def box26365_15_gram137_left : Option (Grid 12) := box26365_15_gram137_leftRows.map Grid.ofRows
private theorem box26365_15_gram137_left_eq : splitChild? row26365Orientation.signs box26365_15_gram137_run0 0 0 2 4 (-113552515855432) false = box26365_15_gram137_left := by decide +kernel

private def box26365_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram137_run0 0 0 2 4 (-113552515855432) true).map Grid.toRows)
private def box26365_15_gram137_right : Option (Grid 12) := box26365_15_gram137_rightRows.map Grid.ofRows
private theorem box26365_15_gram137_right_eq : splitChild? row26365Orientation.signs box26365_15_gram137_run0 0 0 2 4 (-113552515855432) true = box26365_15_gram137_right := by decide +kernel

private def box26365_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram137_left.bind (run row26365Orientation.signs 31 0xa386a186a821a261a9515321a186a165619465935293a82163409140a276a16565937642904163946094a264804374929072964270428432913232402140))).map Grid.toRows)
private def box26365_15_gram138_run0 : Option (Grid 12) := box26365_15_gram138_run0Rows.map Grid.ofRows
private theorem box26365_15_gram138_run0_eq : (box26365_15_gram137_left.bind (run row26365Orientation.signs 31 0xa386a186a821a261a9515321a186a165619465935293a82163409140a276a16565937642904163946094a264804374929072964270428432913232402140)) = box26365_15_gram138_run0 := by decide +kernel

private theorem box26365_15_gram138_run : box26365_15_gram137_left.bind (run row26365Orientation.signs 31 0xa386a186a821a261a9515321a186a165619465935293a82163409140a276a16565937642904163946094a264804374929072964270428432913232402140) = box26365_15_gram138_run0 :=
  box26365_15_gram138_run0_eq

private def box26365_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram138_run0 0 0 2 9 (-136645972835506) false).map Grid.toRows)
private def box26365_15_gram138_left : Option (Grid 12) := box26365_15_gram138_leftRows.map Grid.ofRows
private theorem box26365_15_gram138_left_eq : splitChild? row26365Orientation.signs box26365_15_gram138_run0 0 0 2 9 (-136645972835506) false = box26365_15_gram138_left := by decide +kernel

private def box26365_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram138_run0 0 0 2 9 (-136645972835506) true).map Grid.toRows)
private def box26365_15_gram138_right : Option (Grid 12) := box26365_15_gram138_rightRows.map Grid.ofRows
private theorem box26365_15_gram138_right_eq : splitChild? row26365Orientation.signs box26365_15_gram138_run0 0 0 2 9 (-136645972835506) true = box26365_15_gram138_right := by decide +kernel

private def box26365_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram138_left.bind (run row26365Orientation.signs 29 0xa2975293a953a821a3215321a2975293a9535321a386a18661945293a041a82153219140a297a165639465935293a953639290729642a261a321))).map Grid.toRows)
private def box26365_15_gram139_run0 : Option (Grid 12) := box26365_15_gram139_run0Rows.map Grid.ofRows
private theorem box26365_15_gram139_run0_eq : (box26365_15_gram138_left.bind (run row26365Orientation.signs 29 0xa2975293a953a821a3215321a2975293a9535321a386a18661945293a041a82153219140a297a165639465935293a953639290729642a261a321)) = box26365_15_gram139_run0 := by decide +kernel

private theorem box26365_15_gram139_run : box26365_15_gram138_left.bind (run row26365Orientation.signs 29 0xa2975293a953a821a3215321a2975293a9535321a386a18661945293a041a82153219140a297a165639465935293a953639290729642a261a321) = box26365_15_gram139_run0 :=
  box26365_15_gram139_run0_eq

private def box26365_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram139_run0 0 0 2 4 (-117208994901896) false).map Grid.toRows)
private def box26365_15_gram139_left : Option (Grid 12) := box26365_15_gram139_leftRows.map Grid.ofRows
private theorem box26365_15_gram139_left_eq : splitChild? row26365Orientation.signs box26365_15_gram139_run0 0 0 2 4 (-117208994901896) false = box26365_15_gram139_left := by decide +kernel

private def box26365_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram139_run0 0 0 2 4 (-117208994901896) true).map Grid.toRows)
private def box26365_15_gram139_right : Option (Grid 12) := box26365_15_gram139_rightRows.map Grid.ofRows
private theorem box26365_15_gram139_right_eq : splitChild? row26365Orientation.signs box26365_15_gram139_run0 0 0 2 4 (-117208994901896) true = box26365_15_gram139_right := by decide +kernel

private def box26365_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram139_left.bind (run row26365Orientation.signs 32 0xa195a962a261a25191406140a18691a5a1956194219452936092a9629042a251904153219140a297a18691a5619493645293a953a962964290426042a251a321532132402140))).map Grid.toRows)
private def box26365_15_gram140_run0 : Option (Grid 12) := box26365_15_gram140_run0Rows.map Grid.ofRows
private theorem box26365_15_gram140_run0_eq : (box26365_15_gram139_left.bind (run row26365Orientation.signs 32 0xa195a962a261a25191406140a18691a5a1956194219452936092a9629042a251904153219140a297a18691a5619493645293a953a962964290426042a251a321532132402140)) = box26365_15_gram140_run0 := by decide +kernel

private def box26365_15_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram140_run0.bind (run row26365Orientation.signs 3 0xa195a962a261))).map Grid.toRows)
private def box26365_15_gram140_run32 : Option (Grid 12) := box26365_15_gram140_run32Rows.map Grid.ofRows
private theorem box26365_15_gram140_run32_eq : (box26365_15_gram140_run0.bind (run row26365Orientation.signs 3 0xa195a962a261)) = box26365_15_gram140_run32 := by decide +kernel

private theorem box26365_15_gram140_run : box26365_15_gram139_left.bind (run row26365Orientation.signs 35 0xa195a962a261a25191406140a18691a5a1956194219452936092a9629042a251904153219140a297a18691a5619493645293a953a962964290426042a251a321532132402140) = box26365_15_gram140_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0xa195a962a261a25191406140a18691a5a1956194219452936092a9629042a251904153219140a297a18691a5619493645293a953a962964290426042a251a321532132402140 box26365_15_gram140_run0_eq (box26365_15_gram140_run32_eq)

def box26365_15_gram140 : Tree 12 := .close 35 0xa195a962a261a25191406140a18691a5a1956194219452936092a9629042a251904153219140a297a18691a5619493645293a953a962964290426042a251a321532132402140
private theorem box26365_15_gram140_checked : box26365_15_gram140.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram139_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram140_run (by decide +kernel)

private def box26365_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram139_right.bind (run row26365Orientation.signs 32 0xa186a19561948143a96084609140a086a076709260929042904191a5a043a962a25152935321a276936452937642a3215321a186a165619421946593749263929642))).map Grid.toRows)
private def box26365_15_gram141_run0 : Option (Grid 12) := box26365_15_gram141_run0Rows.map Grid.ofRows
private theorem box26365_15_gram141_run0_eq : (box26365_15_gram139_right.bind (run row26365Orientation.signs 32 0xa186a19561948143a96084609140a086a076709260929042904191a5a043a962a25152935321a276936452937642a3215321a186a165619421946593749263929642)) = box26365_15_gram141_run0 := by decide +kernel

private def box26365_15_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram141_run0.bind (run row26365Orientation.signs 1 0xa186))).map Grid.toRows)
private def box26365_15_gram141_run32 : Option (Grid 12) := box26365_15_gram141_run32Rows.map Grid.ofRows
private theorem box26365_15_gram141_run32_eq : (box26365_15_gram141_run0.bind (run row26365Orientation.signs 1 0xa186)) = box26365_15_gram141_run32 := by decide +kernel

private theorem box26365_15_gram141_run : box26365_15_gram139_right.bind (run row26365Orientation.signs 33 0xa186a19561948143a96084609140a086a076709260929042904191a5a043a962a25152935321a276936452937642a3215321a186a165619421946593749263929642) = box26365_15_gram141_run32 :=
  run_from_eq row26365Orientation.signs 32 1 0xa186a19561948143a96084609140a086a076709260929042904191a5a043a962a25152935321a276936452937642a3215321a186a165619421946593749263929642 box26365_15_gram141_run0_eq (box26365_15_gram141_run32_eq)

def box26365_15_gram141 : Tree 12 := .close 33 0xa186a19561948143a96084609140a086a076709260929042904191a5a043a962a25152935321a276936452937642a3215321a186a165619421946593749263929642
private theorem box26365_15_gram141_checked : box26365_15_gram141.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram139_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram141_run (by decide +kernel)

def box26365_15_gram139 : Tree 12 := .split 29 0xa2975293a953a821a3215321a2975293a9535321a386a18661945293a041a82153219140a297a165639465935293a953639290729642a261a321 2 4 (-117208994901896) box26365_15_gram140 box26365_15_gram141
private theorem box26365_15_gram139_checked : box26365_15_gram139.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram138_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram139_run box26365_15_gram139_left_eq box26365_15_gram139_right_eq box26365_15_gram140_checked box26365_15_gram141_checked

private def box26365_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram138_right.bind (run row26365Orientation.signs 32 0xa251a2975293a953a962a251a3215321a2975293a953a962a251a3215321a2975293a953a962a251a321532152935321a297a386a186a1656194936465935293a9536392a821a32153219140a386a276a165639421949364659352937692639290729642a261))).map Grid.toRows)
private def box26365_15_gram142_run0 : Option (Grid 12) := box26365_15_gram142_run0Rows.map Grid.ofRows
private theorem box26365_15_gram142_run0_eq : (box26365_15_gram138_right.bind (run row26365Orientation.signs 32 0xa251a2975293a953a962a251a3215321a2975293a953a962a251a3215321a2975293a953a962a251a321532152935321a297a386a186a1656194936465935293a9536392a821a32153219140a386a276a165639421949364659352937692639290729642a261)) = box26365_15_gram142_run0 := by decide +kernel

private def box26365_15_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram142_run0.bind (run row26365Orientation.signs 19 0xa251a2975293a953a962a251a3215321a2975293a953a962a251a3215321a2975293a953a962))).map Grid.toRows)
private def box26365_15_gram142_run32 : Option (Grid 12) := box26365_15_gram142_run32Rows.map Grid.ofRows
private theorem box26365_15_gram142_run32_eq : (box26365_15_gram142_run0.bind (run row26365Orientation.signs 19 0xa251a2975293a953a962a251a3215321a2975293a953a962a251a3215321a2975293a953a962)) = box26365_15_gram142_run32 := by decide +kernel

private theorem box26365_15_gram142_run : box26365_15_gram138_right.bind (run row26365Orientation.signs 51 0xa251a2975293a953a962a251a3215321a2975293a953a962a251a3215321a2975293a953a962a251a321532152935321a297a386a186a1656194936465935293a9536392a821a32153219140a386a276a165639421949364659352937692639290729642a261) = box26365_15_gram142_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0xa251a2975293a953a962a251a3215321a2975293a953a962a251a3215321a2975293a953a962a251a321532152935321a297a386a186a1656194936465935293a9536392a821a32153219140a386a276a165639421949364659352937692639290729642a261 box26365_15_gram142_run0_eq (box26365_15_gram142_run32_eq)

private def box26365_15_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram142_run32 0 0 2 4 (-117208994901896) false).map Grid.toRows)
private def box26365_15_gram142_left : Option (Grid 12) := box26365_15_gram142_leftRows.map Grid.ofRows
private theorem box26365_15_gram142_left_eq : splitChild? row26365Orientation.signs box26365_15_gram142_run32 0 0 2 4 (-117208994901896) false = box26365_15_gram142_left := by decide +kernel

private def box26365_15_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram142_run32 0 0 2 4 (-117208994901896) true).map Grid.toRows)
private def box26365_15_gram142_right : Option (Grid 12) := box26365_15_gram142_rightRows.map Grid.ofRows
private theorem box26365_15_gram142_right_eq : splitChild? row26365Orientation.signs box26365_15_gram142_run32 0 0 2 4 (-117208994901896) true = box26365_15_gram142_right := by decide +kernel

private def box26365_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram142_left.bind (run row26365Orientation.signs 27 0x91a6a18691a5a1956194a953a962a251934153219140a297a386a18691a5a3956394619452936392a96296429042a251532132402140))).map Grid.toRows)
private def box26365_15_gram143_run0 : Option (Grid 12) := box26365_15_gram143_run0Rows.map Grid.ofRows
private theorem box26365_15_gram143_run0_eq : (box26365_15_gram142_left.bind (run row26365Orientation.signs 27 0x91a6a18691a5a1956194a953a962a251934153219140a297a386a18691a5a3956394619452936392a96296429042a251532132402140)) = box26365_15_gram143_run0 := by decide +kernel

private theorem box26365_15_gram143_run : box26365_15_gram142_left.bind (run row26365Orientation.signs 27 0x91a6a18691a5a1956194a953a962a251934153219140a297a386a18691a5a3956394619452936392a96296429042a251532132402140) = box26365_15_gram143_run0 :=
  box26365_15_gram143_run0_eq

def box26365_15_gram143 : Tree 12 := .close 27 0x91a6a18691a5a1956194a953a962a251934153219140a297a386a18691a5a3956394619452936392a96296429042a251532132402140
private theorem box26365_15_gram143_checked : box26365_15_gram143.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram142_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram143_run (by decide +kernel)

private def box26365_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram142_right.bind (run row26365Orientation.signs 22 0xa195a962a25191402140a186a276619421945293764290429041a821532191a52194936474926392a9629642))).map Grid.toRows)
private def box26365_15_gram144_run0 : Option (Grid 12) := box26365_15_gram144_run0Rows.map Grid.ofRows
private theorem box26365_15_gram144_run0_eq : (box26365_15_gram142_right.bind (run row26365Orientation.signs 22 0xa195a962a25191402140a186a276619421945293764290429041a821532191a52194936474926392a9629642)) = box26365_15_gram144_run0 := by decide +kernel

private theorem box26365_15_gram144_run : box26365_15_gram142_right.bind (run row26365Orientation.signs 22 0xa195a962a25191402140a186a276619421945293764290429041a821532191a52194936474926392a9629642) = box26365_15_gram144_run0 :=
  box26365_15_gram144_run0_eq

def box26365_15_gram144 : Tree 12 := .close 22 0xa195a962a25191402140a186a276619421945293764290429041a821532191a52194936474926392a9629642
private theorem box26365_15_gram144_checked : box26365_15_gram144.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram142_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram144_run (by decide +kernel)

def box26365_15_gram142 : Tree 12 := .split 51 0xa251a2975293a953a962a251a3215321a2975293a953a962a251a3215321a2975293a953a962a251a321532152935321a297a386a186a1656194936465935293a9536392a821a32153219140a386a276a165639421949364659352937692639290729642a261 2 4 (-117208994901896) box26365_15_gram143 box26365_15_gram144
private theorem box26365_15_gram142_checked : box26365_15_gram142.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram138_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram142_run box26365_15_gram142_left_eq box26365_15_gram142_right_eq box26365_15_gram143_checked box26365_15_gram144_checked

def box26365_15_gram138 : Tree 12 := .split 31 0xa386a186a821a261a9515321a186a165619465935293a82163409140a276a16565937642904163946094a264804374929072964270428432913232402140 2 9 (-136645972835506) box26365_15_gram139 box26365_15_gram142
private theorem box26365_15_gram138_checked : box26365_15_gram138.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram137_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram138_run box26365_15_gram138_left_eq box26365_15_gram138_right_eq box26365_15_gram139_checked box26365_15_gram142_checked

private def box26365_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram137_right.bind (run row26365Orientation.signs 12 0xa06190419130a1869072a842a297709290727042a2647492))).map Grid.toRows)
private def box26365_15_gram145_run0 : Option (Grid 12) := box26365_15_gram145_run0Rows.map Grid.ofRows
private theorem box26365_15_gram145_run0_eq : (box26365_15_gram137_right.bind (run row26365Orientation.signs 12 0xa06190419130a1869072a842a297709290727042a2647492)) = box26365_15_gram145_run0 := by decide +kernel

private theorem box26365_15_gram145_run : box26365_15_gram137_right.bind (run row26365Orientation.signs 12 0xa06190419130a1869072a842a297709290727042a2647492) = box26365_15_gram145_run0 :=
  box26365_15_gram145_run0_eq

private def box26365_15_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram145_run0 0 0 2 9 (-136645972835506) false).map Grid.toRows)
private def box26365_15_gram145_left : Option (Grid 12) := box26365_15_gram145_leftRows.map Grid.ofRows
private theorem box26365_15_gram145_left_eq : splitChild? row26365Orientation.signs box26365_15_gram145_run0 0 0 2 9 (-136645972835506) false = box26365_15_gram145_left := by decide +kernel

private def box26365_15_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram145_run0 0 0 2 9 (-136645972835506) true).map Grid.toRows)
private def box26365_15_gram145_right : Option (Grid 12) := box26365_15_gram145_rightRows.map Grid.ofRows
private theorem box26365_15_gram145_right_eq : splitChild? row26365Orientation.signs box26365_15_gram145_run0 0 0 2 9 (-136645972835506) true = box26365_15_gram145_right := by decide +kernel

private def box26365_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram145_left.bind (run row26365Orientation.signs 10 0xa041a1866194a8429140a2977492709290729642))).map Grid.toRows)
private def box26365_15_gram146_run0 : Option (Grid 12) := box26365_15_gram146_run0Rows.map Grid.ofRows
private theorem box26365_15_gram146_run0_eq : (box26365_15_gram145_left.bind (run row26365Orientation.signs 10 0xa041a1866194a8429140a2977492709290729642)) = box26365_15_gram146_run0 := by decide +kernel

private theorem box26365_15_gram146_run : box26365_15_gram145_left.bind (run row26365Orientation.signs 10 0xa041a1866194a8429140a2977492709290729642) = box26365_15_gram146_run0 :=
  box26365_15_gram146_run0_eq

private def box26365_15_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram146_run0 0 0 2 4 (-109896036808968) false).map Grid.toRows)
private def box26365_15_gram146_left : Option (Grid 12) := box26365_15_gram146_leftRows.map Grid.ofRows
private theorem box26365_15_gram146_left_eq : splitChild? row26365Orientation.signs box26365_15_gram146_run0 0 0 2 4 (-109896036808968) false = box26365_15_gram146_left := by decide +kernel

private def box26365_15_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram146_run0 0 0 2 4 (-109896036808968) true).map Grid.toRows)
private def box26365_15_gram146_right : Option (Grid 12) := box26365_15_gram146_rightRows.map Grid.ofRows
private theorem box26365_15_gram146_right_eq : splitChild? row26365Orientation.signs box26365_15_gram146_run0 0 0 2 4 (-109896036808968) true = box26365_15_gram146_right := by decide +kernel

private def box26365_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram146_left.bind (run row26365Orientation.signs 14 0xa043a821a321a386a276a16563942194659363929642764232402140))).map Grid.toRows)
private def box26365_15_gram147_run0 : Option (Grid 12) := box26365_15_gram147_run0Rows.map Grid.ofRows
private theorem box26365_15_gram147_run0_eq : (box26365_15_gram146_left.bind (run row26365Orientation.signs 14 0xa043a821a321a386a276a16563942194659363929642764232402140)) = box26365_15_gram147_run0 := by decide +kernel

private theorem box26365_15_gram147_run : box26365_15_gram146_left.bind (run row26365Orientation.signs 14 0xa043a821a321a386a276a16563942194659363929642764232402140) = box26365_15_gram147_run0 :=
  box26365_15_gram147_run0_eq

private def box26365_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram147_run0 0 0 2 9 (-139455699174504) false).map Grid.toRows)
private def box26365_15_gram147_left : Option (Grid 12) := box26365_15_gram147_leftRows.map Grid.ofRows
private theorem box26365_15_gram147_left_eq : splitChild? row26365Orientation.signs box26365_15_gram147_run0 0 0 2 9 (-139455699174504) false = box26365_15_gram147_left := by decide +kernel

private def box26365_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram147_run0 0 0 2 9 (-139455699174504) true).map Grid.toRows)
private def box26365_15_gram147_right : Option (Grid 12) := box26365_15_gram147_rightRows.map Grid.ofRows
private theorem box26365_15_gram147_right_eq : splitChild? row26365Orientation.signs box26365_15_gram147_run0 0 0 2 9 (-139455699174504) true = box26365_15_gram147_right := by decide +kernel

private def box26365_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram147_left.bind (run row26365Orientation.signs 19 0x724070929042904191a5a962a251a18661745293532171407194914052937692749290729642))).map Grid.toRows)
private def box26365_15_gram148_run0 : Option (Grid 12) := box26365_15_gram148_run0Rows.map Grid.ofRows
private theorem box26365_15_gram148_run0_eq : (box26365_15_gram147_left.bind (run row26365Orientation.signs 19 0x724070929042904191a5a962a251a18661745293532171407194914052937692749290729642)) = box26365_15_gram148_run0 := by decide +kernel

private theorem box26365_15_gram148_run : box26365_15_gram147_left.bind (run row26365Orientation.signs 19 0x724070929042904191a5a962a251a18661745293532171407194914052937692749290729642) = box26365_15_gram148_run0 :=
  box26365_15_gram148_run0_eq

def box26365_15_gram148 : Tree 12 := .close 19 0x724070929042904191a5a962a251a18661745293532171407194914052937692749290729642
private theorem box26365_15_gram148_checked : box26365_15_gram148.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram147_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram148_run (by decide +kernel)

private def box26365_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram147_right.bind (run row26365Orientation.signs 19 0xa754759354915391a7607560a4609340734091407420a086a076736470926092907296429042))).map Grid.toRows)
private def box26365_15_gram149_run0 : Option (Grid 12) := box26365_15_gram149_run0Rows.map Grid.ofRows
private theorem box26365_15_gram149_run0_eq : (box26365_15_gram147_right.bind (run row26365Orientation.signs 19 0xa754759354915391a7607560a4609340734091407420a086a076736470926092907296429042)) = box26365_15_gram149_run0 := by decide +kernel

private theorem box26365_15_gram149_run : box26365_15_gram147_right.bind (run row26365Orientation.signs 19 0xa754759354915391a7607560a4609340734091407420a086a076736470926092907296429042) = box26365_15_gram149_run0 :=
  box26365_15_gram149_run0_eq

def box26365_15_gram149 : Tree 12 := .close 19 0xa754759354915391a7607560a4609340734091407420a086a076736470926092907296429042
private theorem box26365_15_gram149_checked : box26365_15_gram149.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram147_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram149_run (by decide +kernel)

def box26365_15_gram147 : Tree 12 := .split 14 0xa043a821a321a386a276a16563942194659363929642764232402140 2 9 (-139455699174504) box26365_15_gram148 box26365_15_gram149
private theorem box26365_15_gram147_checked : box26365_15_gram147.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram146_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram147_run box26365_15_gram147_left_eq box26365_15_gram147_right_eq box26365_15_gram148_checked box26365_15_gram149_checked

private def box26365_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram146_right.bind (run row26365Orientation.signs 2 0x70427420))).map Grid.toRows)
private def box26365_15_gram150_run0 : Option (Grid 12) := box26365_15_gram150_run0Rows.map Grid.ofRows
private theorem box26365_15_gram150_run0_eq : (box26365_15_gram146_right.bind (run row26365Orientation.signs 2 0x70427420)) = box26365_15_gram150_run0 := by decide +kernel

private theorem box26365_15_gram150_run : box26365_15_gram146_right.bind (run row26365Orientation.signs 2 0x70427420) = box26365_15_gram150_run0 :=
  box26365_15_gram150_run0_eq

def box26365_15_gram150 : Tree 12 := .close 2 0x70427420
private theorem box26365_15_gram150_checked : box26365_15_gram150.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram146_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram150_run (by decide +kernel)

def box26365_15_gram146 : Tree 12 := .split 10 0xa041a1866194a8429140a2977492709290729642 2 4 (-109896036808968) box26365_15_gram147 box26365_15_gram150
private theorem box26365_15_gram146_checked : box26365_15_gram146.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram145_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram146_run box26365_15_gram146_left_eq box26365_15_gram146_right_eq box26365_15_gram147_checked box26365_15_gram150_checked

private def box26365_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram145_right.bind (run row26365Orientation.signs 18 0xa186a19561948143a84284323290a960964093409140a076769270926092907296429042))).map Grid.toRows)
private def box26365_15_gram151_run0 : Option (Grid 12) := box26365_15_gram151_run0Rows.map Grid.ofRows
private theorem box26365_15_gram151_run0_eq : (box26365_15_gram145_right.bind (run row26365Orientation.signs 18 0xa186a19561948143a84284323290a960964093409140a076769270926092907296429042)) = box26365_15_gram151_run0 := by decide +kernel

private theorem box26365_15_gram151_run : box26365_15_gram145_right.bind (run row26365Orientation.signs 18 0xa186a19561948143a84284323290a960964093409140a076769270926092907296429042) = box26365_15_gram151_run0 :=
  box26365_15_gram151_run0_eq

def box26365_15_gram151 : Tree 12 := .close 18 0xa186a19561948143a84284323290a960964093409140a076769270926092907296429042
private theorem box26365_15_gram151_checked : box26365_15_gram151.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram145_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram151_run (by decide +kernel)

def box26365_15_gram145 : Tree 12 := .split 12 0xa06190419130a1869072a842a297709290727042a2647492 2 9 (-136645972835506) box26365_15_gram146 box26365_15_gram151
private theorem box26365_15_gram145_checked : box26365_15_gram145.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram137_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram145_run box26365_15_gram145_left_eq box26365_15_gram145_right_eq box26365_15_gram146_checked box26365_15_gram151_checked

def box26365_15_gram137 : Tree 12 := .split 1 0x7492 2 4 (-113552515855432) box26365_15_gram138 box26365_15_gram145
private theorem box26365_15_gram137_checked : box26365_15_gram137.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram136_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram137_run box26365_15_gram137_left_eq box26365_15_gram137_right_eq box26365_15_gram138_checked box26365_15_gram145_checked

private def box26365_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram136_right.bind (run row26365Orientation.signs 15 0x907270929072634070966092907270629041a27652937692749296429132))).map Grid.toRows)
private def box26365_15_gram152_run0 : Option (Grid 12) := box26365_15_gram152_run0Rows.map Grid.ofRows
private theorem box26365_15_gram152_run0_eq : (box26365_15_gram136_right.bind (run row26365Orientation.signs 15 0x907270929072634070966092907270629041a27652937692749296429132)) = box26365_15_gram152_run0 := by decide +kernel

private theorem box26365_15_gram152_run : box26365_15_gram136_right.bind (run row26365Orientation.signs 15 0x907270929072634070966092907270629041a27652937692749296429132) = box26365_15_gram152_run0 :=
  box26365_15_gram152_run0_eq

private def box26365_15_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram152_run0 0 0 2 4 (-113552515855432) false).map Grid.toRows)
private def box26365_15_gram152_left : Option (Grid 12) := box26365_15_gram152_leftRows.map Grid.ofRows
private theorem box26365_15_gram152_left_eq : splitChild? row26365Orientation.signs box26365_15_gram152_run0 0 0 2 4 (-113552515855432) false = box26365_15_gram152_left := by decide +kernel

private def box26365_15_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram152_run0 0 0 2 4 (-113552515855432) true).map Grid.toRows)
private def box26365_15_gram152_right : Option (Grid 12) := box26365_15_gram152_rightRows.map Grid.ofRows
private theorem box26365_15_gram152_right_eq : splitChild? row26365Orientation.signs box26365_15_gram152_run0 0 0 2 4 (-113552515855432) true = box26365_15_gram152_right := by decide +kernel

private def box26365_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram152_left.bind (run row26365Orientation.signs 23 0xa251a1865293a8215321a165659352935321a276529376425321634063942194a264529374926092964232402140))).map Grid.toRows)
private def box26365_15_gram153_run0 : Option (Grid 12) := box26365_15_gram153_run0Rows.map Grid.ofRows
private theorem box26365_15_gram153_run0_eq : (box26365_15_gram152_left.bind (run row26365Orientation.signs 23 0xa251a1865293a8215321a165659352935321a276529376425321634063942194a264529374926092964232402140)) = box26365_15_gram153_run0 := by decide +kernel

private theorem box26365_15_gram153_run : box26365_15_gram152_left.bind (run row26365Orientation.signs 23 0xa251a1865293a8215321a165659352935321a276529376425321634063942194a264529374926092964232402140) = box26365_15_gram153_run0 :=
  box26365_15_gram153_run0_eq

private def box26365_15_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram153_run0 0 0 2 9 (-125407067479516) false).map Grid.toRows)
private def box26365_15_gram153_left : Option (Grid 12) := box26365_15_gram153_leftRows.map Grid.ofRows
private theorem box26365_15_gram153_left_eq : splitChild? row26365Orientation.signs box26365_15_gram153_run0 0 0 2 9 (-125407067479516) false = box26365_15_gram153_left := by decide +kernel

private def box26365_15_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram153_run0 0 0 2 9 (-125407067479516) true).map Grid.toRows)
private def box26365_15_gram153_right : Option (Grid 12) := box26365_15_gram153_rightRows.map Grid.ofRows
private theorem box26365_15_gram153_right_eq : splitChild? row26365Orientation.signs box26365_15_gram153_run0 0 0 2 9 (-125407067479516) true = box26365_15_gram153_right := by decide +kernel

private def box26365_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram153_left.bind (run row26365Orientation.signs 32 0x91a5a962a25191402140a297a186619421945293a9539042904191a5a395a962a251a386a186619493645293a821a32153219140a276219452937692639290729642))).map Grid.toRows)
private def box26365_15_gram154_run0 : Option (Grid 12) := box26365_15_gram154_run0Rows.map Grid.ofRows
private theorem box26365_15_gram154_run0_eq : (box26365_15_gram153_left.bind (run row26365Orientation.signs 32 0x91a5a962a25191402140a297a186619421945293a9539042904191a5a395a962a251a386a186619493645293a821a32153219140a276219452937692639290729642)) = box26365_15_gram154_run0 := by decide +kernel

private def box26365_15_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram154_run0.bind (run row26365Orientation.signs 1 0x91a5))).map Grid.toRows)
private def box26365_15_gram154_run32 : Option (Grid 12) := box26365_15_gram154_run32Rows.map Grid.ofRows
private theorem box26365_15_gram154_run32_eq : (box26365_15_gram154_run0.bind (run row26365Orientation.signs 1 0x91a5)) = box26365_15_gram154_run32 := by decide +kernel

private theorem box26365_15_gram154_run : box26365_15_gram153_left.bind (run row26365Orientation.signs 33 0x91a5a962a25191402140a297a186619421945293a9539042904191a5a395a962a251a386a186619493645293a821a32153219140a276219452937692639290729642) = box26365_15_gram154_run32 :=
  run_from_eq row26365Orientation.signs 32 1 0x91a5a962a25191402140a297a186619421945293a9539042904191a5a395a962a251a386a186619493645293a821a32153219140a276219452937692639290729642 box26365_15_gram154_run0_eq (box26365_15_gram154_run32_eq)

def box26365_15_gram154 : Tree 12 := .close 33 0x91a5a962a25191402140a297a186619421945293a9539042904191a5a395a962a251a386a186619493645293a821a32153219140a276219452937692639290729642
private theorem box26365_15_gram154_checked : box26365_15_gram154.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram153_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram154_run (by decide +kernel)

private def box26365_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram153_right.bind (run row26365Orientation.signs 32 0xa081a041a0318031a02181a6a386a186a395a1956194a962a251a18691a561945293a962a251a821a32153219140a186a2762194936452937692639296429042a821))).map Grid.toRows)
private def box26365_15_gram155_run0 : Option (Grid 12) := box26365_15_gram155_run0Rows.map Grid.ofRows
private theorem box26365_15_gram155_run0_eq : (box26365_15_gram153_right.bind (run row26365Orientation.signs 32 0xa081a041a0318031a02181a6a386a186a395a1956194a962a251a18691a561945293a962a251a821a32153219140a186a2762194936452937692639296429042a821)) = box26365_15_gram155_run0 := by decide +kernel

private def box26365_15_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram155_run0.bind (run row26365Orientation.signs 1 0xa081))).map Grid.toRows)
private def box26365_15_gram155_run32 : Option (Grid 12) := box26365_15_gram155_run32Rows.map Grid.ofRows
private theorem box26365_15_gram155_run32_eq : (box26365_15_gram155_run0.bind (run row26365Orientation.signs 1 0xa081)) = box26365_15_gram155_run32 := by decide +kernel

private theorem box26365_15_gram155_run : box26365_15_gram153_right.bind (run row26365Orientation.signs 33 0xa081a041a0318031a02181a6a386a186a395a1956194a962a251a18691a561945293a962a251a821a32153219140a186a2762194936452937692639296429042a821) = box26365_15_gram155_run32 :=
  run_from_eq row26365Orientation.signs 32 1 0xa081a041a0318031a02181a6a386a186a395a1956194a962a251a18691a561945293a962a251a821a32153219140a186a2762194936452937692639296429042a821 box26365_15_gram155_run0_eq (box26365_15_gram155_run32_eq)

def box26365_15_gram155 : Tree 12 := .close 33 0xa081a041a0318031a02181a6a386a186a395a1956194a962a251a18691a561945293a962a251a821a32153219140a186a2762194936452937692639296429042a821
private theorem box26365_15_gram155_checked : box26365_15_gram155.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram153_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram155_run (by decide +kernel)

def box26365_15_gram153 : Tree 12 := .split 23 0xa251a1865293a8215321a165659352935321a276529376425321634063942194a264529374926092964232402140 2 9 (-125407067479516) box26365_15_gram154 box26365_15_gram155
private theorem box26365_15_gram153_checked : box26365_15_gram153.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram152_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram153_run box26365_15_gram153_left_eq box26365_15_gram153_right_eq box26365_15_gram154_checked box26365_15_gram155_checked

private def box26365_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram152_right.bind (run row26365Orientation.signs 32 0xa794a953a462a352a742a25153213210a297a386a1865293a9538143a842a32153213290a960846093406340614021407420a386a186a1656394219465936092a842964290427042))).map Grid.toRows)
private def box26365_15_gram156_run0 : Option (Grid 12) := box26365_15_gram156_run0Rows.map Grid.ofRows
private theorem box26365_15_gram156_run0_eq : (box26365_15_gram152_right.bind (run row26365Orientation.signs 32 0xa794a953a462a352a742a25153213210a297a386a1865293a9538143a842a32153213290a960846093406340614021407420a386a186a1656394219465936092a842964290427042)) = box26365_15_gram156_run0 := by decide +kernel

private def box26365_15_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram156_run0.bind (run row26365Orientation.signs 4 0xa794a953a462a352))).map Grid.toRows)
private def box26365_15_gram156_run32 : Option (Grid 12) := box26365_15_gram156_run32Rows.map Grid.ofRows
private theorem box26365_15_gram156_run32_eq : (box26365_15_gram156_run0.bind (run row26365Orientation.signs 4 0xa794a953a462a352)) = box26365_15_gram156_run32 := by decide +kernel

private theorem box26365_15_gram156_run : box26365_15_gram152_right.bind (run row26365Orientation.signs 36 0xa794a953a462a352a742a25153213210a297a386a1865293a9538143a842a32153213290a960846093406340614021407420a386a186a1656394219465936092a842964290427042) = box26365_15_gram156_run32 :=
  run_from_eq row26365Orientation.signs 32 4 0xa794a953a462a352a742a25153213210a297a386a1865293a9538143a842a32153213290a960846093406340614021407420a386a186a1656394219465936092a842964290427042 box26365_15_gram156_run0_eq (box26365_15_gram156_run32_eq)

def box26365_15_gram156 : Tree 12 := .close 36 0xa794a953a462a352a742a25153213210a297a386a1865293a9538143a842a32153213290a960846093406340614021407420a386a186a1656394219465936092a842964290427042
private theorem box26365_15_gram156_checked : box26365_15_gram156.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram152_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram156_run (by decide +kernel)

def box26365_15_gram152 : Tree 12 := .split 15 0x907270929072634070966092907270629041a27652937692749296429132 2 4 (-113552515855432) box26365_15_gram153 box26365_15_gram156
private theorem box26365_15_gram152_checked : box26365_15_gram152.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram136_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram152_run box26365_15_gram152_left_eq box26365_15_gram152_right_eq box26365_15_gram153_checked box26365_15_gram156_checked

def box26365_15_gram136 : Tree 12 := .split 0 0x0 2 9 (-131026520157511) box26365_15_gram137 box26365_15_gram152
private theorem box26365_15_gram136_checked : box26365_15_gram136.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram130_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram136_run box26365_15_gram136_left_eq box26365_15_gram136_right_eq box26365_15_gram137_checked box26365_15_gram152_checked

def box26365_15_gram130 : Tree 12 := .split 0 0x0 2 4 (-120865473948360) box26365_15_gram131 box26365_15_gram136
theorem box26365_15_gram130_checked : box26365_15_gram130.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram130_run box26365_15_gram130_left_eq box26365_15_gram130_right_eq box26365_15_gram131_checked box26365_15_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
