module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12109_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12109_4_start : Option (Grid 12) := box12109_4_startRows.map Grid.ofRows
private theorem box12109_4_start_eq : (some (angleStart row12109Pattern row12109Cuts (205265626766245, 205635062673177))) = box12109_4_start := by decide +kernel

private def box12109_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_start.bind (run row12109Orientation.signs 4 0x321075b864979174))).map Grid.toRows)
private def box12109_4_gram0_run0 : Option (Grid 12) := box12109_4_gram0_run0Rows.map Grid.ofRows
private theorem box12109_4_gram0_run0_eq : (box12109_4_start.bind (run row12109Orientation.signs 4 0x321075b864979174)) = box12109_4_gram0_run0 := by decide +kernel

private theorem box12109_4_gram0_run : box12109_4_start.bind (run row12109Orientation.signs 4 0x321075b864979174) = box12109_4_gram0_run0 :=
  box12109_4_gram0_run0_eq

private def box12109_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram0_run0 0 0 2 8 (-111770001300544) false).map Grid.toRows)
private def box12109_4_gram0_left : Option (Grid 12) := box12109_4_gram0_leftRows.map Grid.ofRows
private theorem box12109_4_gram0_left_eq : splitChild? row12109Orientation.signs box12109_4_gram0_run0 0 0 2 8 (-111770001300544) false = box12109_4_gram0_left := by decide +kernel

private def box12109_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram0_run0 0 0 2 8 (-111770001300544) true).map Grid.toRows)
private def box12109_4_gram0_right : Option (Grid 12) := box12109_4_gram0_rightRows.map Grid.ofRows
private theorem box12109_4_gram0_right_eq : splitChild? row12109Orientation.signs box12109_4_gram0_run0 0 0 2 8 (-111770001300544) true = box12109_4_gram0_right := by decide +kernel

private def box12109_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram0_left.bind (run row12109Orientation.signs 3 0x72b6b2853280))).map Grid.toRows)
private def box12109_4_gram1_run0 : Option (Grid 12) := box12109_4_gram1_run0Rows.map Grid.ofRows
private theorem box12109_4_gram1_run0_eq : (box12109_4_gram0_left.bind (run row12109Orientation.signs 3 0x72b6b2853280)) = box12109_4_gram1_run0 := by decide +kernel

private theorem box12109_4_gram1_run : box12109_4_gram0_left.bind (run row12109Orientation.signs 3 0x72b6b2853280) = box12109_4_gram1_run0 :=
  box12109_4_gram1_run0_eq

private def box12109_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram1_run0 0 0 2 3 (77887043195766) false).map Grid.toRows)
private def box12109_4_gram1_left : Option (Grid 12) := box12109_4_gram1_leftRows.map Grid.ofRows
private theorem box12109_4_gram1_left_eq : splitChild? row12109Orientation.signs box12109_4_gram1_run0 0 0 2 3 (77887043195766) false = box12109_4_gram1_left := by decide +kernel

private def box12109_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram1_run0 0 0 2 3 (77887043195766) true).map Grid.toRows)
private def box12109_4_gram1_right : Option (Grid 12) := box12109_4_gram1_rightRows.map Grid.ofRows
private theorem box12109_4_gram1_right_eq : splitChild? row12109Orientation.signs box12109_4_gram1_run0 0 0 2 3 (77887043195766) true = box12109_4_gram1_right := by decide +kernel

private def box12109_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram1_left.bind (run row12109Orientation.signs 5 0x51a4a1327283a2532130))).map Grid.toRows)
private def box12109_4_gram2_run0 : Option (Grid 12) := box12109_4_gram2_run0Rows.map Grid.ofRows
private theorem box12109_4_gram2_run0_eq : (box12109_4_gram1_left.bind (run row12109Orientation.signs 5 0x51a4a1327283a2532130)) = box12109_4_gram2_run0 := by decide +kernel

private theorem box12109_4_gram2_run : box12109_4_gram1_left.bind (run row12109Orientation.signs 5 0x51a4a1327283a2532130) = box12109_4_gram2_run0 :=
  box12109_4_gram2_run0_eq

private def box12109_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram2_run0 0 0 2 8 (-158702531986861) false).map Grid.toRows)
private def box12109_4_gram2_left : Option (Grid 12) := box12109_4_gram2_leftRows.map Grid.ofRows
private theorem box12109_4_gram2_left_eq : splitChild? row12109Orientation.signs box12109_4_gram2_run0 0 0 2 8 (-158702531986861) false = box12109_4_gram2_left := by decide +kernel

private def box12109_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram2_run0 0 0 2 8 (-158702531986861) true).map Grid.toRows)
private def box12109_4_gram2_right : Option (Grid 12) := box12109_4_gram2_rightRows.map Grid.ofRows
private theorem box12109_4_gram2_right_eq : splitChild? row12109Orientation.signs box12109_4_gram2_run0 0 0 2 8 (-158702531986861) true = box12109_4_gram2_right := by decide +kernel

private def box12109_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram2_left.bind (run row12109Orientation.signs 1 0xb082))).map Grid.toRows)
private def box12109_4_gram3_run0 : Option (Grid 12) := box12109_4_gram3_run0Rows.map Grid.ofRows
private theorem box12109_4_gram3_run0_eq : (box12109_4_gram2_left.bind (run row12109Orientation.signs 1 0xb082)) = box12109_4_gram3_run0 := by decide +kernel

private theorem box12109_4_gram3_run : box12109_4_gram2_left.bind (run row12109Orientation.signs 1 0xb082) = box12109_4_gram3_run0 :=
  box12109_4_gram3_run0_eq

private def box12109_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram3_run0 0 0 2 3 (47895991561838) false).map Grid.toRows)
private def box12109_4_gram3_left : Option (Grid 12) := box12109_4_gram3_leftRows.map Grid.ofRows
private theorem box12109_4_gram3_left_eq : splitChild? row12109Orientation.signs box12109_4_gram3_run0 0 0 2 3 (47895991561838) false = box12109_4_gram3_left := by decide +kernel

private def box12109_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram3_run0 0 0 2 3 (47895991561838) true).map Grid.toRows)
private def box12109_4_gram3_right : Option (Grid 12) := box12109_4_gram3_rightRows.map Grid.ofRows
private theorem box12109_4_gram3_right_eq : splitChild? row12109Orientation.signs box12109_4_gram3_run0 0 0 2 3 (47895991561838) true = box12109_4_gram3_right := by decide +kernel

private def box12109_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram3_left.bind (run row12109Orientation.signs 32 0x30b1b031b321b120b1972197b296b195b095b1a491a4a194b4a2b9629562a132513292714271904190315098a9b751972197b296938591a4b962927190414031431095b8a9b791a4b962a132a9b7b296b96292714031219791a4a194a9b7b2964372b962a13292714297b29695829172b9629271421021977283a2532130))).map Grid.toRows)
private def box12109_4_gram4_run0 : Option (Grid 12) := box12109_4_gram4_run0Rows.map Grid.ofRows
private theorem box12109_4_gram4_run0_eq : (box12109_4_gram3_left.bind (run row12109Orientation.signs 32 0x30b1b031b321b120b1972197b296b195b095b1a491a4a194b4a2b9629562a132513292714271904190315098a9b751972197b296938591a4b962927190414031431095b8a9b791a4b962a132a9b7b296b96292714031219791a4a194a9b7b2964372b962a13292714297b29695829172b9629271421021977283a2532130)) = box12109_4_gram4_run0 := by decide +kernel

private def box12109_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram4_run0.bind (run row12109Orientation.signs 31 0x30b1b031b321b120b1972197b296b195b095b1a491a4a194b4a2b9629562a132513292714271904190315098a9b751972197b296938591a4b96292719041))).map Grid.toRows)
private def box12109_4_gram4_run32 : Option (Grid 12) := box12109_4_gram4_run32Rows.map Grid.ofRows
private theorem box12109_4_gram4_run32_eq : (box12109_4_gram4_run0.bind (run row12109Orientation.signs 31 0x30b1b031b321b120b1972197b296b195b095b1a491a4a194b4a2b9629562a132513292714271904190315098a9b751972197b296938591a4b96292719041)) = box12109_4_gram4_run32 := by decide +kernel

private theorem box12109_4_gram4_run : box12109_4_gram3_left.bind (run row12109Orientation.signs 63 0x30b1b031b321b120b1972197b296b195b095b1a491a4a194b4a2b9629562a132513292714271904190315098a9b751972197b296938591a4b962927190414031431095b8a9b791a4b962a132a9b7b296b96292714031219791a4a194a9b7b2964372b962a13292714297b29695829172b9629271421021977283a2532130) = box12109_4_gram4_run32 :=
  run_from_eq row12109Orientation.signs 32 31 0x30b1b031b321b120b1972197b296b195b095b1a491a4a194b4a2b9629562a132513292714271904190315098a9b751972197b296938591a4b962927190414031431095b8a9b791a4b962a132a9b7b296b96292714031219791a4a194a9b7b2964372b962a13292714297b29695829172b9629271421021977283a2532130 box12109_4_gram4_run0_eq (box12109_4_gram4_run32_eq)

def box12109_4_gram4 : Tree 12 := .close 63 0x30b1b031b321b120b1972197b296b195b095b1a491a4a194b4a2b9629562a132513292714271904190315098a9b751972197b296938591a4b962927190414031431095b8a9b791a4b962a132a9b7b296b96292714031219791a4a194a9b7b2964372b962a13292714297b29695829172b9629271421021977283a2532130
private theorem box12109_4_gram4_checked : box12109_4_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box12109_4_gram4_run (by decide +kernel)

private def box12109_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram3_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_4_gram5_run0 : Option (Grid 12) := box12109_4_gram5_run0Rows.map Grid.ofRows
private theorem box12109_4_gram5_run0_eq : (box12109_4_gram3_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_4_gram5_run0 := by decide +kernel

private theorem box12109_4_gram5_run : box12109_4_gram3_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_4_gram5_run0 :=
  box12109_4_gram5_run0_eq

def box12109_4_gram5 : Tree 12 := .close 1 0x8032
private theorem box12109_4_gram5_checked : box12109_4_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box12109_4_gram5_run (by decide +kernel)

def box12109_4_gram3 : Tree 12 := .split 1 0xb082 2 3 (47895991561838) box12109_4_gram4 box12109_4_gram5
private theorem box12109_4_gram3_checked : box12109_4_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_4_gram3_run box12109_4_gram3_left_eq box12109_4_gram3_right_eq box12109_4_gram4_checked box12109_4_gram5_checked

private def box12109_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram2_right.bind (run row12109Orientation.signs 4 0x92b672b6b2856582))).map Grid.toRows)
private def box12109_4_gram6_run0 : Option (Grid 12) := box12109_4_gram6_run0Rows.map Grid.ofRows
private theorem box12109_4_gram6_run0_eq : (box12109_4_gram2_right.bind (run row12109Orientation.signs 4 0x92b672b6b2856582)) = box12109_4_gram6_run0 := by decide +kernel

private theorem box12109_4_gram6_run : box12109_4_gram2_right.bind (run row12109Orientation.signs 4 0x92b672b6b2856582) = box12109_4_gram6_run0 :=
  box12109_4_gram6_run0_eq

private def box12109_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram6_run0 0 0 2 3 (47895991561838) false).map Grid.toRows)
private def box12109_4_gram6_left : Option (Grid 12) := box12109_4_gram6_leftRows.map Grid.ofRows
private theorem box12109_4_gram6_left_eq : splitChild? row12109Orientation.signs box12109_4_gram6_run0 0 0 2 3 (47895991561838) false = box12109_4_gram6_left := by decide +kernel

private def box12109_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram6_run0 0 0 2 3 (47895991561838) true).map Grid.toRows)
private def box12109_4_gram6_right : Option (Grid 12) := box12109_4_gram6_rightRows.map Grid.ofRows
private theorem box12109_4_gram6_right_eq : splitChild? row12109Orientation.signs box12109_4_gram6_run0 0 0 2 3 (47895991561838) true = box12109_4_gram6_right := by decide +kernel

private def box12109_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram6_left.bind (run row12109Orientation.signs 24 0xb9a4b472b9624271a9b74297b296b96272919271728591a475b995b8a9b7b962b29642969582a13292717283a2532130))).map Grid.toRows)
private def box12109_4_gram7_run0 : Option (Grid 12) := box12109_4_gram7_run0Rows.map Grid.ofRows
private theorem box12109_4_gram7_run0_eq : (box12109_4_gram6_left.bind (run row12109Orientation.signs 24 0xb9a4b472b9624271a9b74297b296b96272919271728591a475b995b8a9b7b962b29642969582a13292717283a2532130)) = box12109_4_gram7_run0 := by decide +kernel

private theorem box12109_4_gram7_run : box12109_4_gram6_left.bind (run row12109Orientation.signs 24 0xb9a4b472b9624271a9b74297b296b96272919271728591a475b995b8a9b7b962b29642969582a13292717283a2532130) = box12109_4_gram7_run0 :=
  box12109_4_gram7_run0_eq

def box12109_4_gram7 : Tree 12 := .close 24 0xb9a4b472b9624271a9b74297b296b96272919271728591a475b995b8a9b7b962b29642969582a13292717283a2532130
private theorem box12109_4_gram7_checked : box12109_4_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box12109_4_gram7_run (by decide +kernel)

private def box12109_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram6_right.bind (run row12109Orientation.signs 10 0x2196619461929172617261525132729192712130))).map Grid.toRows)
private def box12109_4_gram8_run0 : Option (Grid 12) := box12109_4_gram8_run0Rows.map Grid.ofRows
private theorem box12109_4_gram8_run0_eq : (box12109_4_gram6_right.bind (run row12109Orientation.signs 10 0x2196619461929172617261525132729192712130)) = box12109_4_gram8_run0 := by decide +kernel

private theorem box12109_4_gram8_run : box12109_4_gram6_right.bind (run row12109Orientation.signs 10 0x2196619461929172617261525132729192712130) = box12109_4_gram8_run0 :=
  box12109_4_gram8_run0_eq

def box12109_4_gram8 : Tree 12 := .close 10 0x2196619461929172617261525132729192712130
private theorem box12109_4_gram8_checked : box12109_4_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box12109_4_gram8_run (by decide +kernel)

def box12109_4_gram6 : Tree 12 := .split 4 0x92b672b6b2856582 2 3 (47895991561838) box12109_4_gram7 box12109_4_gram8
private theorem box12109_4_gram6_checked : box12109_4_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_4_gram6_run box12109_4_gram6_left_eq box12109_4_gram6_right_eq box12109_4_gram7_checked box12109_4_gram8_checked

def box12109_4_gram2 : Tree 12 := .split 5 0x51a4a1327283a2532130 2 8 (-158702531986861) box12109_4_gram3 box12109_4_gram6
private theorem box12109_4_gram2_checked : box12109_4_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_4_gram2_run box12109_4_gram2_left_eq box12109_4_gram2_right_eq box12109_4_gram3_checked box12109_4_gram6_checked

private def box12109_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram1_right.bind (run row12109Orientation.signs 8 0x3210219792b6b2857283827372912130))).map Grid.toRows)
private def box12109_4_gram9_run0 : Option (Grid 12) := box12109_4_gram9_run0Rows.map Grid.ofRows
private theorem box12109_4_gram9_run0_eq : (box12109_4_gram1_right.bind (run row12109Orientation.signs 8 0x3210219792b6b2857283827372912130)) = box12109_4_gram9_run0 := by decide +kernel

private theorem box12109_4_gram9_run : box12109_4_gram1_right.bind (run row12109Orientation.signs 8 0x3210219792b6b2857283827372912130) = box12109_4_gram9_run0 :=
  box12109_4_gram9_run0_eq

def box12109_4_gram9 : Tree 12 := .close 8 0x3210219792b6b2857283827372912130
private theorem box12109_4_gram9_checked : box12109_4_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_4_gram9_run (by decide +kernel)

def box12109_4_gram1 : Tree 12 := .split 3 0x72b6b2853280 2 3 (77887043195766) box12109_4_gram2 box12109_4_gram9
private theorem box12109_4_gram1_checked : box12109_4_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_4_gram1_run box12109_4_gram1_left_eq box12109_4_gram1_right_eq box12109_4_gram2_checked box12109_4_gram9_checked

private def box12109_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram0_right.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_4_gram10_run0 : Option (Grid 12) := box12109_4_gram10_run0Rows.map Grid.ofRows
private theorem box12109_4_gram10_run0_eq : (box12109_4_gram0_right.bind (run row12109Orientation.signs 1 0x7285)) = box12109_4_gram10_run0 := by decide +kernel

private theorem box12109_4_gram10_run : box12109_4_gram0_right.bind (run row12109Orientation.signs 1 0x7285) = box12109_4_gram10_run0 :=
  box12109_4_gram10_run0_eq

private def box12109_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram10_run0 0 0 2 3 (84267444142883) false).map Grid.toRows)
private def box12109_4_gram10_left : Option (Grid 12) := box12109_4_gram10_leftRows.map Grid.ofRows
private theorem box12109_4_gram10_left_eq : splitChild? row12109Orientation.signs box12109_4_gram10_run0 0 0 2 3 (84267444142883) false = box12109_4_gram10_left := by decide +kernel

private def box12109_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram10_run0 0 0 2 3 (84267444142883) true).map Grid.toRows)
private def box12109_4_gram10_right : Option (Grid 12) := box12109_4_gram10_rightRows.map Grid.ofRows
private theorem box12109_4_gram10_right_eq : splitChild? row12109Orientation.signs box12109_4_gram10_run0 0 0 2 3 (84267444142883) true = box12109_4_gram10_right := by decide +kernel

private def box12109_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram10_left.bind (run row12109Orientation.signs 6 0xa2539271a2b572a3b2532130))).map Grid.toRows)
private def box12109_4_gram11_run0 : Option (Grid 12) := box12109_4_gram11_run0Rows.map Grid.ofRows
private theorem box12109_4_gram11_run0_eq : (box12109_4_gram10_left.bind (run row12109Orientation.signs 6 0xa2539271a2b572a3b2532130)) = box12109_4_gram11_run0 := by decide +kernel

private theorem box12109_4_gram11_run : box12109_4_gram10_left.bind (run row12109Orientation.signs 6 0xa2539271a2b572a3b2532130) = box12109_4_gram11_run0 :=
  box12109_4_gram11_run0_eq

private def box12109_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram11_run0 0 0 2 8 (-64837470614227) false).map Grid.toRows)
private def box12109_4_gram11_left : Option (Grid 12) := box12109_4_gram11_leftRows.map Grid.ofRows
private theorem box12109_4_gram11_left_eq : splitChild? row12109Orientation.signs box12109_4_gram11_run0 0 0 2 8 (-64837470614227) false = box12109_4_gram11_left := by decide +kernel

private def box12109_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram11_run0 0 0 2 8 (-64837470614227) true).map Grid.toRows)
private def box12109_4_gram11_right : Option (Grid 12) := box12109_4_gram11_rightRows.map Grid.ofRows
private theorem box12109_4_gram11_right_eq : splitChild? row12109Orientation.signs box12109_4_gram11_run0 0 0 2 8 (-64837470614227) true = box12109_4_gram11_right := by decide +kernel

private def box12109_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram11_left.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_4_gram12_run0 : Option (Grid 12) := box12109_4_gram12_run0Rows.map Grid.ofRows
private theorem box12109_4_gram12_run0_eq : (box12109_4_gram11_left.bind (run row12109Orientation.signs 1 0x7285)) = box12109_4_gram12_run0 := by decide +kernel

private theorem box12109_4_gram12_run : box12109_4_gram11_left.bind (run row12109Orientation.signs 1 0x7285) = box12109_4_gram12_run0 :=
  box12109_4_gram12_run0_eq

private def box12109_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram12_run0 0 0 2 3 (51086192035396) false).map Grid.toRows)
private def box12109_4_gram12_left : Option (Grid 12) := box12109_4_gram12_leftRows.map Grid.ofRows
private theorem box12109_4_gram12_left_eq : splitChild? row12109Orientation.signs box12109_4_gram12_run0 0 0 2 3 (51086192035396) false = box12109_4_gram12_left := by decide +kernel

private def box12109_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_4_gram12_run0 0 0 2 3 (51086192035396) true).map Grid.toRows)
private def box12109_4_gram12_right : Option (Grid 12) := box12109_4_gram12_rightRows.map Grid.ofRows
private theorem box12109_4_gram12_right_eq : splitChild? row12109Orientation.signs box12109_4_gram12_run0 0 0 2 3 (51086192035396) true = box12109_4_gram12_right := by decide +kernel

private def box12109_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram12_left.bind (run row12109Orientation.signs 26 0xb296b2a3b98393b2b382b372b296b2a3b372b962b9a7b8a7a98792b6b296b285a832b9a7a987a387a832927172a37283a2532130))).map Grid.toRows)
private def box12109_4_gram13_run0 : Option (Grid 12) := box12109_4_gram13_run0Rows.map Grid.ofRows
private theorem box12109_4_gram13_run0_eq : (box12109_4_gram12_left.bind (run row12109Orientation.signs 26 0xb296b2a3b98393b2b382b372b296b2a3b372b962b9a7b8a7a98792b6b296b285a832b9a7a987a387a832927172a37283a2532130)) = box12109_4_gram13_run0 := by decide +kernel

private theorem box12109_4_gram13_run : box12109_4_gram12_left.bind (run row12109Orientation.signs 26 0xb296b2a3b98393b2b382b372b296b2a3b372b962b9a7b8a7a98792b6b296b285a832b9a7a987a387a832927172a37283a2532130) = box12109_4_gram13_run0 :=
  box12109_4_gram13_run0_eq

def box12109_4_gram13 : Tree 12 := .close 26 0xb296b2a3b98393b2b382b372b296b2a3b372b962b9a7b8a7a98792b6b296b285a832b9a7a987a387a832927172a37283a2532130
private theorem box12109_4_gram13_checked : box12109_4_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box12109_4_gram13_run (by decide +kernel)

private def box12109_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram12_right.bind (run row12109Orientation.signs 10 0x427142a742979271724142a74297729192712130))).map Grid.toRows)
private def box12109_4_gram14_run0 : Option (Grid 12) := box12109_4_gram14_run0Rows.map Grid.ofRows
private theorem box12109_4_gram14_run0_eq : (box12109_4_gram12_right.bind (run row12109Orientation.signs 10 0x427142a742979271724142a74297729192712130)) = box12109_4_gram14_run0 := by decide +kernel

private theorem box12109_4_gram14_run : box12109_4_gram12_right.bind (run row12109Orientation.signs 10 0x427142a742979271724142a74297729192712130) = box12109_4_gram14_run0 :=
  box12109_4_gram14_run0_eq

def box12109_4_gram14 : Tree 12 := .close 10 0x427142a742979271724142a74297729192712130
private theorem box12109_4_gram14_checked : box12109_4_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box12109_4_gram14_run (by decide +kernel)

def box12109_4_gram12 : Tree 12 := .split 1 0x7285 2 3 (51086192035396) box12109_4_gram13 box12109_4_gram14
private theorem box12109_4_gram12_checked : box12109_4_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box12109_4_gram12_run box12109_4_gram12_left_eq box12109_4_gram12_right_eq box12109_4_gram13_checked box12109_4_gram14_checked

private def box12109_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram11_right.bind (run row12109Orientation.signs 24 0xba83a873a3b8a8b7b387b8a3b382a832a3b8b296b8a3b253a253b382b9a7b8a7a387b296a982a832b9a7a387a982a832))).map Grid.toRows)
private def box12109_4_gram15_run0 : Option (Grid 12) := box12109_4_gram15_run0Rows.map Grid.ofRows
private theorem box12109_4_gram15_run0_eq : (box12109_4_gram11_right.bind (run row12109Orientation.signs 24 0xba83a873a3b8a8b7b387b8a3b382a832a3b8b296b8a3b253a253b382b9a7b8a7a387b296a982a832b9a7a387a982a832)) = box12109_4_gram15_run0 := by decide +kernel

private theorem box12109_4_gram15_run : box12109_4_gram11_right.bind (run row12109Orientation.signs 24 0xba83a873a3b8a8b7b387b8a3b382a832a3b8b296b8a3b253a253b382b9a7b8a7a387b296a982a832b9a7a387a982a832) = box12109_4_gram15_run0 :=
  box12109_4_gram15_run0_eq

def box12109_4_gram15 : Tree 12 := .close 24 0xba83a873a3b8a8b7b387b8a3b382a832a3b8b296b8a3b253a253b382b9a7b8a7a387b296a982a832b9a7a387a982a832
private theorem box12109_4_gram15_checked : box12109_4_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box12109_4_gram15_run (by decide +kernel)

def box12109_4_gram11 : Tree 12 := .split 6 0xa2539271a2b572a3b2532130 2 8 (-64837470614227) box12109_4_gram12 box12109_4_gram15
private theorem box12109_4_gram11_checked : box12109_4_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box12109_4_gram11_run box12109_4_gram11_left_eq box12109_4_gram11_right_eq box12109_4_gram12_checked box12109_4_gram15_checked

private def box12109_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_4_gram10_right.bind (run row12109Orientation.signs 17 0x42717241429772a3927172412130321042a7429772a3729192712130321072302130))).map Grid.toRows)
private def box12109_4_gram16_run0 : Option (Grid 12) := box12109_4_gram16_run0Rows.map Grid.ofRows
private theorem box12109_4_gram16_run0_eq : (box12109_4_gram10_right.bind (run row12109Orientation.signs 17 0x42717241429772a3927172412130321042a7429772a3729192712130321072302130)) = box12109_4_gram16_run0 := by decide +kernel

private theorem box12109_4_gram16_run : box12109_4_gram10_right.bind (run row12109Orientation.signs 17 0x42717241429772a3927172412130321042a7429772a3729192712130321072302130) = box12109_4_gram16_run0 :=
  box12109_4_gram16_run0_eq

def box12109_4_gram16 : Tree 12 := .close 17 0x42717241429772a3927172412130321042a7429772a3729192712130321072302130
private theorem box12109_4_gram16_checked : box12109_4_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box12109_4_gram16_run (by decide +kernel)

def box12109_4_gram10 : Tree 12 := .split 1 0x7285 2 3 (84267444142883) box12109_4_gram11 box12109_4_gram16
private theorem box12109_4_gram10_checked : box12109_4_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_4_gram10_run box12109_4_gram10_left_eq box12109_4_gram10_right_eq box12109_4_gram11_checked box12109_4_gram16_checked

def box12109_4_gram0 : Tree 12 := .split 4 0x321075b864979174 2 8 (-111770001300544) box12109_4_gram1 box12109_4_gram10
private theorem box12109_4_gram0_checked : box12109_4_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_4_start = true :=
  Tree.checkToFrom_split_eq box12109_4_gram0_run box12109_4_gram0_left_eq box12109_4_gram0_right_eq box12109_4_gram1_checked box12109_4_gram10_checked

def box12109_4 : CoherenceTree 12 := .box box12109_4_gram0

theorem box12109_4_checked : box12109_4.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12109_4_gram0)
    box12109_4_start_eq box12109_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
