module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26397 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26397_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26397Pattern row26397Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box26397_3_start : Option (Grid 12) := box26397_3_startRows.map Grid.ofRows
private theorem box26397_3_start_eq : (some (angleStart row26397Pattern row26397Cuts (204896190859312, 205265626766245))) = box26397_3_start := by decide +kernel

private def box26397_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_start.bind (run row26397Orientation.signs 5 0x95a39043526160313210))).map Grid.toRows)
private def box26397_3_gram0_run0 : Option (Grid 12) := box26397_3_gram0_run0Rows.map Grid.ofRows
private theorem box26397_3_gram0_run0_eq : (box26397_3_start.bind (run row26397Orientation.signs 5 0x95a39043526160313210)) = box26397_3_gram0_run0 := by decide +kernel

private theorem box26397_3_gram0_run : box26397_3_start.bind (run row26397Orientation.signs 5 0x95a39043526160313210) = box26397_3_gram0_run0 :=
  box26397_3_gram0_run0_eq

private def box26397_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram0_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box26397_3_gram0_left : Option (Grid 12) := box26397_3_gram0_leftRows.map Grid.ofRows
private theorem box26397_3_gram0_left_eq : splitChild? row26397Orientation.signs box26397_3_gram0_run0 0 0 4 7 (-111046945961444) false = box26397_3_gram0_left := by decide +kernel

private def box26397_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram0_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box26397_3_gram0_right : Option (Grid 12) := box26397_3_gram0_rightRows.map Grid.ofRows
private theorem box26397_3_gram0_right_eq : splitChild? row26397Orientation.signs box26397_3_gram0_run0 0 0 4 7 (-111046945961444) true = box26397_3_gram0_right := by decide +kernel

private theorem box26397_3_gram1_run : box26397_3_gram0_left.bind (run row26397Orientation.signs 0 0x0) = box26397_3_gram0_left :=
  run_from_zero row26397Orientation.signs 0 box26397_3_gram0_left

private def box26397_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram0_left 0 0 2 4 (-108592031202576) false).map Grid.toRows)
private def box26397_3_gram1_left : Option (Grid 12) := box26397_3_gram1_leftRows.map Grid.ofRows
private theorem box26397_3_gram1_left_eq : splitChild? row26397Orientation.signs box26397_3_gram0_left 0 0 2 4 (-108592031202576) false = box26397_3_gram1_left := by decide +kernel

private def box26397_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram0_left 0 0 2 4 (-108592031202576) true).map Grid.toRows)
private def box26397_3_gram1_right : Option (Grid 12) := box26397_3_gram1_rightRows.map Grid.ofRows
private theorem box26397_3_gram1_right_eq : splitChild? row26397Orientation.signs box26397_3_gram0_left 0 0 2 4 (-108592031202576) true = box26397_3_gram1_right := by decide +kernel

private def box26397_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram1_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_3_gram2_run0 : Option (Grid 12) := box26397_3_gram2_run0Rows.map Grid.ofRows
private theorem box26397_3_gram2_run0_eq : (box26397_3_gram1_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_3_gram2_run0 := by decide +kernel

private theorem box26397_3_gram2_run : box26397_3_gram1_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_3_gram2_run0 :=
  box26397_3_gram2_run0_eq

private def box26397_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram2_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box26397_3_gram2_left : Option (Grid 12) := box26397_3_gram2_leftRows.map Grid.ofRows
private theorem box26397_3_gram2_left_eq : splitChild? row26397Orientation.signs box26397_3_gram2_run0 0 0 4 7 (-158156286363845) false = box26397_3_gram2_left := by decide +kernel

private def box26397_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram2_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box26397_3_gram2_right : Option (Grid 12) := box26397_3_gram2_rightRows.map Grid.ofRows
private theorem box26397_3_gram2_right_eq : splitChild? row26397Orientation.signs box26397_3_gram2_run0 0 0 4 7 (-158156286363845) true = box26397_3_gram2_right := by decide +kernel

private def box26397_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_3_gram3_run0 : Option (Grid 12) := box26397_3_gram3_run0Rows.map Grid.ofRows
private theorem box26397_3_gram3_run0_eq : (box26397_3_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_3_gram3_run0 := by decide +kernel

private theorem box26397_3_gram3_run : box26397_3_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_3_gram3_run0 :=
  box26397_3_gram3_run0_eq

def box26397_3_gram3 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_3_gram3_checked : box26397_3_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram3_run (by decide +kernel)

private theorem box26397_3_gram4_run : box26397_3_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_3_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_3_gram2_right

private def box26397_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram2_right 0 0 2 4 (-147840222856660) false).map Grid.toRows)
private def box26397_3_gram4_left : Option (Grid 12) := box26397_3_gram4_leftRows.map Grid.ofRows
private theorem box26397_3_gram4_left_eq : splitChild? row26397Orientation.signs box26397_3_gram2_right 0 0 2 4 (-147840222856660) false = box26397_3_gram4_left := by decide +kernel

private def box26397_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram2_right 0 0 2 4 (-147840222856660) true).map Grid.toRows)
private def box26397_3_gram4_right : Option (Grid 12) := box26397_3_gram4_rightRows.map Grid.ofRows
private theorem box26397_3_gram4_right_eq : splitChild? row26397Orientation.signs box26397_3_gram2_right 0 0 2 4 (-147840222856660) true = box26397_3_gram4_right := by decide +kernel

private def box26397_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_3_gram5_run0 : Option (Grid 12) := box26397_3_gram5_run0Rows.map Grid.ofRows
private theorem box26397_3_gram5_run0_eq : (box26397_3_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_3_gram5_run0 := by decide +kernel

private theorem box26397_3_gram5_run : box26397_3_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_3_gram5_run0 :=
  box26397_3_gram5_run0_eq

def box26397_3_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_3_gram5_checked : box26397_3_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram5_run (by decide +kernel)

private def box26397_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram4_right.bind (run row26397Orientation.signs 6 0x543271945293913263409274))).map Grid.toRows)
private def box26397_3_gram6_run0 : Option (Grid 12) := box26397_3_gram6_run0Rows.map Grid.ofRows
private theorem box26397_3_gram6_run0_eq : (box26397_3_gram4_right.bind (run row26397Orientation.signs 6 0x543271945293913263409274)) = box26397_3_gram6_run0 := by decide +kernel

private theorem box26397_3_gram6_run : box26397_3_gram4_right.bind (run row26397Orientation.signs 6 0x543271945293913263409274) = box26397_3_gram6_run0 :=
  box26397_3_gram6_run0_eq

private def box26397_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram6_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box26397_3_gram6_left : Option (Grid 12) := box26397_3_gram6_leftRows.map Grid.ofRows
private theorem box26397_3_gram6_left_eq : splitChild? row26397Orientation.signs box26397_3_gram6_run0 0 0 4 7 (-134601616162645) false = box26397_3_gram6_left := by decide +kernel

private def box26397_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram6_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box26397_3_gram6_right : Option (Grid 12) := box26397_3_gram6_rightRows.map Grid.ofRows
private theorem box26397_3_gram6_right_eq : splitChild? row26397Orientation.signs box26397_3_gram6_run0 0 0 4 7 (-134601616162645) true = box26397_3_gram6_right := by decide +kernel

private def box26397_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram6_left.bind (run row26397Orientation.signs 31 0x7495759495327532329054b7b497b9a5ba85b97585747364759352939253904295327532634073a97594639432946094a784758496749274736476428471))).map Grid.toRows)
private def box26397_3_gram7_run0 : Option (Grid 12) := box26397_3_gram7_run0Rows.map Grid.ofRows
private theorem box26397_3_gram7_run0_eq : (box26397_3_gram6_left.bind (run row26397Orientation.signs 31 0x7495759495327532329054b7b497b9a5ba85b97585747364759352939253904295327532634073a97594639432946094a784758496749274736476428471)) = box26397_3_gram7_run0 := by decide +kernel

private theorem box26397_3_gram7_run : box26397_3_gram6_left.bind (run row26397Orientation.signs 31 0x7495759495327532329054b7b497b9a5ba85b97585747364759352939253904295327532634073a97594639432946094a784758496749274736476428471) = box26397_3_gram7_run0 :=
  box26397_3_gram7_run0_eq

def box26397_3_gram7 : Tree 12 := .close 31 0x7495759495327532329054b7b497b9a5ba85b97585747364759352939253904295327532634073a97594639432946094a784758496749274736476428471
private theorem box26397_3_gram7_checked : box26397_3_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram7_run (by decide +kernel)

private def box26397_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram6_right.bind (run row26397Orientation.signs 29 0xb1757594736492536092753296406340541054329041b16571947094758473649164529350939253609290428471639471949674927471647642))).map Grid.toRows)
private def box26397_3_gram8_run0 : Option (Grid 12) := box26397_3_gram8_run0Rows.map Grid.ofRows
private theorem box26397_3_gram8_run0_eq : (box26397_3_gram6_right.bind (run row26397Orientation.signs 29 0xb1757594736492536092753296406340541054329041b16571947094758473649164529350939253609290428471639471949674927471647642)) = box26397_3_gram8_run0 := by decide +kernel

private theorem box26397_3_gram8_run : box26397_3_gram6_right.bind (run row26397Orientation.signs 29 0xb1757594736492536092753296406340541054329041b16571947094758473649164529350939253609290428471639471949674927471647642) = box26397_3_gram8_run0 :=
  box26397_3_gram8_run0_eq

private def box26397_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram8_run0 0 0 2 4 (-128216127029618) false).map Grid.toRows)
private def box26397_3_gram8_left : Option (Grid 12) := box26397_3_gram8_leftRows.map Grid.ofRows
private theorem box26397_3_gram8_left_eq : splitChild? row26397Orientation.signs box26397_3_gram8_run0 0 0 2 4 (-128216127029618) false = box26397_3_gram8_left := by decide +kernel

private def box26397_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram8_run0 0 0 2 4 (-128216127029618) true).map Grid.toRows)
private def box26397_3_gram8_right : Option (Grid 12) := box26397_3_gram8_rightRows.map Grid.ofRows
private theorem box26397_3_gram8_right_eq : splitChild? row26397Orientation.signs box26397_3_gram8_run0 0 0 2 4 (-128216127029618) true = box26397_3_gram8_right := by decide +kernel

private def box26397_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram8_left.bind (run row26397Orientation.signs 18 0xb9519140b976b176b9749674b962b4627642904295327132b261b2517321924032402140))).map Grid.toRows)
private def box26397_3_gram9_run0 : Option (Grid 12) := box26397_3_gram9_run0Rows.map Grid.ofRows
private theorem box26397_3_gram9_run0_eq : (box26397_3_gram8_left.bind (run row26397Orientation.signs 18 0xb9519140b976b176b9749674b962b4627642904295327132b261b2517321924032402140)) = box26397_3_gram9_run0 := by decide +kernel

private theorem box26397_3_gram9_run : box26397_3_gram8_left.bind (run row26397Orientation.signs 18 0xb9519140b976b176b9749674b962b4627642904295327132b261b2517321924032402140) = box26397_3_gram9_run0 :=
  box26397_3_gram9_run0_eq

def box26397_3_gram9 : Tree 12 := .close 18 0xb9519140b976b176b9749674b962b4627642904295327132b261b2517321924032402140
private theorem box26397_3_gram9_checked : box26397_3_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram9_run (by decide +kernel)

private def box26397_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram8_right.bind (run row26397Orientation.signs 32 0xb294b26492a3a253b462b261b2513240614021403210b497b9a5b17571942194a2935293ba73b9626042953275329132b251329071609076b375b1752194967492747364716475939253607276427042753232906340))).map Grid.toRows)
private def box26397_3_gram10_run0 : Option (Grid 12) := box26397_3_gram10_run0Rows.map Grid.ofRows
private theorem box26397_3_gram10_run0_eq : (box26397_3_gram8_right.bind (run row26397Orientation.signs 32 0xb294b26492a3a253b462b261b2513240614021403210b497b9a5b17571942194a2935293ba73b9626042953275329132b251329071609076b375b1752194967492747364716475939253607276427042753232906340)) = box26397_3_gram10_run0 := by decide +kernel

private def box26397_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram10_run0.bind (run row26397Orientation.signs 11 0xb294b26492a3a253b462b261b2513240614021403210))).map Grid.toRows)
private def box26397_3_gram10_run32 : Option (Grid 12) := box26397_3_gram10_run32Rows.map Grid.ofRows
private theorem box26397_3_gram10_run32_eq : (box26397_3_gram10_run0.bind (run row26397Orientation.signs 11 0xb294b26492a3a253b462b261b2513240614021403210)) = box26397_3_gram10_run32 := by decide +kernel

private theorem box26397_3_gram10_run : box26397_3_gram8_right.bind (run row26397Orientation.signs 43 0xb294b26492a3a253b462b261b2513240614021403210b497b9a5b17571942194a2935293ba73b9626042953275329132b251329071609076b375b1752194967492747364716475939253607276427042753232906340) = box26397_3_gram10_run32 :=
  run_from_eq row26397Orientation.signs 32 11 0xb294b26492a3a253b462b261b2513240614021403210b497b9a5b17571942194a2935293ba73b9626042953275329132b251329071609076b375b1752194967492747364716475939253607276427042753232906340 box26397_3_gram10_run0_eq (box26397_3_gram10_run32_eq)

def box26397_3_gram10 : Tree 12 := .close 43 0xb294b26492a3a253b462b261b2513240614021403210b497b9a5b17571942194a2935293ba73b9626042953275329132b251329071609076b375b1752194967492747364716475939253607276427042753232906340
private theorem box26397_3_gram10_checked : box26397_3_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_3_gram10_run (by decide +kernel)

def box26397_3_gram8 : Tree 12 := .split 29 0xb1757594736492536092753296406340541054329041b16571947094758473649164529350939253609290428471639471949674927471647642 2 4 (-128216127029618) box26397_3_gram9 box26397_3_gram10
private theorem box26397_3_gram8_checked : box26397_3_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram8_run box26397_3_gram8_left_eq box26397_3_gram8_right_eq box26397_3_gram9_checked box26397_3_gram10_checked

def box26397_3_gram6 : Tree 12 := .split 6 0x543271945293913263409274 4 7 (-134601616162645) box26397_3_gram7 box26397_3_gram8
private theorem box26397_3_gram6_checked : box26397_3_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram6_run box26397_3_gram6_left_eq box26397_3_gram6_right_eq box26397_3_gram7_checked box26397_3_gram8_checked

def box26397_3_gram4 : Tree 12 := .split 0 0x0 2 4 (-147840222856660) box26397_3_gram5 box26397_3_gram6
private theorem box26397_3_gram4_checked : box26397_3_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram4_run box26397_3_gram4_left_eq box26397_3_gram4_right_eq box26397_3_gram5_checked box26397_3_gram6_checked

def box26397_3_gram2 : Tree 12 := .split 2 0x32402140 4 7 (-158156286363845) box26397_3_gram3 box26397_3_gram4
private theorem box26397_3_gram2_checked : box26397_3_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_3_gram2_run box26397_3_gram2_left_eq box26397_3_gram2_right_eq box26397_3_gram3_checked box26397_3_gram4_checked

private theorem box26397_3_gram11_run : box26397_3_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_3_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_3_gram1_right

private def box26397_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram1_right 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box26397_3_gram11_left : Option (Grid 12) := box26397_3_gram11_leftRows.map Grid.ofRows
private theorem box26397_3_gram11_left_eq : splitChild? row26397Orientation.signs box26397_3_gram1_right 0 0 4 7 (-158156286363845) false = box26397_3_gram11_left := by decide +kernel

private def box26397_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram1_right 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box26397_3_gram11_right : Option (Grid 12) := box26397_3_gram11_rightRows.map Grid.ofRows
private theorem box26397_3_gram11_right_eq : splitChild? row26397Orientation.signs box26397_3_gram1_right 0 0 4 7 (-158156286363845) true = box26397_3_gram11_right := by decide +kernel

private def box26397_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_3_gram12_run0 : Option (Grid 12) := box26397_3_gram12_run0Rows.map Grid.ofRows
private theorem box26397_3_gram12_run0_eq : (box26397_3_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_3_gram12_run0 := by decide +kernel

private theorem box26397_3_gram12_run : box26397_3_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_3_gram12_run0 :=
  box26397_3_gram12_run0_eq

def box26397_3_gram12 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_3_gram12_checked : box26397_3_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram12_run (by decide +kernel)

private def box26397_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram11_right.bind (run row26397Orientation.signs 1 0x9674))).map Grid.toRows)
private def box26397_3_gram13_run0 : Option (Grid 12) := box26397_3_gram13_run0Rows.map Grid.ofRows
private theorem box26397_3_gram13_run0_eq : (box26397_3_gram11_right.bind (run row26397Orientation.signs 1 0x9674)) = box26397_3_gram13_run0 := by decide +kernel

private theorem box26397_3_gram13_run : box26397_3_gram11_right.bind (run row26397Orientation.signs 1 0x9674) = box26397_3_gram13_run0 :=
  box26397_3_gram13_run0_eq

private def box26397_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram13_run0 0 0 2 4 (-62710148179609) false).map Grid.toRows)
private def box26397_3_gram13_left : Option (Grid 12) := box26397_3_gram13_leftRows.map Grid.ofRows
private theorem box26397_3_gram13_left_eq : splitChild? row26397Orientation.signs box26397_3_gram13_run0 0 0 2 4 (-62710148179609) false = box26397_3_gram13_left := by decide +kernel

private def box26397_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram13_run0 0 0 2 4 (-62710148179609) true).map Grid.toRows)
private def box26397_3_gram13_right : Option (Grid 12) := box26397_3_gram13_rightRows.map Grid.ofRows
private theorem box26397_3_gram13_right_eq : splitChild? row26397Orientation.signs box26397_3_gram13_run0 0 0 2 4 (-62710148179609) true = box26397_3_gram13_right := by decide +kernel

private theorem box26397_3_gram14_run : box26397_3_gram13_left.bind (run row26397Orientation.signs 0 0x0) = box26397_3_gram13_left :=
  run_from_zero row26397Orientation.signs 0 box26397_3_gram13_left

private def box26397_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram13_left 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box26397_3_gram14_left : Option (Grid 12) := box26397_3_gram14_leftRows.map Grid.ofRows
private theorem box26397_3_gram14_left_eq : splitChild? row26397Orientation.signs box26397_3_gram13_left 0 0 4 7 (-134601616162645) false = box26397_3_gram14_left := by decide +kernel

private def box26397_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram13_left 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box26397_3_gram14_right : Option (Grid 12) := box26397_3_gram14_rightRows.map Grid.ofRows
private theorem box26397_3_gram14_right_eq : splitChild? row26397Orientation.signs box26397_3_gram13_left 0 0 4 7 (-134601616162645) true = box26397_3_gram14_right := by decide +kernel

private def box26397_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram14_left.bind (run row26397Orientation.signs 14 0x40212140213032102194925391323290213032955293906232949274))).map Grid.toRows)
private def box26397_3_gram15_run0 : Option (Grid 12) := box26397_3_gram15_run0Rows.map Grid.ofRows
private theorem box26397_3_gram15_run0_eq : (box26397_3_gram14_left.bind (run row26397Orientation.signs 14 0x40212140213032102194925391323290213032955293906232949274)) = box26397_3_gram15_run0 := by decide +kernel

private theorem box26397_3_gram15_run : box26397_3_gram14_left.bind (run row26397Orientation.signs 14 0x40212140213032102194925391323290213032955293906232949274) = box26397_3_gram15_run0 :=
  box26397_3_gram15_run0_eq

def box26397_3_gram15 : Tree 12 := .close 14 0x40212140213032102194925391323290213032955293906232949274
private theorem box26397_3_gram15_checked : box26397_3_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram15_run (by decide +kernel)

private def box26397_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram14_right.bind (run row26397Orientation.signs 32 0xb462b261b2512140b4974297b9a5b975b175719492a375935293ba73a25395327532913271323240712032102194a2935293925391322130736432646340604263106072704270947064529360929042967492747642))).map Grid.toRows)
private def box26397_3_gram16_run0 : Option (Grid 12) := box26397_3_gram16_run0Rows.map Grid.ofRows
private theorem box26397_3_gram16_run0_eq : (box26397_3_gram14_right.bind (run row26397Orientation.signs 32 0xb462b261b2512140b4974297b9a5b975b175719492a375935293ba73a25395327532913271323240712032102194a2935293925391322130736432646340604263106072704270947064529360929042967492747642)) = box26397_3_gram16_run0 := by decide +kernel

private def box26397_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram16_run0.bind (run row26397Orientation.signs 11 0xb462b261b2512140b4974297b9a5b975b175719492a3))).map Grid.toRows)
private def box26397_3_gram16_run32 : Option (Grid 12) := box26397_3_gram16_run32Rows.map Grid.ofRows
private theorem box26397_3_gram16_run32_eq : (box26397_3_gram16_run0.bind (run row26397Orientation.signs 11 0xb462b261b2512140b4974297b9a5b975b175719492a3)) = box26397_3_gram16_run32 := by decide +kernel

private theorem box26397_3_gram16_run : box26397_3_gram14_right.bind (run row26397Orientation.signs 43 0xb462b261b2512140b4974297b9a5b975b175719492a375935293ba73a25395327532913271323240712032102194a2935293925391322130736432646340604263106072704270947064529360929042967492747642) = box26397_3_gram16_run32 :=
  run_from_eq row26397Orientation.signs 32 11 0xb462b261b2512140b4974297b9a5b975b175719492a375935293ba73a25395327532913271323240712032102194a2935293925391322130736432646340604263106072704270947064529360929042967492747642 box26397_3_gram16_run0_eq (box26397_3_gram16_run32_eq)

def box26397_3_gram16 : Tree 12 := .close 43 0xb462b261b2512140b4974297b9a5b975b175719492a375935293ba73a25395327532913271323240712032102194a2935293925391322130736432646340604263106072704270947064529360929042967492747642
private theorem box26397_3_gram16_checked : box26397_3_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box26397_3_gram16_run (by decide +kernel)

def box26397_3_gram14 : Tree 12 := .split 0 0x0 4 7 (-134601616162645) box26397_3_gram15 box26397_3_gram16
private theorem box26397_3_gram14_checked : box26397_3_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_3_gram14_run box26397_3_gram14_left_eq box26397_3_gram14_right_eq box26397_3_gram15_checked box26397_3_gram16_checked

private def box26397_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram13_right.bind (run row26397Orientation.signs 10 0x4297925332403290321090622160964090429274))).map Grid.toRows)
private def box26397_3_gram17_run0 : Option (Grid 12) := box26397_3_gram17_run0Rows.map Grid.ofRows
private theorem box26397_3_gram17_run0_eq : (box26397_3_gram13_right.bind (run row26397Orientation.signs 10 0x4297925332403290321090622160964090429274)) = box26397_3_gram17_run0 := by decide +kernel

private theorem box26397_3_gram17_run : box26397_3_gram13_right.bind (run row26397Orientation.signs 10 0x4297925332403290321090622160964090429274) = box26397_3_gram17_run0 :=
  box26397_3_gram17_run0_eq

def box26397_3_gram17 : Tree 12 := .close 10 0x4297925332403290321090622160964090429274
private theorem box26397_3_gram17_checked : box26397_3_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box26397_3_gram17_run (by decide +kernel)

def box26397_3_gram13 : Tree 12 := .split 1 0x9674 2 4 (-62710148179609) box26397_3_gram14 box26397_3_gram17
private theorem box26397_3_gram13_checked : box26397_3_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram13_run box26397_3_gram13_left_eq box26397_3_gram13_right_eq box26397_3_gram14_checked box26397_3_gram17_checked

def box26397_3_gram11 : Tree 12 := .split 0 0x0 4 7 (-158156286363845) box26397_3_gram12 box26397_3_gram13
private theorem box26397_3_gram11_checked : box26397_3_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram11_run box26397_3_gram11_left_eq box26397_3_gram11_right_eq box26397_3_gram12_checked box26397_3_gram13_checked

def box26397_3_gram1 : Tree 12 := .split 0 0x0 2 4 (-108592031202576) box26397_3_gram2 box26397_3_gram11
private theorem box26397_3_gram1_checked : box26397_3_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_3_gram1_run box26397_3_gram1_left_eq box26397_3_gram1_right_eq box26397_3_gram2_checked box26397_3_gram11_checked

private theorem box26397_3_gram18_run : box26397_3_gram0_right.bind (run row26397Orientation.signs 0 0x0) = box26397_3_gram0_right :=
  run_from_zero row26397Orientation.signs 0 box26397_3_gram0_right

private def box26397_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram0_right 0 0 2 4 (-108592031202576) false).map Grid.toRows)
private def box26397_3_gram18_left : Option (Grid 12) := box26397_3_gram18_leftRows.map Grid.ofRows
private theorem box26397_3_gram18_left_eq : splitChild? row26397Orientation.signs box26397_3_gram0_right 0 0 2 4 (-108592031202576) false = box26397_3_gram18_left := by decide +kernel

private def box26397_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram0_right 0 0 2 4 (-108592031202576) true).map Grid.toRows)
private def box26397_3_gram18_right : Option (Grid 12) := box26397_3_gram18_rightRows.map Grid.ofRows
private theorem box26397_3_gram18_right_eq : splitChild? row26397Orientation.signs box26397_3_gram0_right 0 0 2 4 (-108592031202576) true = box26397_3_gram18_right := by decide +kernel

private def box26397_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram18_left.bind (run row26397Orientation.signs 1 0x2140))).map Grid.toRows)
private def box26397_3_gram19_run0 : Option (Grid 12) := box26397_3_gram19_run0Rows.map Grid.ofRows
private theorem box26397_3_gram19_run0_eq : (box26397_3_gram18_left.bind (run row26397Orientation.signs 1 0x2140)) = box26397_3_gram19_run0 := by decide +kernel

private theorem box26397_3_gram19_run : box26397_3_gram18_left.bind (run row26397Orientation.signs 1 0x2140) = box26397_3_gram19_run0 :=
  box26397_3_gram19_run0_eq

private def box26397_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram19_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box26397_3_gram19_left : Option (Grid 12) := box26397_3_gram19_leftRows.map Grid.ofRows
private theorem box26397_3_gram19_left_eq : splitChild? row26397Orientation.signs box26397_3_gram19_run0 0 0 4 7 (-63937605559043) false = box26397_3_gram19_left := by decide +kernel

private def box26397_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram19_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box26397_3_gram19_right : Option (Grid 12) := box26397_3_gram19_rightRows.map Grid.ofRows
private theorem box26397_3_gram19_right_eq : splitChild? row26397Orientation.signs box26397_3_gram19_run0 0 0 4 7 (-63937605559043) true = box26397_3_gram19_right := by decide +kernel

private theorem box26397_3_gram20_run : box26397_3_gram19_left.bind (run row26397Orientation.signs 0 0x0) = box26397_3_gram19_left :=
  run_from_zero row26397Orientation.signs 0 box26397_3_gram19_left

private def box26397_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram19_left 0 0 2 4 (-147840222856660) false).map Grid.toRows)
private def box26397_3_gram20_left : Option (Grid 12) := box26397_3_gram20_leftRows.map Grid.ofRows
private theorem box26397_3_gram20_left_eq : splitChild? row26397Orientation.signs box26397_3_gram19_left 0 0 2 4 (-147840222856660) false = box26397_3_gram20_left := by decide +kernel

private def box26397_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram19_left 0 0 2 4 (-147840222856660) true).map Grid.toRows)
private def box26397_3_gram20_right : Option (Grid 12) := box26397_3_gram20_rightRows.map Grid.ofRows
private theorem box26397_3_gram20_right_eq : splitChild? row26397Orientation.signs box26397_3_gram19_left 0 0 2 4 (-147840222856660) true = box26397_3_gram20_right := by decide +kernel

private def box26397_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram20_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_3_gram21_run0 : Option (Grid 12) := box26397_3_gram21_run0Rows.map Grid.ofRows
private theorem box26397_3_gram21_run0_eq : (box26397_3_gram20_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_3_gram21_run0 := by decide +kernel

private theorem box26397_3_gram21_run : box26397_3_gram20_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_3_gram21_run0 :=
  box26397_3_gram21_run0_eq

def box26397_3_gram21 : Tree 12 := .close 1 0x4120
private theorem box26397_3_gram21_checked : box26397_3_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram21_run (by decide +kernel)

private def box26397_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram20_right.bind (run row26397Orientation.signs 1 0x7042))).map Grid.toRows)
private def box26397_3_gram22_run0 : Option (Grid 12) := box26397_3_gram22_run0Rows.map Grid.ofRows
private theorem box26397_3_gram22_run0_eq : (box26397_3_gram20_right.bind (run row26397Orientation.signs 1 0x7042)) = box26397_3_gram22_run0 := by decide +kernel

private theorem box26397_3_gram22_run : box26397_3_gram20_right.bind (run row26397Orientation.signs 1 0x7042) = box26397_3_gram22_run0 :=
  box26397_3_gram22_run0_eq

private def box26397_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram22_run0 0 0 4 7 (-87492275760244) false).map Grid.toRows)
private def box26397_3_gram22_left : Option (Grid 12) := box26397_3_gram22_leftRows.map Grid.ofRows
private theorem box26397_3_gram22_left_eq : splitChild? row26397Orientation.signs box26397_3_gram22_run0 0 0 4 7 (-87492275760244) false = box26397_3_gram22_left := by decide +kernel

private def box26397_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram22_run0 0 0 4 7 (-87492275760244) true).map Grid.toRows)
private def box26397_3_gram22_right : Option (Grid 12) := box26397_3_gram22_rightRows.map Grid.ofRows
private theorem box26397_3_gram22_right_eq : splitChild? row26397Orientation.signs box26397_3_gram22_run0 0 0 4 7 (-87492275760244) true = box26397_3_gram22_right := by decide +kernel

private def box26397_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram22_left.bind (run row26397Orientation.signs 9 0xb1657194709491649064a297967492747642))).map Grid.toRows)
private def box26397_3_gram23_run0 : Option (Grid 12) := box26397_3_gram23_run0Rows.map Grid.ofRows
private theorem box26397_3_gram23_run0_eq : (box26397_3_gram22_left.bind (run row26397Orientation.signs 9 0xb1657194709491649064a297967492747642)) = box26397_3_gram23_run0 := by decide +kernel

private theorem box26397_3_gram23_run : box26397_3_gram22_left.bind (run row26397Orientation.signs 9 0xb1657194709491649064a297967492747642) = box26397_3_gram23_run0 :=
  box26397_3_gram23_run0_eq

private def box26397_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram23_run0 0 0 2 4 (-128216127029618) false).map Grid.toRows)
private def box26397_3_gram23_left : Option (Grid 12) := box26397_3_gram23_leftRows.map Grid.ofRows
private theorem box26397_3_gram23_left_eq : splitChild? row26397Orientation.signs box26397_3_gram23_run0 0 0 2 4 (-128216127029618) false = box26397_3_gram23_left := by decide +kernel

private def box26397_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram23_run0 0 0 2 4 (-128216127029618) true).map Grid.toRows)
private def box26397_3_gram23_right : Option (Grid 12) := box26397_3_gram23_rightRows.map Grid.ofRows
private theorem box26397_3_gram23_right_eq : splitChild? row26397Orientation.signs box26397_3_gram23_run0 0 0 2 4 (-128216127029618) true = box26397_3_gram23_right := by decide +kernel

private def box26397_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram23_left.bind (run row26397Orientation.signs 8 0x61b565936340b1766094967471647642))).map Grid.toRows)
private def box26397_3_gram24_run0 : Option (Grid 12) := box26397_3_gram24_run0Rows.map Grid.ofRows
private theorem box26397_3_gram24_run0_eq : (box26397_3_gram23_left.bind (run row26397Orientation.signs 8 0x61b565936340b1766094967471647642)) = box26397_3_gram24_run0 := by decide +kernel

private theorem box26397_3_gram24_run : box26397_3_gram23_left.bind (run row26397Orientation.signs 8 0x61b565936340b1766094967471647642) = box26397_3_gram24_run0 :=
  box26397_3_gram24_run0_eq

def box26397_3_gram24 : Tree 12 := .close 8 0x61b565936340b1766094967471647642
private theorem box26397_3_gram24_checked : box26397_3_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram24_run (by decide +kernel)

private def box26397_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram23_right.bind (run row26397Orientation.signs 32 0xb096b076b9a5b095b0945094b084ba74b9749074b964a7538043704295327532a4328432543275818271b061b951324091407120321084b7b476b176b16571942194709473646593a29352936092907295329132b47163407120321021946094967492747642))).map Grid.toRows)
private def box26397_3_gram25_run0 : Option (Grid 12) := box26397_3_gram25_run0Rows.map Grid.ofRows
private theorem box26397_3_gram25_run0_eq : (box26397_3_gram23_right.bind (run row26397Orientation.signs 32 0xb096b076b9a5b095b0945094b084ba74b9749074b964a7538043704295327532a4328432543275818271b061b951324091407120321084b7b476b176b16571942194709473646593a29352936092907295329132b47163407120321021946094967492747642)) = box26397_3_gram25_run0 := by decide +kernel

private def box26397_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram25_run0.bind (run row26397Orientation.signs 19 0xb096b076b9a5b095b0945094b084ba74b9749074b964a7538043704295327532a43284325432))).map Grid.toRows)
private def box26397_3_gram25_run32 : Option (Grid 12) := box26397_3_gram25_run32Rows.map Grid.ofRows
private theorem box26397_3_gram25_run32_eq : (box26397_3_gram25_run0.bind (run row26397Orientation.signs 19 0xb096b076b9a5b095b0945094b084ba74b9749074b964a7538043704295327532a43284325432)) = box26397_3_gram25_run32 := by decide +kernel

private theorem box26397_3_gram25_run : box26397_3_gram23_right.bind (run row26397Orientation.signs 51 0xb096b076b9a5b095b0945094b084ba74b9749074b964a7538043704295327532a4328432543275818271b061b951324091407120321084b7b476b176b16571942194709473646593a29352936092907295329132b47163407120321021946094967492747642) = box26397_3_gram25_run32 :=
  run_from_eq row26397Orientation.signs 32 19 0xb096b076b9a5b095b0945094b084ba74b9749074b964a7538043704295327532a4328432543275818271b061b951324091407120321084b7b476b176b16571942194709473646593a29352936092907295329132b47163407120321021946094967492747642 box26397_3_gram25_run0_eq (box26397_3_gram25_run32_eq)

def box26397_3_gram25 : Tree 12 := .close 51 0xb096b076b9a5b095b0945094b084ba74b9749074b964a7538043704295327532a4328432543275818271b061b951324091407120321084b7b476b176b16571942194709473646593a29352936092907295329132b47163407120321021946094967492747642
private theorem box26397_3_gram25_checked : box26397_3_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box26397_3_gram25_run (by decide +kernel)

def box26397_3_gram23 : Tree 12 := .split 9 0xb1657194709491649064a297967492747642 2 4 (-128216127029618) box26397_3_gram24 box26397_3_gram25
private theorem box26397_3_gram23_checked : box26397_3_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box26397_3_gram23_run box26397_3_gram23_left_eq box26397_3_gram23_right_eq box26397_3_gram24_checked box26397_3_gram25_checked

private def box26397_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram22_right.bind (run row26397Orientation.signs 22 0x7130b16570945093907270949072709690727096907270967364659390726340639460949674927476427042))).map Grid.toRows)
private def box26397_3_gram26_run0 : Option (Grid 12) := box26397_3_gram26_run0Rows.map Grid.ofRows
private theorem box26397_3_gram26_run0_eq : (box26397_3_gram22_right.bind (run row26397Orientation.signs 22 0x7130b16570945093907270949072709690727096907270967364659390726340639460949674927476427042)) = box26397_3_gram26_run0 := by decide +kernel

private theorem box26397_3_gram26_run : box26397_3_gram22_right.bind (run row26397Orientation.signs 22 0x7130b16570945093907270949072709690727096907270967364659390726340639460949674927476427042) = box26397_3_gram26_run0 :=
  box26397_3_gram26_run0_eq

private def box26397_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram26_run0 0 0 2 4 (-128216127029618) false).map Grid.toRows)
private def box26397_3_gram26_left : Option (Grid 12) := box26397_3_gram26_leftRows.map Grid.ofRows
private theorem box26397_3_gram26_left_eq : splitChild? row26397Orientation.signs box26397_3_gram26_run0 0 0 2 4 (-128216127029618) false = box26397_3_gram26_left := by decide +kernel

private def box26397_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram26_run0 0 0 2 4 (-128216127029618) true).map Grid.toRows)
private def box26397_3_gram26_right : Option (Grid 12) := box26397_3_gram26_rightRows.map Grid.ofRows
private theorem box26397_3_gram26_right_eq : splitChild? row26397Orientation.signs box26397_3_gram26_run0 0 0 2 4 (-128216127029618) true = box26397_3_gram26_right := by decide +kernel

private def box26397_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram26_left.bind (run row26397Orientation.signs 19 0x9264965365b16341b17661b5b165659365b163407130b1766394719460949674927473647642))).map Grid.toRows)
private def box26397_3_gram27_run0 : Option (Grid 12) := box26397_3_gram27_run0Rows.map Grid.ofRows
private theorem box26397_3_gram27_run0_eq : (box26397_3_gram26_left.bind (run row26397Orientation.signs 19 0x9264965365b16341b17661b5b165659365b163407130b1766394719460949674927473647642)) = box26397_3_gram27_run0 := by decide +kernel

private theorem box26397_3_gram27_run : box26397_3_gram26_left.bind (run row26397Orientation.signs 19 0x9264965365b16341b17661b5b165659365b163407130b1766394719460949674927473647642) = box26397_3_gram27_run0 :=
  box26397_3_gram27_run0_eq

def box26397_3_gram27 : Tree 12 := .close 19 0x9264965365b16341b17661b5b165659365b163407130b1766394719460949674927473647642
private theorem box26397_3_gram27_checked : box26397_3_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram27_run (by decide +kernel)

private def box26397_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram26_right.bind (run row26397Orientation.signs 22 0x60416021214021b661b5b16565b1b140b17671307094b274b0746593b0439072b051b4769674927473647642))).map Grid.toRows)
private def box26397_3_gram28_run0 : Option (Grid 12) := box26397_3_gram28_run0Rows.map Grid.ofRows
private theorem box26397_3_gram28_run0_eq : (box26397_3_gram26_right.bind (run row26397Orientation.signs 22 0x60416021214021b661b5b16565b1b140b17671307094b274b0746593b0439072b051b4769674927473647642)) = box26397_3_gram28_run0 := by decide +kernel

private theorem box26397_3_gram28_run : box26397_3_gram26_right.bind (run row26397Orientation.signs 22 0x60416021214021b661b5b16565b1b140b17671307094b274b0746593b0439072b051b4769674927473647642) = box26397_3_gram28_run0 :=
  box26397_3_gram28_run0_eq

def box26397_3_gram28 : Tree 12 := .close 22 0x60416021214021b661b5b16565b1b140b17671307094b274b0746593b0439072b051b4769674927473647642
private theorem box26397_3_gram28_checked : box26397_3_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box26397_3_gram28_run (by decide +kernel)

def box26397_3_gram26 : Tree 12 := .split 22 0x7130b16570945093907270949072709690727096907270967364659390726340639460949674927476427042 2 4 (-128216127029618) box26397_3_gram27 box26397_3_gram28
private theorem box26397_3_gram26_checked : box26397_3_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram26_run box26397_3_gram26_left_eq box26397_3_gram26_right_eq box26397_3_gram27_checked box26397_3_gram28_checked

def box26397_3_gram22 : Tree 12 := .split 1 0x7042 4 7 (-87492275760244) box26397_3_gram23 box26397_3_gram26
private theorem box26397_3_gram22_checked : box26397_3_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram22_run box26397_3_gram22_left_eq box26397_3_gram22_right_eq box26397_3_gram23_checked box26397_3_gram26_checked

def box26397_3_gram20 : Tree 12 := .split 0 0x0 2 4 (-147840222856660) box26397_3_gram21 box26397_3_gram22
private theorem box26397_3_gram20_checked : box26397_3_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box26397_3_gram20_run box26397_3_gram20_left_eq box26397_3_gram20_right_eq box26397_3_gram21_checked box26397_3_gram22_checked

private theorem box26397_3_gram29_run : box26397_3_gram19_right.bind (run row26397Orientation.signs 0 0x0) = box26397_3_gram19_right :=
  run_from_zero row26397Orientation.signs 0 box26397_3_gram19_right

private def box26397_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram19_right 0 0 2 4 (-147840222856660) false).map Grid.toRows)
private def box26397_3_gram29_left : Option (Grid 12) := box26397_3_gram29_leftRows.map Grid.ofRows
private theorem box26397_3_gram29_left_eq : splitChild? row26397Orientation.signs box26397_3_gram19_right 0 0 2 4 (-147840222856660) false = box26397_3_gram29_left := by decide +kernel

private def box26397_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram19_right 0 0 2 4 (-147840222856660) true).map Grid.toRows)
private def box26397_3_gram29_right : Option (Grid 12) := box26397_3_gram29_rightRows.map Grid.ofRows
private theorem box26397_3_gram29_right_eq : splitChild? row26397Orientation.signs box26397_3_gram19_right 0 0 2 4 (-147840222856660) true = box26397_3_gram29_right := by decide +kernel

private def box26397_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram29_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_3_gram30_run0 : Option (Grid 12) := box26397_3_gram30_run0Rows.map Grid.ofRows
private theorem box26397_3_gram30_run0_eq : (box26397_3_gram29_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_3_gram30_run0 := by decide +kernel

private theorem box26397_3_gram30_run : box26397_3_gram29_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_3_gram30_run0 :=
  box26397_3_gram30_run0_eq

def box26397_3_gram30 : Tree 12 := .close 1 0x4120
private theorem box26397_3_gram30_checked : box26397_3_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram30_run (by decide +kernel)

private def box26397_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram29_right.bind (run row26397Orientation.signs 1 0xb061))).map Grid.toRows)
private def box26397_3_gram31_run0 : Option (Grid 12) := box26397_3_gram31_run0Rows.map Grid.ofRows
private theorem box26397_3_gram31_run0_eq : (box26397_3_gram29_right.bind (run row26397Orientation.signs 1 0xb061)) = box26397_3_gram31_run0 := by decide +kernel

private theorem box26397_3_gram31_run : box26397_3_gram29_right.bind (run row26397Orientation.signs 1 0xb061) = box26397_3_gram31_run0 :=
  box26397_3_gram31_run0_eq

private def box26397_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram31_run0 0 0 4 7 (-40382935357843) false).map Grid.toRows)
private def box26397_3_gram31_left : Option (Grid 12) := box26397_3_gram31_leftRows.map Grid.ofRows
private theorem box26397_3_gram31_left_eq : splitChild? row26397Orientation.signs box26397_3_gram31_run0 0 0 4 7 (-40382935357843) false = box26397_3_gram31_left := by decide +kernel

private def box26397_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram31_run0 0 0 4 7 (-40382935357843) true).map Grid.toRows)
private def box26397_3_gram31_right : Option (Grid 12) := box26397_3_gram31_rightRows.map Grid.ofRows
private theorem box26397_3_gram31_right_eq : splitChild? row26397Orientation.signs box26397_3_gram31_run0 0 0 4 7 (-40382935357843) true = box26397_3_gram31_right := by decide +kernel

private def box26397_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram31_left.bind (run row26397Orientation.signs 32 0xb165b04365b1b395b16565b161b5b9a5b165ba8365b1b340b140b043b395b9a5ba83b143b340a287b16582b4b274b074b9646593b0436340b476639460949674927460747642))).map Grid.toRows)
private def box26397_3_gram32_run0 : Option (Grid 12) := box26397_3_gram32_run0Rows.map Grid.ofRows
private theorem box26397_3_gram32_run0_eq : (box26397_3_gram31_left.bind (run row26397Orientation.signs 32 0xb165b04365b1b395b16565b161b5b9a5b165ba8365b1b340b140b043b395b9a5ba83b143b340a287b16582b4b274b074b9646593b0436340b476639460949674927460747642)) = box26397_3_gram32_run0 := by decide +kernel

private def box26397_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram32_run0.bind (run row26397Orientation.signs 3 0xb165b04365b1))).map Grid.toRows)
private def box26397_3_gram32_run32 : Option (Grid 12) := box26397_3_gram32_run32Rows.map Grid.ofRows
private theorem box26397_3_gram32_run32_eq : (box26397_3_gram32_run0.bind (run row26397Orientation.signs 3 0xb165b04365b1)) = box26397_3_gram32_run32 := by decide +kernel

private theorem box26397_3_gram32_run : box26397_3_gram31_left.bind (run row26397Orientation.signs 35 0xb165b04365b1b395b16565b161b5b9a5b165ba8365b1b340b140b043b395b9a5ba83b143b340a287b16582b4b274b074b9646593b0436340b476639460949674927460747642) = box26397_3_gram32_run32 :=
  run_from_eq row26397Orientation.signs 32 3 0xb165b04365b1b395b16565b161b5b9a5b165ba8365b1b340b140b043b395b9a5ba83b143b340a287b16582b4b274b074b9646593b0436340b476639460949674927460747642 box26397_3_gram32_run0_eq (box26397_3_gram32_run32_eq)

private def box26397_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram32_run32 0 0 2 4 (-128216127029618) false).map Grid.toRows)
private def box26397_3_gram32_left : Option (Grid 12) := box26397_3_gram32_leftRows.map Grid.ofRows
private theorem box26397_3_gram32_left_eq : splitChild? row26397Orientation.signs box26397_3_gram32_run32 0 0 2 4 (-128216127029618) false = box26397_3_gram32_left := by decide +kernel

private def box26397_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram32_run32 0 0 2 4 (-128216127029618) true).map Grid.toRows)
private def box26397_3_gram32_right : Option (Grid 12) := box26397_3_gram32_rightRows.map Grid.ofRows
private theorem box26397_3_gram32_right_eq : splitChild? row26397Orientation.signs box26397_3_gram32_run32 0 0 2 4 (-128216127029618) true = box26397_3_gram32_right := by decide +kernel

private def box26397_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram32_left.bind (run row26397Orientation.signs 23 0xb9a3ba93ba53b953ba32b261b340b976b47661b5b9a5b16596746593a293ba83764265b16321b3403240b1402140))).map Grid.toRows)
private def box26397_3_gram33_run0 : Option (Grid 12) := box26397_3_gram33_run0Rows.map Grid.ofRows
private theorem box26397_3_gram33_run0_eq : (box26397_3_gram32_left.bind (run row26397Orientation.signs 23 0xb9a3ba93ba53b953ba32b261b340b976b47661b5b9a5b16596746593a293ba83764265b16321b3403240b1402140)) = box26397_3_gram33_run0 := by decide +kernel

private theorem box26397_3_gram33_run : box26397_3_gram32_left.bind (run row26397Orientation.signs 23 0xb9a3ba93ba53b953ba32b261b340b976b47661b5b9a5b16596746593a293ba83764265b16321b3403240b1402140) = box26397_3_gram33_run0 :=
  box26397_3_gram33_run0_eq

def box26397_3_gram33 : Tree 12 := .close 23 0xb9a3ba93ba53b953ba32b261b340b976b47661b5b9a5b16596746593a293ba83764265b16321b3403240b1402140
private theorem box26397_3_gram33_checked : box26397_3_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram33_run (by decide +kernel)

private def box26397_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram32_right.bind (run row26397Orientation.signs 6 0x61b56593b140b47696747642))).map Grid.toRows)
private def box26397_3_gram34_run0 : Option (Grid 12) := box26397_3_gram34_run0Rows.map Grid.ofRows
private theorem box26397_3_gram34_run0_eq : (box26397_3_gram32_right.bind (run row26397Orientation.signs 6 0x61b56593b140b47696747642)) = box26397_3_gram34_run0 := by decide +kernel

private theorem box26397_3_gram34_run : box26397_3_gram32_right.bind (run row26397Orientation.signs 6 0x61b56593b140b47696747642) = box26397_3_gram34_run0 :=
  box26397_3_gram34_run0_eq

def box26397_3_gram34 : Tree 12 := .close 6 0x61b56593b140b47696747642
private theorem box26397_3_gram34_checked : box26397_3_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box26397_3_gram34_run (by decide +kernel)

def box26397_3_gram32 : Tree 12 := .split 35 0xb165b04365b1b395b16565b161b5b9a5b165ba8365b1b340b140b043b395b9a5ba83b143b340a287b16582b4b274b074b9646593b0436340b476639460949674927460747642 2 4 (-128216127029618) box26397_3_gram33 box26397_3_gram34
private theorem box26397_3_gram32_checked : box26397_3_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box26397_3_gram32_run box26397_3_gram32_left_eq box26397_3_gram32_right_eq box26397_3_gram33_checked box26397_3_gram34_checked

private def box26397_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram31_right.bind (run row26397Orientation.signs 24 0xb195b165b19495b3b940b3409140913090b4b9a3ba83b043b3a8b9a5ba539072b34070b4b974b074b043b47692747642))).map Grid.toRows)
private def box26397_3_gram35_run0 : Option (Grid 12) := box26397_3_gram35_run0Rows.map Grid.ofRows
private theorem box26397_3_gram35_run0_eq : (box26397_3_gram31_right.bind (run row26397Orientation.signs 24 0xb195b165b19495b3b940b3409140913090b4b9a3ba83b043b3a8b9a5ba539072b34070b4b974b074b043b47692747642)) = box26397_3_gram35_run0 := by decide +kernel

private theorem box26397_3_gram35_run : box26397_3_gram31_right.bind (run row26397Orientation.signs 24 0xb195b165b19495b3b940b3409140913090b4b9a3ba83b043b3a8b9a5ba539072b34070b4b974b074b043b47692747642) = box26397_3_gram35_run0 :=
  box26397_3_gram35_run0_eq

def box26397_3_gram35 : Tree 12 := .close 24 0xb195b165b19495b3b940b3409140913090b4b9a3ba83b043b3a8b9a5ba539072b34070b4b974b074b043b47692747642
private theorem box26397_3_gram35_checked : box26397_3_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box26397_3_gram35_run (by decide +kernel)

def box26397_3_gram31 : Tree 12 := .split 1 0xb061 4 7 (-40382935357843) box26397_3_gram32 box26397_3_gram35
private theorem box26397_3_gram31_checked : box26397_3_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram31_run box26397_3_gram31_left_eq box26397_3_gram31_right_eq box26397_3_gram32_checked box26397_3_gram35_checked

def box26397_3_gram29 : Tree 12 := .split 0 0x0 2 4 (-147840222856660) box26397_3_gram30 box26397_3_gram31
private theorem box26397_3_gram29_checked : box26397_3_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram29_run box26397_3_gram29_left_eq box26397_3_gram29_right_eq box26397_3_gram30_checked box26397_3_gram31_checked

def box26397_3_gram19 : Tree 12 := .split 1 0x2140 4 7 (-63937605559043) box26397_3_gram20 box26397_3_gram29
private theorem box26397_3_gram19_checked : box26397_3_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box26397_3_gram19_run box26397_3_gram19_left_eq box26397_3_gram19_right_eq box26397_3_gram20_checked box26397_3_gram29_checked

private theorem box26397_3_gram36_run : box26397_3_gram18_right.bind (run row26397Orientation.signs 0 0x0) = box26397_3_gram18_right :=
  run_from_zero row26397Orientation.signs 0 box26397_3_gram18_right

private def box26397_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram18_right 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box26397_3_gram36_left : Option (Grid 12) := box26397_3_gram36_leftRows.map Grid.ofRows
private theorem box26397_3_gram36_left_eq : splitChild? row26397Orientation.signs box26397_3_gram18_right 0 0 4 7 (-63937605559043) false = box26397_3_gram36_left := by decide +kernel

private def box26397_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram18_right 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box26397_3_gram36_right : Option (Grid 12) := box26397_3_gram36_rightRows.map Grid.ofRows
private theorem box26397_3_gram36_right_eq : splitChild? row26397Orientation.signs box26397_3_gram18_right 0 0 4 7 (-63937605559043) true = box26397_3_gram36_right := by decide +kernel

private theorem box26397_3_gram37_run : box26397_3_gram36_left.bind (run row26397Orientation.signs 0 0x0) = box26397_3_gram36_left :=
  run_from_zero row26397Orientation.signs 0 box26397_3_gram36_left

private def box26397_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram36_left 0 0 2 4 (-62710148179609) false).map Grid.toRows)
private def box26397_3_gram37_left : Option (Grid 12) := box26397_3_gram37_leftRows.map Grid.ofRows
private theorem box26397_3_gram37_left_eq : splitChild? row26397Orientation.signs box26397_3_gram36_left 0 0 2 4 (-62710148179609) false = box26397_3_gram37_left := by decide +kernel

private def box26397_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram36_left 0 0 2 4 (-62710148179609) true).map Grid.toRows)
private def box26397_3_gram37_right : Option (Grid 12) := box26397_3_gram37_rightRows.map Grid.ofRows
private theorem box26397_3_gram37_right_eq : splitChild? row26397Orientation.signs box26397_3_gram36_left 0 0 2 4 (-62710148179609) true = box26397_3_gram37_right := by decide +kernel

private theorem box26397_3_gram38_run : box26397_3_gram37_left.bind (run row26397Orientation.signs 0 0x0) = box26397_3_gram37_left :=
  run_from_zero row26397Orientation.signs 0 box26397_3_gram37_left

private def box26397_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram37_left 0 0 4 7 (-87492275760244) false).map Grid.toRows)
private def box26397_3_gram38_left : Option (Grid 12) := box26397_3_gram38_leftRows.map Grid.ofRows
private theorem box26397_3_gram38_left_eq : splitChild? row26397Orientation.signs box26397_3_gram37_left 0 0 4 7 (-87492275760244) false = box26397_3_gram38_left := by decide +kernel

private def box26397_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram37_left 0 0 4 7 (-87492275760244) true).map Grid.toRows)
private def box26397_3_gram38_right : Option (Grid 12) := box26397_3_gram38_rightRows.map Grid.ofRows
private theorem box26397_3_gram38_right_eq : splitChild? row26397Orientation.signs box26397_3_gram37_left 0 0 4 7 (-87492275760244) true = box26397_3_gram38_right := by decide +kernel

private def box26397_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram38_left.bind (run row26397Orientation.signs 4 0x9064967492747642))).map Grid.toRows)
private def box26397_3_gram39_run0 : Option (Grid 12) := box26397_3_gram39_run0Rows.map Grid.ofRows
private theorem box26397_3_gram39_run0_eq : (box26397_3_gram38_left.bind (run row26397Orientation.signs 4 0x9064967492747642)) = box26397_3_gram39_run0 := by decide +kernel

private theorem box26397_3_gram39_run : box26397_3_gram38_left.bind (run row26397Orientation.signs 4 0x9064967492747642) = box26397_3_gram39_run0 :=
  box26397_3_gram39_run0_eq

private def box26397_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram39_run0 0 0 2 4 (-85651089691093) false).map Grid.toRows)
private def box26397_3_gram39_left : Option (Grid 12) := box26397_3_gram39_leftRows.map Grid.ofRows
private theorem box26397_3_gram39_left_eq : splitChild? row26397Orientation.signs box26397_3_gram39_run0 0 0 2 4 (-85651089691093) false = box26397_3_gram39_left := by decide +kernel

private def box26397_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram39_run0 0 0 2 4 (-85651089691093) true).map Grid.toRows)
private def box26397_3_gram39_right : Option (Grid 12) := box26397_3_gram39_rightRows.map Grid.ofRows
private theorem box26397_3_gram39_right_eq : splitChild? row26397Orientation.signs box26397_3_gram39_run0 0 0 2 4 (-85651089691093) true = box26397_3_gram39_right := by decide +kernel

private def box26397_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram39_left.bind (run row26397Orientation.signs 6 0x724070427094706460929042))).map Grid.toRows)
private def box26397_3_gram40_run0 : Option (Grid 12) := box26397_3_gram40_run0Rows.map Grid.ofRows
private theorem box26397_3_gram40_run0_eq : (box26397_3_gram39_left.bind (run row26397Orientation.signs 6 0x724070427094706460929042)) = box26397_3_gram40_run0 := by decide +kernel

private theorem box26397_3_gram40_run : box26397_3_gram39_left.bind (run row26397Orientation.signs 6 0x724070427094706460929042) = box26397_3_gram40_run0 :=
  box26397_3_gram40_run0_eq

def box26397_3_gram40 : Tree 12 := .close 6 0x724070427094706460929042
private theorem box26397_3_gram40_checked : box26397_3_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram40_run (by decide +kernel)

private def box26397_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram39_right.bind (run row26397Orientation.signs 5 0x74207064609276429042))).map Grid.toRows)
private def box26397_3_gram41_run0 : Option (Grid 12) := box26397_3_gram41_run0Rows.map Grid.ofRows
private theorem box26397_3_gram41_run0_eq : (box26397_3_gram39_right.bind (run row26397Orientation.signs 5 0x74207064609276429042)) = box26397_3_gram41_run0 := by decide +kernel

private theorem box26397_3_gram41_run : box26397_3_gram39_right.bind (run row26397Orientation.signs 5 0x74207064609276429042) = box26397_3_gram41_run0 :=
  box26397_3_gram41_run0_eq

def box26397_3_gram41 : Tree 12 := .close 5 0x74207064609276429042
private theorem box26397_3_gram41_checked : box26397_3_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box26397_3_gram41_run (by decide +kernel)

def box26397_3_gram39 : Tree 12 := .split 4 0x9064967492747642 2 4 (-85651089691093) box26397_3_gram40 box26397_3_gram41
private theorem box26397_3_gram39_checked : box26397_3_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box26397_3_gram39_run box26397_3_gram39_left_eq box26397_3_gram39_right_eq box26397_3_gram40_checked box26397_3_gram41_checked

private def box26397_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram38_right.bind (run row26397Orientation.signs 4 0x6094967492747642))).map Grid.toRows)
private def box26397_3_gram42_run0 : Option (Grid 12) := box26397_3_gram42_run0Rows.map Grid.ofRows
private theorem box26397_3_gram42_run0_eq : (box26397_3_gram38_right.bind (run row26397Orientation.signs 4 0x6094967492747642)) = box26397_3_gram42_run0 := by decide +kernel

private theorem box26397_3_gram42_run : box26397_3_gram38_right.bind (run row26397Orientation.signs 4 0x6094967492747642) = box26397_3_gram42_run0 :=
  box26397_3_gram42_run0_eq

private def box26397_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram42_run0 0 0 2 4 (-85651089691093) false).map Grid.toRows)
private def box26397_3_gram42_left : Option (Grid 12) := box26397_3_gram42_leftRows.map Grid.ofRows
private theorem box26397_3_gram42_left_eq : splitChild? row26397Orientation.signs box26397_3_gram42_run0 0 0 2 4 (-85651089691093) false = box26397_3_gram42_left := by decide +kernel

private def box26397_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram42_run0 0 0 2 4 (-85651089691093) true).map Grid.toRows)
private def box26397_3_gram42_right : Option (Grid 12) := box26397_3_gram42_rightRows.map Grid.ofRows
private theorem box26397_3_gram42_right_eq : splitChild? row26397Orientation.signs box26397_3_gram42_run0 0 0 2 4 (-85651089691093) true = box26397_3_gram42_right := by decide +kernel

private def box26397_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram42_left.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_3_gram43_run0 : Option (Grid 12) := box26397_3_gram43_run0Rows.map Grid.ofRows
private theorem box26397_3_gram43_run0_eq : (box26397_3_gram42_left.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_3_gram43_run0 := by decide +kernel

private theorem box26397_3_gram43_run : box26397_3_gram42_left.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_3_gram43_run0 :=
  box26397_3_gram43_run0_eq

def box26397_3_gram43 : Tree 12 := .close 3 0x907490727042
private theorem box26397_3_gram43_checked : box26397_3_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram43_run (by decide +kernel)

private def box26397_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram42_right.bind (run row26397Orientation.signs 4 0x9072706290427042))).map Grid.toRows)
private def box26397_3_gram44_run0 : Option (Grid 12) := box26397_3_gram44_run0Rows.map Grid.ofRows
private theorem box26397_3_gram44_run0_eq : (box26397_3_gram42_right.bind (run row26397Orientation.signs 4 0x9072706290427042)) = box26397_3_gram44_run0 := by decide +kernel

private theorem box26397_3_gram44_run : box26397_3_gram42_right.bind (run row26397Orientation.signs 4 0x9072706290427042) = box26397_3_gram44_run0 :=
  box26397_3_gram44_run0_eq

def box26397_3_gram44 : Tree 12 := .close 4 0x9072706290427042
private theorem box26397_3_gram44_checked : box26397_3_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box26397_3_gram44_run (by decide +kernel)

def box26397_3_gram42 : Tree 12 := .split 4 0x6094967492747642 2 4 (-85651089691093) box26397_3_gram43 box26397_3_gram44
private theorem box26397_3_gram42_checked : box26397_3_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram42_run box26397_3_gram42_left_eq box26397_3_gram42_right_eq box26397_3_gram43_checked box26397_3_gram44_checked

def box26397_3_gram38 : Tree 12 := .split 0 0x0 4 7 (-87492275760244) box26397_3_gram39 box26397_3_gram42
private theorem box26397_3_gram38_checked : box26397_3_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box26397_3_gram38_run box26397_3_gram38_left_eq box26397_3_gram38_right_eq box26397_3_gram39_checked box26397_3_gram42_checked

private def box26397_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram37_right.bind (run row26397Orientation.signs 2 0x90429274))).map Grid.toRows)
private def box26397_3_gram45_run0 : Option (Grid 12) := box26397_3_gram45_run0Rows.map Grid.ofRows
private theorem box26397_3_gram45_run0_eq : (box26397_3_gram37_right.bind (run row26397Orientation.signs 2 0x90429274)) = box26397_3_gram45_run0 := by decide +kernel

private theorem box26397_3_gram45_run : box26397_3_gram37_right.bind (run row26397Orientation.signs 2 0x90429274) = box26397_3_gram45_run0 :=
  box26397_3_gram45_run0_eq

private def box26397_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram45_run0 0 0 4 7 (-87492275760244) false).map Grid.toRows)
private def box26397_3_gram45_left : Option (Grid 12) := box26397_3_gram45_leftRows.map Grid.ofRows
private theorem box26397_3_gram45_left_eq : splitChild? row26397Orientation.signs box26397_3_gram45_run0 0 0 4 7 (-87492275760244) false = box26397_3_gram45_left := by decide +kernel

private def box26397_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram45_run0 0 0 4 7 (-87492275760244) true).map Grid.toRows)
private def box26397_3_gram45_right : Option (Grid 12) := box26397_3_gram45_rightRows.map Grid.ofRows
private theorem box26397_3_gram45_right_eq : splitChild? row26397Orientation.signs box26397_3_gram45_run0 0 0 4 7 (-87492275760244) true = box26397_3_gram45_right := by decide +kernel

private def box26397_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram45_left.bind (run row26397Orientation.signs 12 0x214021304210219491323290216091409062967492747642))).map Grid.toRows)
private def box26397_3_gram46_run0 : Option (Grid 12) := box26397_3_gram46_run0Rows.map Grid.ofRows
private theorem box26397_3_gram46_run0_eq : (box26397_3_gram45_left.bind (run row26397Orientation.signs 12 0x214021304210219491323290216091409062967492747642)) = box26397_3_gram46_run0 := by decide +kernel

private theorem box26397_3_gram46_run : box26397_3_gram45_left.bind (run row26397Orientation.signs 12 0x214021304210219491323290216091409062967492747642) = box26397_3_gram46_run0 :=
  box26397_3_gram46_run0_eq

def box26397_3_gram46 : Tree 12 := .close 12 0x214021304210219491323290216091409062967492747642
private theorem box26397_3_gram46_checked : box26397_3_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram46_run (by decide +kernel)

private def box26397_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram45_right.bind (run row26397Orientation.signs 2 0x90727042))).map Grid.toRows)
private def box26397_3_gram47_run0 : Option (Grid 12) := box26397_3_gram47_run0Rows.map Grid.ofRows
private theorem box26397_3_gram47_run0_eq : (box26397_3_gram45_right.bind (run row26397Orientation.signs 2 0x90727042)) = box26397_3_gram47_run0 := by decide +kernel

private theorem box26397_3_gram47_run : box26397_3_gram45_right.bind (run row26397Orientation.signs 2 0x90727042) = box26397_3_gram47_run0 :=
  box26397_3_gram47_run0_eq

def box26397_3_gram47 : Tree 12 := .close 2 0x90727042
private theorem box26397_3_gram47_checked : box26397_3_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box26397_3_gram47_run (by decide +kernel)

def box26397_3_gram45 : Tree 12 := .split 2 0x90429274 4 7 (-87492275760244) box26397_3_gram46 box26397_3_gram47
private theorem box26397_3_gram45_checked : box26397_3_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram45_run box26397_3_gram45_left_eq box26397_3_gram45_right_eq box26397_3_gram46_checked box26397_3_gram47_checked

def box26397_3_gram37 : Tree 12 := .split 0 0x0 2 4 (-62710148179609) box26397_3_gram38 box26397_3_gram45
private theorem box26397_3_gram37_checked : box26397_3_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram36_left = true :=
  Tree.checkToFrom_split_eq box26397_3_gram37_run box26397_3_gram37_left_eq box26397_3_gram37_right_eq box26397_3_gram38_checked box26397_3_gram45_checked

private theorem box26397_3_gram48_run : box26397_3_gram36_right.bind (run row26397Orientation.signs 0 0x0) = box26397_3_gram36_right :=
  run_from_zero row26397Orientation.signs 0 box26397_3_gram36_right

private def box26397_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram36_right 0 0 2 4 (-62710148179609) false).map Grid.toRows)
private def box26397_3_gram48_left : Option (Grid 12) := box26397_3_gram48_leftRows.map Grid.ofRows
private theorem box26397_3_gram48_left_eq : splitChild? row26397Orientation.signs box26397_3_gram36_right 0 0 2 4 (-62710148179609) false = box26397_3_gram48_left := by decide +kernel

private def box26397_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram36_right 0 0 2 4 (-62710148179609) true).map Grid.toRows)
private def box26397_3_gram48_right : Option (Grid 12) := box26397_3_gram48_rightRows.map Grid.ofRows
private theorem box26397_3_gram48_right_eq : splitChild? row26397Orientation.signs box26397_3_gram36_right 0 0 2 4 (-62710148179609) true = box26397_3_gram48_right := by decide +kernel

private theorem box26397_3_gram49_run : box26397_3_gram48_left.bind (run row26397Orientation.signs 0 0x0) = box26397_3_gram48_left :=
  run_from_zero row26397Orientation.signs 0 box26397_3_gram48_left

private def box26397_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram48_left 0 0 4 7 (-40382935357843) false).map Grid.toRows)
private def box26397_3_gram49_left : Option (Grid 12) := box26397_3_gram49_leftRows.map Grid.ofRows
private theorem box26397_3_gram49_left_eq : splitChild? row26397Orientation.signs box26397_3_gram48_left 0 0 4 7 (-40382935357843) false = box26397_3_gram49_left := by decide +kernel

private def box26397_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_3_gram48_left 0 0 4 7 (-40382935357843) true).map Grid.toRows)
private def box26397_3_gram49_right : Option (Grid 12) := box26397_3_gram49_rightRows.map Grid.ofRows
private theorem box26397_3_gram49_right_eq : splitChild? row26397Orientation.signs box26397_3_gram48_left 0 0 4 7 (-40382935357843) true = box26397_3_gram49_right := by decide +kernel

private def box26397_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram49_left.bind (run row26397Orientation.signs 9 0x906296406094967492749074607476427042))).map Grid.toRows)
private def box26397_3_gram50_run0 : Option (Grid 12) := box26397_3_gram50_run0Rows.map Grid.ofRows
private theorem box26397_3_gram50_run0_eq : (box26397_3_gram49_left.bind (run row26397Orientation.signs 9 0x906296406094967492749074607476427042)) = box26397_3_gram50_run0 := by decide +kernel

private theorem box26397_3_gram50_run : box26397_3_gram49_left.bind (run row26397Orientation.signs 9 0x906296406094967492749074607476427042) = box26397_3_gram50_run0 :=
  box26397_3_gram50_run0_eq

def box26397_3_gram50 : Tree 12 := .close 9 0x906296406094967492749074607476427042
private theorem box26397_3_gram50_checked : box26397_3_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram49_left = true :=
  Tree.checkToFrom_close_eq box26397_3_gram50_run (by decide +kernel)

private def box26397_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram49_right.bind (run row26397Orientation.signs 18 0xb7a5a7b375b3ba83ba537531b34073407140713075a970b4b074b043b476739476427042))).map Grid.toRows)
private def box26397_3_gram51_run0 : Option (Grid 12) := box26397_3_gram51_run0Rows.map Grid.ofRows
private theorem box26397_3_gram51_run0_eq : (box26397_3_gram49_right.bind (run row26397Orientation.signs 18 0xb7a5a7b375b3ba83ba537531b34073407140713075a970b4b074b043b476739476427042)) = box26397_3_gram51_run0 := by decide +kernel

private theorem box26397_3_gram51_run : box26397_3_gram49_right.bind (run row26397Orientation.signs 18 0xb7a5a7b375b3ba83ba537531b34073407140713075a970b4b074b043b476739476427042) = box26397_3_gram51_run0 :=
  box26397_3_gram51_run0_eq

def box26397_3_gram51 : Tree 12 := .close 18 0xb7a5a7b375b3ba83ba537531b34073407140713075a970b4b074b043b476739476427042
private theorem box26397_3_gram51_checked : box26397_3_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram49_right = true :=
  Tree.checkToFrom_close_eq box26397_3_gram51_run (by decide +kernel)

def box26397_3_gram49 : Tree 12 := .split 0 0x0 4 7 (-40382935357843) box26397_3_gram50 box26397_3_gram51
private theorem box26397_3_gram49_checked : box26397_3_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram48_left = true :=
  Tree.checkToFrom_split_eq box26397_3_gram49_run box26397_3_gram49_left_eq box26397_3_gram49_right_eq box26397_3_gram50_checked box26397_3_gram51_checked

private def box26397_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_3_gram48_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042))).map Grid.toRows)
private def box26397_3_gram52_run0 : Option (Grid 12) := box26397_3_gram52_run0Rows.map Grid.ofRows
private theorem box26397_3_gram52_run0_eq : (box26397_3_gram48_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042)) = box26397_3_gram52_run0 := by decide +kernel

private theorem box26397_3_gram52_run : box26397_3_gram48_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042) = box26397_3_gram52_run0 :=
  box26397_3_gram52_run0_eq

def box26397_3_gram52 : Tree 12 := .close 9 0x324042303210217432707140713073207042
private theorem box26397_3_gram52_checked : box26397_3_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box26397_3_gram52_run (by decide +kernel)

def box26397_3_gram48 : Tree 12 := .split 0 0x0 2 4 (-62710148179609) box26397_3_gram49 box26397_3_gram52
private theorem box26397_3_gram48_checked : box26397_3_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram48_run box26397_3_gram48_left_eq box26397_3_gram48_right_eq box26397_3_gram49_checked box26397_3_gram52_checked

def box26397_3_gram36 : Tree 12 := .split 0 0x0 4 7 (-63937605559043) box26397_3_gram37 box26397_3_gram48
private theorem box26397_3_gram36_checked : box26397_3_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram36_run box26397_3_gram36_left_eq box26397_3_gram36_right_eq box26397_3_gram37_checked box26397_3_gram48_checked

def box26397_3_gram18 : Tree 12 := .split 0 0x0 2 4 (-108592031202576) box26397_3_gram19 box26397_3_gram36
private theorem box26397_3_gram18_checked : box26397_3_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_3_gram18_run box26397_3_gram18_left_eq box26397_3_gram18_right_eq box26397_3_gram19_checked box26397_3_gram36_checked

def box26397_3_gram0 : Tree 12 := .split 5 0x95a39043526160313210 4 7 (-111046945961444) box26397_3_gram1 box26397_3_gram18
private theorem box26397_3_gram0_checked : box26397_3_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_3_start = true :=
  Tree.checkToFrom_split_eq box26397_3_gram0_run box26397_3_gram0_left_eq box26397_3_gram0_right_eq box26397_3_gram1_checked box26397_3_gram18_checked

def box26397_3 : CoherenceTree 12 := .box box26397_3_gram0

theorem box26397_3_checked : box26397_3.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box26397_3_gram0)
    box26397_3_start_eq box26397_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
