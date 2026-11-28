module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26397 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26397_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26397Pattern row26397Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box26397_4_start : Option (Grid 12) := box26397_4_startRows.map Grid.ofRows
private theorem box26397_4_start_eq : (some (angleStart row26397Pattern row26397Cuts (205265626766245, 205635062673177))) = box26397_4_start := by decide +kernel

private def box26397_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_start.bind (run row26397Orientation.signs 5 0x95a39043526160313210))).map Grid.toRows)
private def box26397_4_gram0_run0 : Option (Grid 12) := box26397_4_gram0_run0Rows.map Grid.ofRows
private theorem box26397_4_gram0_run0_eq : (box26397_4_start.bind (run row26397Orientation.signs 5 0x95a39043526160313210)) = box26397_4_gram0_run0 := by decide +kernel

private theorem box26397_4_gram0_run : box26397_4_start.bind (run row26397Orientation.signs 5 0x95a39043526160313210) = box26397_4_gram0_run0 :=
  box26397_4_gram0_run0_eq

private def box26397_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram0_run0 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box26397_4_gram0_left : Option (Grid 12) := box26397_4_gram0_leftRows.map Grid.ofRows
private theorem box26397_4_gram0_left_eq : splitChild? row26397Orientation.signs box26397_4_gram0_run0 0 0 4 7 (-111770001300544) false = box26397_4_gram0_left := by decide +kernel

private def box26397_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram0_run0 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box26397_4_gram0_right : Option (Grid 12) := box26397_4_gram0_rightRows.map Grid.ofRows
private theorem box26397_4_gram0_right_eq : splitChild? row26397Orientation.signs box26397_4_gram0_run0 0 0 4 7 (-111770001300544) true = box26397_4_gram0_right := by decide +kernel

private def box26397_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram0_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
private def box26397_4_gram1_run0 : Option (Grid 12) := box26397_4_gram1_run0Rows.map Grid.ofRows
private theorem box26397_4_gram1_run0_eq : (box26397_4_gram0_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_4_gram1_run0 := by decide +kernel

private theorem box26397_4_gram1_run : box26397_4_gram0_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_4_gram1_run0 :=
  box26397_4_gram1_run0_eq

private def box26397_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram1_run0 0 0 2 4 (-108323803015624) false).map Grid.toRows)
private def box26397_4_gram1_left : Option (Grid 12) := box26397_4_gram1_leftRows.map Grid.ofRows
private theorem box26397_4_gram1_left_eq : splitChild? row26397Orientation.signs box26397_4_gram1_run0 0 0 2 4 (-108323803015624) false = box26397_4_gram1_left := by decide +kernel

private def box26397_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram1_run0 0 0 2 4 (-108323803015624) true).map Grid.toRows)
private def box26397_4_gram1_right : Option (Grid 12) := box26397_4_gram1_rightRows.map Grid.ofRows
private theorem box26397_4_gram1_right_eq : splitChild? row26397Orientation.signs box26397_4_gram1_run0 0 0 2 4 (-108323803015624) true = box26397_4_gram1_right := by decide +kernel

private def box26397_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram1_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_4_gram2_run0 : Option (Grid 12) := box26397_4_gram2_run0Rows.map Grid.ofRows
private theorem box26397_4_gram2_run0_eq : (box26397_4_gram1_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_4_gram2_run0 := by decide +kernel

private theorem box26397_4_gram2_run : box26397_4_gram1_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_4_gram2_run0 :=
  box26397_4_gram2_run0_eq

private def box26397_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram2_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box26397_4_gram2_left : Option (Grid 12) := box26397_4_gram2_leftRows.map Grid.ofRows
private theorem box26397_4_gram2_left_eq : splitChild? row26397Orientation.signs box26397_4_gram2_run0 0 0 4 7 (-158702531986861) false = box26397_4_gram2_left := by decide +kernel

private def box26397_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram2_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box26397_4_gram2_right : Option (Grid 12) := box26397_4_gram2_rightRows.map Grid.ofRows
private theorem box26397_4_gram2_right_eq : splitChild? row26397Orientation.signs box26397_4_gram2_run0 0 0 4 7 (-158702531986861) true = box26397_4_gram2_right := by decide +kernel

private def box26397_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_4_gram3_run0 : Option (Grid 12) := box26397_4_gram3_run0Rows.map Grid.ofRows
private theorem box26397_4_gram3_run0_eq : (box26397_4_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_4_gram3_run0 := by decide +kernel

private theorem box26397_4_gram3_run : box26397_4_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_4_gram3_run0 :=
  box26397_4_gram3_run0_eq

def box26397_4_gram3 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_4_gram3_checked : box26397_4_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram3_run (by decide +kernel)

private theorem box26397_4_gram4_run : box26397_4_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_4_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_4_gram2_right

private def box26397_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram2_right 0 0 2 4 (-146834289920466) false).map Grid.toRows)
private def box26397_4_gram4_left : Option (Grid 12) := box26397_4_gram4_leftRows.map Grid.ofRows
private theorem box26397_4_gram4_left_eq : splitChild? row26397Orientation.signs box26397_4_gram2_right 0 0 2 4 (-146834289920466) false = box26397_4_gram4_left := by decide +kernel

private def box26397_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram2_right 0 0 2 4 (-146834289920466) true).map Grid.toRows)
private def box26397_4_gram4_right : Option (Grid 12) := box26397_4_gram4_rightRows.map Grid.ofRows
private theorem box26397_4_gram4_right_eq : splitChild? row26397Orientation.signs box26397_4_gram2_right 0 0 2 4 (-146834289920466) true = box26397_4_gram4_right := by decide +kernel

private def box26397_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_4_gram5_run0 : Option (Grid 12) := box26397_4_gram5_run0Rows.map Grid.ofRows
private theorem box26397_4_gram5_run0_eq : (box26397_4_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_4_gram5_run0 := by decide +kernel

private theorem box26397_4_gram5_run : box26397_4_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_4_gram5_run0 :=
  box26397_4_gram5_run0_eq

def box26397_4_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_4_gram5_checked : box26397_4_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram5_run (by decide +kernel)

private def box26397_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram4_right.bind (run row26397Orientation.signs 6 0x543271945293913263409274))).map Grid.toRows)
private def box26397_4_gram6_run0 : Option (Grid 12) := box26397_4_gram6_run0Rows.map Grid.ofRows
private theorem box26397_4_gram6_run0_eq : (box26397_4_gram4_right.bind (run row26397Orientation.signs 6 0x543271945293913263409274)) = box26397_4_gram6_run0 := by decide +kernel

private theorem box26397_4_gram6_run : box26397_4_gram4_right.bind (run row26397Orientation.signs 6 0x543271945293913263409274) = box26397_4_gram6_run0 :=
  box26397_4_gram6_run0_eq

private def box26397_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram6_run0 0 0 4 7 (-135236266643703) false).map Grid.toRows)
private def box26397_4_gram6_left : Option (Grid 12) := box26397_4_gram6_leftRows.map Grid.ofRows
private theorem box26397_4_gram6_left_eq : splitChild? row26397Orientation.signs box26397_4_gram6_run0 0 0 4 7 (-135236266643703) false = box26397_4_gram6_left := by decide +kernel

private def box26397_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram6_run0 0 0 4 7 (-135236266643703) true).map Grid.toRows)
private def box26397_4_gram6_right : Option (Grid 12) := box26397_4_gram6_rightRows.map Grid.ofRows
private theorem box26397_4_gram6_right_eq : splitChild? row26397Orientation.signs box26397_4_gram6_run0 0 0 4 7 (-135236266643703) true = box26397_4_gram6_right := by decide +kernel

private def box26397_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram6_left.bind (run row26397Orientation.signs 29 0x21b5b2645293b462b261b2513290b4a8a497ba858475b17571948574a79375935293925390427532913275943294a78475849274736476428471))).map Grid.toRows)
private def box26397_4_gram7_run0 : Option (Grid 12) := box26397_4_gram7_run0Rows.map Grid.ofRows
private theorem box26397_4_gram7_run0_eq : (box26397_4_gram6_left.bind (run row26397Orientation.signs 29 0x21b5b2645293b462b261b2513290b4a8a497ba858475b17571948574a79375935293925390427532913275943294a78475849274736476428471)) = box26397_4_gram7_run0 := by decide +kernel

private theorem box26397_4_gram7_run : box26397_4_gram6_left.bind (run row26397Orientation.signs 29 0x21b5b2645293b462b261b2513290b4a8a497ba858475b17571948574a79375935293925390427532913275943294a78475849274736476428471) = box26397_4_gram7_run0 :=
  box26397_4_gram7_run0_eq

def box26397_4_gram7 : Tree 12 := .close 29 0x21b5b2645293b462b261b2513290b4a8a497ba858475b17571948574a79375935293925390427532913275943294a78475849274736476428471
private theorem box26397_4_gram7_checked : box26397_4_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram7_run (by decide +kernel)

private def box26397_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram6_right.bind (run row26397Orientation.signs 27 0x65b17593b1757594736463405410609275325432b1657194709475847364916452935093904284716340639460949674927471647642))).map Grid.toRows)
private def box26397_4_gram8_run0 : Option (Grid 12) := box26397_4_gram8_run0Rows.map Grid.ofRows
private theorem box26397_4_gram8_run0_eq : (box26397_4_gram6_right.bind (run row26397Orientation.signs 27 0x65b17593b1757594736463405410609275325432b1657194709475847364916452935093904284716340639460949674927471647642)) = box26397_4_gram8_run0 := by decide +kernel

private theorem box26397_4_gram8_run : box26397_4_gram6_right.bind (run row26397Orientation.signs 27 0x65b17593b1757594736463405410609275325432b1657194709475847364916452935093904284716340639460949674927471647642) = box26397_4_gram8_run0 :=
  box26397_4_gram8_run0_eq

private def box26397_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram8_run0 0 0 2 4 (-127579046468045) false).map Grid.toRows)
private def box26397_4_gram8_left : Option (Grid 12) := box26397_4_gram8_leftRows.map Grid.ofRows
private theorem box26397_4_gram8_left_eq : splitChild? row26397Orientation.signs box26397_4_gram8_run0 0 0 2 4 (-127579046468045) false = box26397_4_gram8_left := by decide +kernel

private def box26397_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram8_run0 0 0 2 4 (-127579046468045) true).map Grid.toRows)
private def box26397_4_gram8_right : Option (Grid 12) := box26397_4_gram8_rightRows.map Grid.ofRows
private theorem box26397_4_gram8_right_eq : splitChild? row26397Orientation.signs box26397_4_gram8_run0 0 0 2 4 (-127579046468045) true = box26397_4_gram8_right := by decide +kernel

private def box26397_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram8_left.bind (run row26397Orientation.signs 26 0xb942b261b951b251954091405410b476b176b17521949274917452935093b962b4627642904275327132b2517321924032402140))).map Grid.toRows)
private def box26397_4_gram9_run0 : Option (Grid 12) := box26397_4_gram9_run0Rows.map Grid.ofRows
private theorem box26397_4_gram9_run0_eq : (box26397_4_gram8_left.bind (run row26397Orientation.signs 26 0xb942b261b951b251954091405410b476b176b17521949274917452935093b962b4627642904275327132b2517321924032402140)) = box26397_4_gram9_run0 := by decide +kernel

private theorem box26397_4_gram9_run : box26397_4_gram8_left.bind (run row26397Orientation.signs 26 0xb942b261b951b251954091405410b476b176b17521949274917452935093b962b4627642904275327132b2517321924032402140) = box26397_4_gram9_run0 :=
  box26397_4_gram9_run0_eq

def box26397_4_gram9 : Tree 12 := .close 26 0xb942b261b951b251954091405410b476b176b17521949274917452935093b962b4627642904275327132b2517321924032402140
private theorem box26397_4_gram9_checked : box26397_4_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram9_run (by decide +kernel)

private def box26397_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram8_right.bind (run row26397Orientation.signs 32 0xb2a5ba95b974b764b264a2935293ba63a253b4629532b261b25163403240614021403210b497a6b5b9a5b375b17571942194a69375936593a2935293ba739253b9626042953275329132b25165b7a697b37563943294967492747364607276427042))).map Grid.toRows)
private def box26397_4_gram10_run0 : Option (Grid 12) := box26397_4_gram10_run0Rows.map Grid.ofRows
private theorem box26397_4_gram10_run0_eq : (box26397_4_gram8_right.bind (run row26397Orientation.signs 32 0xb2a5ba95b974b764b264a2935293ba63a253b4629532b261b25163403240614021403210b497a6b5b9a5b375b17571942194a69375936593a2935293ba739253b9626042953275329132b25165b7a697b37563943294967492747364607276427042)) = box26397_4_gram10_run0 := by decide +kernel

private def box26397_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram10_run0.bind (run row26397Orientation.signs 17 0xb2a5ba95b974b764b264a2935293ba63a253b4629532b261b2516340324061402140))).map Grid.toRows)
private def box26397_4_gram10_run32 : Option (Grid 12) := box26397_4_gram10_run32Rows.map Grid.ofRows
private theorem box26397_4_gram10_run32_eq : (box26397_4_gram10_run0.bind (run row26397Orientation.signs 17 0xb2a5ba95b974b764b264a2935293ba63a253b4629532b261b2516340324061402140)) = box26397_4_gram10_run32 := by decide +kernel

private theorem box26397_4_gram10_run : box26397_4_gram8_right.bind (run row26397Orientation.signs 49 0xb2a5ba95b974b764b264a2935293ba63a253b4629532b261b25163403240614021403210b497a6b5b9a5b375b17571942194a69375936593a2935293ba739253b9626042953275329132b25165b7a697b37563943294967492747364607276427042) = box26397_4_gram10_run32 :=
  run_from_eq row26397Orientation.signs 32 17 0xb2a5ba95b974b764b264a2935293ba63a253b4629532b261b25163403240614021403210b497a6b5b9a5b375b17571942194a69375936593a2935293ba739253b9626042953275329132b25165b7a697b37563943294967492747364607276427042 box26397_4_gram10_run0_eq (box26397_4_gram10_run32_eq)

def box26397_4_gram10 : Tree 12 := .close 49 0xb2a5ba95b974b764b264a2935293ba63a253b4629532b261b25163403240614021403210b497a6b5b9a5b375b17571942194a69375936593a2935293ba739253b9626042953275329132b25165b7a697b37563943294967492747364607276427042
private theorem box26397_4_gram10_checked : box26397_4_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_4_gram10_run (by decide +kernel)

def box26397_4_gram8 : Tree 12 := .split 27 0x65b17593b1757594736463405410609275325432b1657194709475847364916452935093904284716340639460949674927471647642 2 4 (-127579046468045) box26397_4_gram9 box26397_4_gram10
private theorem box26397_4_gram8_checked : box26397_4_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram8_run box26397_4_gram8_left_eq box26397_4_gram8_right_eq box26397_4_gram9_checked box26397_4_gram10_checked

def box26397_4_gram6 : Tree 12 := .split 6 0x543271945293913263409274 4 7 (-135236266643703) box26397_4_gram7 box26397_4_gram8
private theorem box26397_4_gram6_checked : box26397_4_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram6_run box26397_4_gram6_left_eq box26397_4_gram6_right_eq box26397_4_gram7_checked box26397_4_gram8_checked

def box26397_4_gram4 : Tree 12 := .split 0 0x0 2 4 (-146834289920466) box26397_4_gram5 box26397_4_gram6
private theorem box26397_4_gram4_checked : box26397_4_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram4_run box26397_4_gram4_left_eq box26397_4_gram4_right_eq box26397_4_gram5_checked box26397_4_gram6_checked

def box26397_4_gram2 : Tree 12 := .split 2 0x32402140 4 7 (-158702531986861) box26397_4_gram3 box26397_4_gram4
private theorem box26397_4_gram2_checked : box26397_4_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_4_gram2_run box26397_4_gram2_left_eq box26397_4_gram2_right_eq box26397_4_gram3_checked box26397_4_gram4_checked

private theorem box26397_4_gram11_run : box26397_4_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_4_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_4_gram1_right

private def box26397_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram1_right 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box26397_4_gram11_left : Option (Grid 12) := box26397_4_gram11_leftRows.map Grid.ofRows
private theorem box26397_4_gram11_left_eq : splitChild? row26397Orientation.signs box26397_4_gram1_right 0 0 4 7 (-158702531986861) false = box26397_4_gram11_left := by decide +kernel

private def box26397_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram1_right 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box26397_4_gram11_right : Option (Grid 12) := box26397_4_gram11_rightRows.map Grid.ofRows
private theorem box26397_4_gram11_right_eq : splitChild? row26397Orientation.signs box26397_4_gram1_right 0 0 4 7 (-158702531986861) true = box26397_4_gram11_right := by decide +kernel

private def box26397_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_4_gram12_run0 : Option (Grid 12) := box26397_4_gram12_run0Rows.map Grid.ofRows
private theorem box26397_4_gram12_run0_eq : (box26397_4_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_4_gram12_run0 := by decide +kernel

private theorem box26397_4_gram12_run : box26397_4_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_4_gram12_run0 :=
  box26397_4_gram12_run0_eq

def box26397_4_gram12 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_4_gram12_checked : box26397_4_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram12_run (by decide +kernel)

private def box26397_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram11_right.bind (run row26397Orientation.signs 1 0x9674))).map Grid.toRows)
private def box26397_4_gram13_run0 : Option (Grid 12) := box26397_4_gram13_run0Rows.map Grid.ofRows
private theorem box26397_4_gram13_run0_eq : (box26397_4_gram11_right.bind (run row26397Orientation.signs 1 0x9674)) = box26397_4_gram13_run0 := by decide +kernel

private theorem box26397_4_gram13_run : box26397_4_gram11_right.bind (run row26397Orientation.signs 1 0x9674) = box26397_4_gram13_run0 :=
  box26397_4_gram13_run0_eq

private def box26397_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram13_run0 0 0 2 4 (-63114371471767) false).map Grid.toRows)
private def box26397_4_gram13_left : Option (Grid 12) := box26397_4_gram13_leftRows.map Grid.ofRows
private theorem box26397_4_gram13_left_eq : splitChild? row26397Orientation.signs box26397_4_gram13_run0 0 0 2 4 (-63114371471767) false = box26397_4_gram13_left := by decide +kernel

private def box26397_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram13_run0 0 0 2 4 (-63114371471767) true).map Grid.toRows)
private def box26397_4_gram13_right : Option (Grid 12) := box26397_4_gram13_rightRows.map Grid.ofRows
private theorem box26397_4_gram13_right_eq : splitChild? row26397Orientation.signs box26397_4_gram13_run0 0 0 2 4 (-63114371471767) true = box26397_4_gram13_right := by decide +kernel

private theorem box26397_4_gram14_run : box26397_4_gram13_left.bind (run row26397Orientation.signs 0 0x0) = box26397_4_gram13_left :=
  run_from_zero row26397Orientation.signs 0 box26397_4_gram13_left

private def box26397_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram13_left 0 0 4 7 (-135236266643703) false).map Grid.toRows)
private def box26397_4_gram14_left : Option (Grid 12) := box26397_4_gram14_leftRows.map Grid.ofRows
private theorem box26397_4_gram14_left_eq : splitChild? row26397Orientation.signs box26397_4_gram13_left 0 0 4 7 (-135236266643703) false = box26397_4_gram14_left := by decide +kernel

private def box26397_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram13_left 0 0 4 7 (-135236266643703) true).map Grid.toRows)
private def box26397_4_gram14_right : Option (Grid 12) := box26397_4_gram14_rightRows.map Grid.ofRows
private theorem box26397_4_gram14_right_eq : splitChild? row26397Orientation.signs box26397_4_gram13_left 0 0 4 7 (-135236266643703) true = box26397_4_gram14_right := by decide +kernel

private def box26397_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram14_left.bind (run row26397Orientation.signs 32 0xb064b0838043607276427032b0413240321074a9a4b8b4a8a497ba85b475847521948574a7937593957392537532913221307364326452936340631060727042759470947584904254a973a9a49784973294a78492747642))).map Grid.toRows)
private def box26397_4_gram15_run0 : Option (Grid 12) := box26397_4_gram15_run0Rows.map Grid.ofRows
private theorem box26397_4_gram15_run0_eq : (box26397_4_gram14_left.bind (run row26397Orientation.signs 32 0xb064b0838043607276427032b0413240321074a9a4b8b4a8a497ba85b475847521948574a7937593957392537532913221307364326452936340631060727042759470947584904254a973a9a49784973294a78492747642)) = box26397_4_gram15_run0 := by decide +kernel

private def box26397_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram15_run0.bind (run row26397Orientation.signs 12 0xb064b0838043607276427032b0413240321074a9a4b8b4a8))).map Grid.toRows)
private def box26397_4_gram15_run32 : Option (Grid 12) := box26397_4_gram15_run32Rows.map Grid.ofRows
private theorem box26397_4_gram15_run32_eq : (box26397_4_gram15_run0.bind (run row26397Orientation.signs 12 0xb064b0838043607276427032b0413240321074a9a4b8b4a8)) = box26397_4_gram15_run32 := by decide +kernel

private theorem box26397_4_gram15_run : box26397_4_gram14_left.bind (run row26397Orientation.signs 44 0xb064b0838043607276427032b0413240321074a9a4b8b4a8a497ba85b475847521948574a7937593957392537532913221307364326452936340631060727042759470947584904254a973a9a49784973294a78492747642) = box26397_4_gram15_run32 :=
  run_from_eq row26397Orientation.signs 32 12 0xb064b0838043607276427032b0413240321074a9a4b8b4a8a497ba85b475847521948574a7937593957392537532913221307364326452936340631060727042759470947584904254a973a9a49784973294a78492747642 box26397_4_gram15_run0_eq (box26397_4_gram15_run32_eq)

def box26397_4_gram15 : Tree 12 := .close 44 0xb064b0838043607276427032b0413240321074a9a4b8b4a8a497ba85b475847521948574a7937593957392537532913221307364326452936340631060727042759470947584904254a973a9a49784973294a78492747642
private theorem box26397_4_gram15_checked : box26397_4_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram15_run (by decide +kernel)

private def box26397_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram14_right.bind (run row26397Orientation.signs 32 0xb375b175b16575a3a793a2935293925395327532b0617160759475847184736432645293847154613260634073206310718465936072704284716340719470949164706460929042967492747642))).map Grid.toRows)
private def box26397_4_gram16_run0 : Option (Grid 12) := box26397_4_gram16_run0Rows.map Grid.ofRows
private theorem box26397_4_gram16_run0_eq : (box26397_4_gram14_right.bind (run row26397Orientation.signs 32 0xb375b175b16575a3a793a2935293925395327532b0617160759475847184736432645293847154613260634073206310718465936072704284716340719470949164706460929042967492747642)) = box26397_4_gram16_run0 := by decide +kernel

private def box26397_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram16_run0.bind (run row26397Orientation.signs 7 0xb375b175b16575a3a793a2935293))).map Grid.toRows)
private def box26397_4_gram16_run32 : Option (Grid 12) := box26397_4_gram16_run32Rows.map Grid.ofRows
private theorem box26397_4_gram16_run32_eq : (box26397_4_gram16_run0.bind (run row26397Orientation.signs 7 0xb375b175b16575a3a793a2935293)) = box26397_4_gram16_run32 := by decide +kernel

private theorem box26397_4_gram16_run : box26397_4_gram14_right.bind (run row26397Orientation.signs 39 0xb375b175b16575a3a793a2935293925395327532b0617160759475847184736432645293847154613260634073206310718465936072704284716340719470949164706460929042967492747642) = box26397_4_gram16_run32 :=
  run_from_eq row26397Orientation.signs 32 7 0xb375b175b16575a3a793a2935293925395327532b0617160759475847184736432645293847154613260634073206310718465936072704284716340719470949164706460929042967492747642 box26397_4_gram16_run0_eq (box26397_4_gram16_run32_eq)

private def box26397_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram16_run32 0 0 2 4 (-85719087243696) false).map Grid.toRows)
private def box26397_4_gram16_left : Option (Grid 12) := box26397_4_gram16_leftRows.map Grid.ofRows
private theorem box26397_4_gram16_left_eq : splitChild? row26397Orientation.signs box26397_4_gram16_run32 0 0 2 4 (-85719087243696) false = box26397_4_gram16_left := by decide +kernel

private def box26397_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram16_run32 0 0 2 4 (-85719087243696) true).map Grid.toRows)
private def box26397_4_gram16_right : Option (Grid 12) := box26397_4_gram16_rightRows.map Grid.ofRows
private theorem box26397_4_gram16_right_eq : splitChild? row26397Orientation.signs box26397_4_gram16_run32 0 0 2 4 (-85719087243696) true = box26397_4_gram16_right := by decide +kernel

private def box26397_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram16_left.bind (run row26397Orientation.signs 26 0xb096907696b5b9a56593ba73953265b1b061b960964032406140967492743264b0838073b96296427642904270426042b2512140))).map Grid.toRows)
private def box26397_4_gram17_run0 : Option (Grid 12) := box26397_4_gram17_run0Rows.map Grid.ofRows
private theorem box26397_4_gram17_run0_eq : (box26397_4_gram16_left.bind (run row26397Orientation.signs 26 0xb096907696b5b9a56593ba73953265b1b061b960964032406140967492743264b0838073b96296427642904270426042b2512140)) = box26397_4_gram17_run0 := by decide +kernel

private theorem box26397_4_gram17_run : box26397_4_gram16_left.bind (run row26397Orientation.signs 26 0xb096907696b5b9a56593ba73953265b1b061b960964032406140967492743264b0838073b96296427642904270426042b2512140) = box26397_4_gram17_run0 :=
  box26397_4_gram17_run0_eq

def box26397_4_gram17 : Tree 12 := .close 26 0xb096907696b5b9a56593ba73953265b1b061b960964032406140967492743264b0838073b96296427642904270426042b2512140
private theorem box26397_4_gram17_checked : box26397_4_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram17_run (by decide +kernel)

private def box26397_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram16_right.bind (run row26397Orientation.signs 7 0x927492a3a293a253934232407420))).map Grid.toRows)
private def box26397_4_gram18_run0 : Option (Grid 12) := box26397_4_gram18_run0Rows.map Grid.ofRows
private theorem box26397_4_gram18_run0_eq : (box26397_4_gram16_right.bind (run row26397Orientation.signs 7 0x927492a3a293a253934232407420)) = box26397_4_gram18_run0 := by decide +kernel

private theorem box26397_4_gram18_run : box26397_4_gram16_right.bind (run row26397Orientation.signs 7 0x927492a3a293a253934232407420) = box26397_4_gram18_run0 :=
  box26397_4_gram18_run0_eq

def box26397_4_gram18 : Tree 12 := .close 7 0x927492a3a293a253934232407420
private theorem box26397_4_gram18_checked : box26397_4_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box26397_4_gram18_run (by decide +kernel)

def box26397_4_gram16 : Tree 12 := .split 39 0xb375b175b16575a3a793a2935293925395327532b0617160759475847184736432645293847154613260634073206310718465936072704284716340719470949164706460929042967492747642 2 4 (-85719087243696) box26397_4_gram17 box26397_4_gram18
private theorem box26397_4_gram16_checked : box26397_4_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram16_run box26397_4_gram16_left_eq box26397_4_gram16_right_eq box26397_4_gram17_checked box26397_4_gram18_checked

def box26397_4_gram14 : Tree 12 := .split 0 0x0 4 7 (-135236266643703) box26397_4_gram15 box26397_4_gram16
private theorem box26397_4_gram14_checked : box26397_4_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_4_gram14_run box26397_4_gram14_left_eq box26397_4_gram14_right_eq box26397_4_gram15_checked box26397_4_gram16_checked

private def box26397_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram13_right.bind (run row26397Orientation.signs 10 0x4297925332403290321090622160964090429274))).map Grid.toRows)
private def box26397_4_gram19_run0 : Option (Grid 12) := box26397_4_gram19_run0Rows.map Grid.ofRows
private theorem box26397_4_gram19_run0_eq : (box26397_4_gram13_right.bind (run row26397Orientation.signs 10 0x4297925332403290321090622160964090429274)) = box26397_4_gram19_run0 := by decide +kernel

private theorem box26397_4_gram19_run : box26397_4_gram13_right.bind (run row26397Orientation.signs 10 0x4297925332403290321090622160964090429274) = box26397_4_gram19_run0 :=
  box26397_4_gram19_run0_eq

def box26397_4_gram19 : Tree 12 := .close 10 0x4297925332403290321090622160964090429274
private theorem box26397_4_gram19_checked : box26397_4_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box26397_4_gram19_run (by decide +kernel)

def box26397_4_gram13 : Tree 12 := .split 1 0x9674 2 4 (-63114371471767) box26397_4_gram14 box26397_4_gram19
private theorem box26397_4_gram13_checked : box26397_4_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram13_run box26397_4_gram13_left_eq box26397_4_gram13_right_eq box26397_4_gram14_checked box26397_4_gram19_checked

def box26397_4_gram11 : Tree 12 := .split 0 0x0 4 7 (-158702531986861) box26397_4_gram12 box26397_4_gram13
private theorem box26397_4_gram11_checked : box26397_4_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram11_run box26397_4_gram11_left_eq box26397_4_gram11_right_eq box26397_4_gram12_checked box26397_4_gram13_checked

def box26397_4_gram1 : Tree 12 := .split 1 0xa784 2 4 (-108323803015624) box26397_4_gram2 box26397_4_gram11
private theorem box26397_4_gram1_checked : box26397_4_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_4_gram1_run box26397_4_gram1_left_eq box26397_4_gram1_right_eq box26397_4_gram2_checked box26397_4_gram11_checked

private theorem box26397_4_gram20_run : box26397_4_gram0_right.bind (run row26397Orientation.signs 0 0x0) = box26397_4_gram0_right :=
  run_from_zero row26397Orientation.signs 0 box26397_4_gram0_right

private def box26397_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram0_right 0 0 2 4 (-108323803015624) false).map Grid.toRows)
private def box26397_4_gram20_left : Option (Grid 12) := box26397_4_gram20_leftRows.map Grid.ofRows
private theorem box26397_4_gram20_left_eq : splitChild? row26397Orientation.signs box26397_4_gram0_right 0 0 2 4 (-108323803015624) false = box26397_4_gram20_left := by decide +kernel

private def box26397_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram0_right 0 0 2 4 (-108323803015624) true).map Grid.toRows)
private def box26397_4_gram20_right : Option (Grid 12) := box26397_4_gram20_rightRows.map Grid.ofRows
private theorem box26397_4_gram20_right_eq : splitChild? row26397Orientation.signs box26397_4_gram0_right 0 0 2 4 (-108323803015624) true = box26397_4_gram20_right := by decide +kernel

private def box26397_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram20_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_4_gram21_run0 : Option (Grid 12) := box26397_4_gram21_run0Rows.map Grid.ofRows
private theorem box26397_4_gram21_run0_eq : (box26397_4_gram20_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_4_gram21_run0 := by decide +kernel

private theorem box26397_4_gram21_run : box26397_4_gram20_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_4_gram21_run0 :=
  box26397_4_gram21_run0_eq

private def box26397_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram21_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box26397_4_gram21_left : Option (Grid 12) := box26397_4_gram21_leftRows.map Grid.ofRows
private theorem box26397_4_gram21_left_eq : splitChild? row26397Orientation.signs box26397_4_gram21_run0 0 0 4 7 (-64837470614227) false = box26397_4_gram21_left := by decide +kernel

private def box26397_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram21_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box26397_4_gram21_right : Option (Grid 12) := box26397_4_gram21_rightRows.map Grid.ofRows
private theorem box26397_4_gram21_right_eq : splitChild? row26397Orientation.signs box26397_4_gram21_run0 0 0 4 7 (-64837470614227) true = box26397_4_gram21_right := by decide +kernel

private theorem box26397_4_gram22_run : box26397_4_gram21_left.bind (run row26397Orientation.signs 0 0x0) = box26397_4_gram21_left :=
  run_from_zero row26397Orientation.signs 0 box26397_4_gram21_left

private def box26397_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram21_left 0 0 2 4 (-146834289920466) false).map Grid.toRows)
private def box26397_4_gram22_left : Option (Grid 12) := box26397_4_gram22_leftRows.map Grid.ofRows
private theorem box26397_4_gram22_left_eq : splitChild? row26397Orientation.signs box26397_4_gram21_left 0 0 2 4 (-146834289920466) false = box26397_4_gram22_left := by decide +kernel

private def box26397_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram21_left 0 0 2 4 (-146834289920466) true).map Grid.toRows)
private def box26397_4_gram22_right : Option (Grid 12) := box26397_4_gram22_rightRows.map Grid.ofRows
private theorem box26397_4_gram22_right_eq : splitChild? row26397Orientation.signs box26397_4_gram21_left 0 0 2 4 (-146834289920466) true = box26397_4_gram22_right := by decide +kernel

private def box26397_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram22_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_4_gram23_run0 : Option (Grid 12) := box26397_4_gram23_run0Rows.map Grid.ofRows
private theorem box26397_4_gram23_run0_eq : (box26397_4_gram22_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_4_gram23_run0 := by decide +kernel

private theorem box26397_4_gram23_run : box26397_4_gram22_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_4_gram23_run0 :=
  box26397_4_gram23_run0_eq

def box26397_4_gram23 : Tree 12 := .close 1 0x4120
private theorem box26397_4_gram23_checked : box26397_4_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram23_run (by decide +kernel)

private def box26397_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram22_right.bind (run row26397Orientation.signs 1 0x7042))).map Grid.toRows)
private def box26397_4_gram24_run0 : Option (Grid 12) := box26397_4_gram24_run0Rows.map Grid.ofRows
private theorem box26397_4_gram24_run0_eq : (box26397_4_gram22_right.bind (run row26397Orientation.signs 1 0x7042)) = box26397_4_gram24_run0 := by decide +kernel

private theorem box26397_4_gram24_run : box26397_4_gram22_right.bind (run row26397Orientation.signs 1 0x7042) = box26397_4_gram24_run0 :=
  box26397_4_gram24_run0_eq

private def box26397_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram24_run0 0 0 4 7 (-88303735957386) false).map Grid.toRows)
private def box26397_4_gram24_left : Option (Grid 12) := box26397_4_gram24_leftRows.map Grid.ofRows
private theorem box26397_4_gram24_left_eq : splitChild? row26397Orientation.signs box26397_4_gram24_run0 0 0 4 7 (-88303735957386) false = box26397_4_gram24_left := by decide +kernel

private def box26397_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram24_run0 0 0 4 7 (-88303735957386) true).map Grid.toRows)
private def box26397_4_gram24_right : Option (Grid 12) := box26397_4_gram24_rightRows.map Grid.ofRows
private theorem box26397_4_gram24_right_eq : splitChild? row26397Orientation.signs box26397_4_gram24_run0 0 0 4 7 (-88303735957386) true = box26397_4_gram24_right := by decide +kernel

private def box26397_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram24_left.bind (run row26397Orientation.signs 17 0x65b1b16565b1b1657194709491649064659352936340a29763946094967492747642))).map Grid.toRows)
private def box26397_4_gram25_run0 : Option (Grid 12) := box26397_4_gram25_run0Rows.map Grid.ofRows
private theorem box26397_4_gram25_run0_eq : (box26397_4_gram24_left.bind (run row26397Orientation.signs 17 0x65b1b16565b1b1657194709491649064659352936340a29763946094967492747642)) = box26397_4_gram25_run0 := by decide +kernel

private theorem box26397_4_gram25_run : box26397_4_gram24_left.bind (run row26397Orientation.signs 17 0x65b1b16565b1b1657194709491649064659352936340a29763946094967492747642) = box26397_4_gram25_run0 :=
  box26397_4_gram25_run0_eq

private def box26397_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram25_run0 0 0 2 4 (-127579046468045) false).map Grid.toRows)
private def box26397_4_gram25_left : Option (Grid 12) := box26397_4_gram25_leftRows.map Grid.ofRows
private theorem box26397_4_gram25_left_eq : splitChild? row26397Orientation.signs box26397_4_gram25_run0 0 0 2 4 (-127579046468045) false = box26397_4_gram25_left := by decide +kernel

private def box26397_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram25_run0 0 0 2 4 (-127579046468045) true).map Grid.toRows)
private def box26397_4_gram25_right : Option (Grid 12) := box26397_4_gram25_rightRows.map Grid.ofRows
private theorem box26397_4_gram25_right_eq : splitChild? row26397Orientation.signs box26397_4_gram25_run0 0 0 2 4 (-127579046468045) true = box26397_4_gram25_right := by decide +kernel

private def box26397_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram25_left.bind (run row26397Orientation.signs 15 0x7641762171b661b5b165659365b16340b176639460949674716476422140))).map Grid.toRows)
private def box26397_4_gram26_run0 : Option (Grid 12) := box26397_4_gram26_run0Rows.map Grid.ofRows
private theorem box26397_4_gram26_run0_eq : (box26397_4_gram25_left.bind (run row26397Orientation.signs 15 0x7641762171b661b5b165659365b16340b176639460949674716476422140)) = box26397_4_gram26_run0 := by decide +kernel

private theorem box26397_4_gram26_run : box26397_4_gram25_left.bind (run row26397Orientation.signs 15 0x7641762171b661b5b165659365b16340b176639460949674716476422140) = box26397_4_gram26_run0 :=
  box26397_4_gram26_run0_eq

def box26397_4_gram26 : Tree 12 := .close 15 0x7641762171b661b5b165659365b16340b176639460949674716476422140
private theorem box26397_4_gram26_checked : box26397_4_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram26_run (by decide +kernel)

private def box26397_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram25_right.bind (run row26397Orientation.signs 32 0xb79696b5b9a5ba74b974b9646593a7537342634295327532a43265b1634032403210b476b176b1657594219473646593a29352936092543291327581b4719640634071203210639421946094967492747642))).map Grid.toRows)
private def box26397_4_gram27_run0 : Option (Grid 12) := box26397_4_gram27_run0Rows.map Grid.ofRows
private theorem box26397_4_gram27_run0_eq : (box26397_4_gram25_right.bind (run row26397Orientation.signs 32 0xb79696b5b9a5ba74b974b9646593a7537342634295327532a43265b1634032403210b476b176b1657594219473646593a29352936092543291327581b4719640634071203210639421946094967492747642)) = box26397_4_gram27_run0 := by decide +kernel

private def box26397_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram27_run0.bind (run row26397Orientation.signs 9 0xb79696b5b9a5ba74b974b9646593a7537342))).map Grid.toRows)
private def box26397_4_gram27_run32 : Option (Grid 12) := box26397_4_gram27_run32Rows.map Grid.ofRows
private theorem box26397_4_gram27_run32_eq : (box26397_4_gram27_run0.bind (run row26397Orientation.signs 9 0xb79696b5b9a5ba74b974b9646593a7537342)) = box26397_4_gram27_run32 := by decide +kernel

private theorem box26397_4_gram27_run : box26397_4_gram25_right.bind (run row26397Orientation.signs 41 0xb79696b5b9a5ba74b974b9646593a7537342634295327532a43265b1634032403210b476b176b1657594219473646593a29352936092543291327581b4719640634071203210639421946094967492747642) = box26397_4_gram27_run32 :=
  run_from_eq row26397Orientation.signs 32 9 0xb79696b5b9a5ba74b974b9646593a7537342634295327532a43265b1634032403210b476b176b1657594219473646593a29352936092543291327581b4719640634071203210639421946094967492747642 box26397_4_gram27_run0_eq (box26397_4_gram27_run32_eq)

def box26397_4_gram27 : Tree 12 := .close 41 0xb79696b5b9a5ba74b974b9646593a7537342634295327532a43265b1634032403210b476b176b1657594219473646593a29352936092543291327581b4719640634071203210639421946094967492747642
private theorem box26397_4_gram27_checked : box26397_4_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box26397_4_gram27_run (by decide +kernel)

def box26397_4_gram25 : Tree 12 := .split 17 0x65b1b16565b1b1657194709491649064659352936340a29763946094967492747642 2 4 (-127579046468045) box26397_4_gram26 box26397_4_gram27
private theorem box26397_4_gram25_checked : box26397_4_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box26397_4_gram25_run box26397_4_gram25_left_eq box26397_4_gram25_right_eq box26397_4_gram26_checked box26397_4_gram27_checked

private theorem box26397_4_gram28_run : box26397_4_gram24_right.bind (run row26397Orientation.signs 0 0x0) = box26397_4_gram24_right :=
  run_from_zero row26397Orientation.signs 0 box26397_4_gram24_right

private def box26397_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram24_right 0 0 2 4 (-127579046468045) false).map Grid.toRows)
private def box26397_4_gram28_left : Option (Grid 12) := box26397_4_gram28_leftRows.map Grid.ofRows
private theorem box26397_4_gram28_left_eq : splitChild? row26397Orientation.signs box26397_4_gram24_right 0 0 2 4 (-127579046468045) false = box26397_4_gram28_left := by decide +kernel

private def box26397_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram24_right 0 0 2 4 (-127579046468045) true).map Grid.toRows)
private def box26397_4_gram28_right : Option (Grid 12) := box26397_4_gram28_rightRows.map Grid.ofRows
private theorem box26397_4_gram28_right_eq : splitChild? row26397Orientation.signs box26397_4_gram24_right 0 0 2 4 (-127579046468045) true = box26397_4_gram28_right := by decide +kernel

private def box26397_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram28_left.bind (run row26397Orientation.signs 19 0x61b56593b140b074b043b05150216340b476b176639471946094967471645293764232402140))).map Grid.toRows)
private def box26397_4_gram29_run0 : Option (Grid 12) := box26397_4_gram29_run0Rows.map Grid.ofRows
private theorem box26397_4_gram29_run0_eq : (box26397_4_gram28_left.bind (run row26397Orientation.signs 19 0x61b56593b140b074b043b05150216340b476b176639471946094967471645293764232402140)) = box26397_4_gram29_run0 := by decide +kernel

private theorem box26397_4_gram29_run : box26397_4_gram28_left.bind (run row26397Orientation.signs 19 0x61b56593b140b074b043b05150216340b476b176639471946094967471645293764232402140) = box26397_4_gram29_run0 :=
  box26397_4_gram29_run0_eq

def box26397_4_gram29 : Tree 12 := .close 19 0x61b56593b140b074b043b05150216340b476b176639471946094967471645293764232402140
private theorem box26397_4_gram29_checked : box26397_4_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram29_run (by decide +kernel)

private def box26397_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram28_right.bind (run row26397Orientation.signs 28 0xb1656593956365b16341b17661b5b165b140713070b4b043b395b9a5ba73b340b074b9647364b0646593b0436340b4766394609496747642))).map Grid.toRows)
private def box26397_4_gram30_run0 : Option (Grid 12) := box26397_4_gram30_run0Rows.map Grid.ofRows
private theorem box26397_4_gram30_run0_eq : (box26397_4_gram28_right.bind (run row26397Orientation.signs 28 0xb1656593956365b16341b17661b5b165b140713070b4b043b395b9a5ba73b340b074b9647364b0646593b0436340b4766394609496747642)) = box26397_4_gram30_run0 := by decide +kernel

private theorem box26397_4_gram30_run : box26397_4_gram28_right.bind (run row26397Orientation.signs 28 0xb1656593956365b16341b17661b5b165b140713070b4b043b395b9a5ba73b340b074b9647364b0646593b0436340b4766394609496747642) = box26397_4_gram30_run0 :=
  box26397_4_gram30_run0_eq

def box26397_4_gram30 : Tree 12 := .close 28 0xb1656593956365b16341b17661b5b165b140713070b4b043b395b9a5ba73b340b074b9647364b0646593b0436340b4766394609496747642
private theorem box26397_4_gram30_checked : box26397_4_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box26397_4_gram30_run (by decide +kernel)

def box26397_4_gram28 : Tree 12 := .split 0 0x0 2 4 (-127579046468045) box26397_4_gram29 box26397_4_gram30
private theorem box26397_4_gram28_checked : box26397_4_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram28_run box26397_4_gram28_left_eq box26397_4_gram28_right_eq box26397_4_gram29_checked box26397_4_gram30_checked

def box26397_4_gram24 : Tree 12 := .split 1 0x7042 4 7 (-88303735957386) box26397_4_gram25 box26397_4_gram28
private theorem box26397_4_gram24_checked : box26397_4_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram24_run box26397_4_gram24_left_eq box26397_4_gram24_right_eq box26397_4_gram25_checked box26397_4_gram28_checked

def box26397_4_gram22 : Tree 12 := .split 0 0x0 2 4 (-146834289920466) box26397_4_gram23 box26397_4_gram24
private theorem box26397_4_gram22_checked : box26397_4_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box26397_4_gram22_run box26397_4_gram22_left_eq box26397_4_gram22_right_eq box26397_4_gram23_checked box26397_4_gram24_checked

private theorem box26397_4_gram31_run : box26397_4_gram21_right.bind (run row26397Orientation.signs 0 0x0) = box26397_4_gram21_right :=
  run_from_zero row26397Orientation.signs 0 box26397_4_gram21_right

private def box26397_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram21_right 0 0 2 4 (-146834289920466) false).map Grid.toRows)
private def box26397_4_gram31_left : Option (Grid 12) := box26397_4_gram31_leftRows.map Grid.ofRows
private theorem box26397_4_gram31_left_eq : splitChild? row26397Orientation.signs box26397_4_gram21_right 0 0 2 4 (-146834289920466) false = box26397_4_gram31_left := by decide +kernel

private def box26397_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram21_right 0 0 2 4 (-146834289920466) true).map Grid.toRows)
private def box26397_4_gram31_right : Option (Grid 12) := box26397_4_gram31_rightRows.map Grid.ofRows
private theorem box26397_4_gram31_right_eq : splitChild? row26397Orientation.signs box26397_4_gram21_right 0 0 2 4 (-146834289920466) true = box26397_4_gram31_right := by decide +kernel

private def box26397_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram31_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_4_gram32_run0 : Option (Grid 12) := box26397_4_gram32_run0Rows.map Grid.ofRows
private theorem box26397_4_gram32_run0_eq : (box26397_4_gram31_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_4_gram32_run0 := by decide +kernel

private theorem box26397_4_gram32_run : box26397_4_gram31_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_4_gram32_run0 :=
  box26397_4_gram32_run0_eq

def box26397_4_gram32 : Tree 12 := .close 1 0x4120
private theorem box26397_4_gram32_checked : box26397_4_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram32_run (by decide +kernel)

private def box26397_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram31_right.bind (run row26397Orientation.signs 1 0xb061))).map Grid.toRows)
private def box26397_4_gram33_run0 : Option (Grid 12) := box26397_4_gram33_run0Rows.map Grid.ofRows
private theorem box26397_4_gram33_run0_eq : (box26397_4_gram31_right.bind (run row26397Orientation.signs 1 0xb061)) = box26397_4_gram33_run0 := by decide +kernel

private theorem box26397_4_gram33_run : box26397_4_gram31_right.bind (run row26397Orientation.signs 1 0xb061) = box26397_4_gram33_run0 :=
  box26397_4_gram33_run0_eq

private def box26397_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram33_run0 0 0 4 7 (-41371205271069) false).map Grid.toRows)
private def box26397_4_gram33_left : Option (Grid 12) := box26397_4_gram33_leftRows.map Grid.ofRows
private theorem box26397_4_gram33_left_eq : splitChild? row26397Orientation.signs box26397_4_gram33_run0 0 0 4 7 (-41371205271069) false = box26397_4_gram33_left := by decide +kernel

private def box26397_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram33_run0 0 0 4 7 (-41371205271069) true).map Grid.toRows)
private def box26397_4_gram33_right : Option (Grid 12) := box26397_4_gram33_rightRows.map Grid.ofRows
private theorem box26397_4_gram33_right_eq : splitChild? row26397Orientation.signs box26397_4_gram33_run0 0 0 4 7 (-41371205271069) true = box26397_4_gram33_right := by decide +kernel

private def box26397_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram33_left.bind (run row26397Orientation.signs 8 0xb074b964a297b476a784967492747642))).map Grid.toRows)
private def box26397_4_gram34_run0 : Option (Grid 12) := box26397_4_gram34_run0Rows.map Grid.ofRows
private theorem box26397_4_gram34_run0_eq : (box26397_4_gram33_left.bind (run row26397Orientation.signs 8 0xb074b964a297b476a784967492747642)) = box26397_4_gram34_run0 := by decide +kernel

private theorem box26397_4_gram34_run : box26397_4_gram33_left.bind (run row26397Orientation.signs 8 0xb074b964a297b476a784967492747642) = box26397_4_gram34_run0 :=
  box26397_4_gram34_run0_eq

private def box26397_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram34_run0 0 0 2 4 (-127579046468045) false).map Grid.toRows)
private def box26397_4_gram34_left : Option (Grid 12) := box26397_4_gram34_leftRows.map Grid.ofRows
private theorem box26397_4_gram34_left_eq : splitChild? row26397Orientation.signs box26397_4_gram34_run0 0 0 2 4 (-127579046468045) false = box26397_4_gram34_left := by decide +kernel

private def box26397_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram34_run0 0 0 2 4 (-127579046468045) true).map Grid.toRows)
private def box26397_4_gram34_right : Option (Grid 12) := box26397_4_gram34_rightRows.map Grid.ofRows
private theorem box26397_4_gram34_right_eq : splitChild? row26397Orientation.signs box26397_4_gram34_run0 0 0 2 4 (-127579046468045) true = box26397_4_gram34_right := by decide +kernel

private def box26397_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram34_left.bind (run row26397Orientation.signs 20 0xba93ba53b953ba81b340b140b9a5b074ba83b043a132b340b976b4769674a293b043764232402140))).map Grid.toRows)
private def box26397_4_gram35_run0 : Option (Grid 12) := box26397_4_gram35_run0Rows.map Grid.ofRows
private theorem box26397_4_gram35_run0_eq : (box26397_4_gram34_left.bind (run row26397Orientation.signs 20 0xba93ba53b953ba81b340b140b9a5b074ba83b043a132b340b976b4769674a293b043764232402140)) = box26397_4_gram35_run0 := by decide +kernel

private theorem box26397_4_gram35_run : box26397_4_gram34_left.bind (run row26397Orientation.signs 20 0xba93ba53b953ba81b340b140b9a5b074ba83b043a132b340b976b4769674a293b043764232402140) = box26397_4_gram35_run0 :=
  box26397_4_gram35_run0_eq

def box26397_4_gram35 : Tree 12 := .close 20 0xba93ba53b953ba81b340b140b9a5b074ba83b043a132b340b976b4769674a293b043764232402140
private theorem box26397_4_gram35_checked : box26397_4_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram35_run (by decide +kernel)

private def box26397_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram34_right.bind (run row26397Orientation.signs 22 0x60416021214021b661b5b165659365b1b140b274b074b143b043b3406340b476b16563946094967460747642))).map Grid.toRows)
private def box26397_4_gram36_run0 : Option (Grid 12) := box26397_4_gram36_run0Rows.map Grid.ofRows
private theorem box26397_4_gram36_run0_eq : (box26397_4_gram34_right.bind (run row26397Orientation.signs 22 0x60416021214021b661b5b165659365b1b140b274b074b143b043b3406340b476b16563946094967460747642)) = box26397_4_gram36_run0 := by decide +kernel

private theorem box26397_4_gram36_run : box26397_4_gram34_right.bind (run row26397Orientation.signs 22 0x60416021214021b661b5b165659365b1b140b274b074b143b043b3406340b476b16563946094967460747642) = box26397_4_gram36_run0 :=
  box26397_4_gram36_run0_eq

def box26397_4_gram36 : Tree 12 := .close 22 0x60416021214021b661b5b165659365b1b140b274b074b143b043b3406340b476b16563946094967460747642
private theorem box26397_4_gram36_checked : box26397_4_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box26397_4_gram36_run (by decide +kernel)

def box26397_4_gram34 : Tree 12 := .split 8 0xb074b964a297b476a784967492747642 2 4 (-127579046468045) box26397_4_gram35 box26397_4_gram36
private theorem box26397_4_gram34_checked : box26397_4_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box26397_4_gram34_run box26397_4_gram34_left_eq box26397_4_gram34_right_eq box26397_4_gram35_checked box26397_4_gram36_checked

private def box26397_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram33_right.bind (run row26397Orientation.signs 9 0xb165b143b34070b4b074b043b47692747642))).map Grid.toRows)
private def box26397_4_gram37_run0 : Option (Grid 12) := box26397_4_gram37_run0Rows.map Grid.ofRows
private theorem box26397_4_gram37_run0_eq : (box26397_4_gram33_right.bind (run row26397Orientation.signs 9 0xb165b143b34070b4b074b043b47692747642)) = box26397_4_gram37_run0 := by decide +kernel

private theorem box26397_4_gram37_run : box26397_4_gram33_right.bind (run row26397Orientation.signs 9 0xb165b143b34070b4b074b043b47692747642) = box26397_4_gram37_run0 :=
  box26397_4_gram37_run0_eq

private def box26397_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram37_run0 0 0 2 4 (-127579046468045) false).map Grid.toRows)
private def box26397_4_gram37_left : Option (Grid 12) := box26397_4_gram37_leftRows.map Grid.ofRows
private theorem box26397_4_gram37_left_eq : splitChild? row26397Orientation.signs box26397_4_gram37_run0 0 0 2 4 (-127579046468045) false = box26397_4_gram37_left := by decide +kernel

private def box26397_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram37_run0 0 0 2 4 (-127579046468045) true).map Grid.toRows)
private def box26397_4_gram37_right : Option (Grid 12) := box26397_4_gram37_rightRows.map Grid.ofRows
private theorem box26397_4_gram37_right_eq : splitChild? row26397Orientation.signs box26397_4_gram37_run0 0 0 2 4 (-127579046468045) true = box26397_4_gram37_right := by decide +kernel

private def box26397_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram37_left.bind (run row26397Orientation.signs 13 0x61b5659396426340b140b4769274607476426042632132402140))).map Grid.toRows)
private def box26397_4_gram38_run0 : Option (Grid 12) := box26397_4_gram38_run0Rows.map Grid.ofRows
private theorem box26397_4_gram38_run0_eq : (box26397_4_gram37_left.bind (run row26397Orientation.signs 13 0x61b5659396426340b140b4769274607476426042632132402140)) = box26397_4_gram38_run0 := by decide +kernel

private theorem box26397_4_gram38_run : box26397_4_gram37_left.bind (run row26397Orientation.signs 13 0x61b5659396426340b140b4769274607476426042632132402140) = box26397_4_gram38_run0 :=
  box26397_4_gram38_run0_eq

def box26397_4_gram38 : Tree 12 := .close 13 0x61b5659396426340b140b4769274607476426042632132402140
private theorem box26397_4_gram38_checked : box26397_4_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram38_run (by decide +kernel)

private def box26397_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram37_right.bind (run row26397Orientation.signs 14 0xb951954154b0b940b14091409130b476b074b9645093907276427042))).map Grid.toRows)
private def box26397_4_gram39_run0 : Option (Grid 12) := box26397_4_gram39_run0Rows.map Grid.ofRows
private theorem box26397_4_gram39_run0_eq : (box26397_4_gram37_right.bind (run row26397Orientation.signs 14 0xb951954154b0b940b14091409130b476b074b9645093907276427042)) = box26397_4_gram39_run0 := by decide +kernel

private theorem box26397_4_gram39_run : box26397_4_gram37_right.bind (run row26397Orientation.signs 14 0xb951954154b0b940b14091409130b476b074b9645093907276427042) = box26397_4_gram39_run0 :=
  box26397_4_gram39_run0_eq

def box26397_4_gram39 : Tree 12 := .close 14 0xb951954154b0b940b14091409130b476b074b9645093907276427042
private theorem box26397_4_gram39_checked : box26397_4_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box26397_4_gram39_run (by decide +kernel)

def box26397_4_gram37 : Tree 12 := .split 9 0xb165b143b34070b4b074b043b47692747642 2 4 (-127579046468045) box26397_4_gram38 box26397_4_gram39
private theorem box26397_4_gram37_checked : box26397_4_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram33_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram37_run box26397_4_gram37_left_eq box26397_4_gram37_right_eq box26397_4_gram38_checked box26397_4_gram39_checked

def box26397_4_gram33 : Tree 12 := .split 1 0xb061 4 7 (-41371205271069) box26397_4_gram34 box26397_4_gram37
private theorem box26397_4_gram33_checked : box26397_4_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram33_run box26397_4_gram33_left_eq box26397_4_gram33_right_eq box26397_4_gram34_checked box26397_4_gram37_checked

def box26397_4_gram31 : Tree 12 := .split 0 0x0 2 4 (-146834289920466) box26397_4_gram32 box26397_4_gram33
private theorem box26397_4_gram31_checked : box26397_4_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram31_run box26397_4_gram31_left_eq box26397_4_gram31_right_eq box26397_4_gram32_checked box26397_4_gram33_checked

def box26397_4_gram21 : Tree 12 := .split 2 0x32402140 4 7 (-64837470614227) box26397_4_gram22 box26397_4_gram31
private theorem box26397_4_gram21_checked : box26397_4_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box26397_4_gram21_run box26397_4_gram21_left_eq box26397_4_gram21_right_eq box26397_4_gram22_checked box26397_4_gram31_checked

private theorem box26397_4_gram40_run : box26397_4_gram20_right.bind (run row26397Orientation.signs 0 0x0) = box26397_4_gram20_right :=
  run_from_zero row26397Orientation.signs 0 box26397_4_gram20_right

private def box26397_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram20_right 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box26397_4_gram40_left : Option (Grid 12) := box26397_4_gram40_leftRows.map Grid.ofRows
private theorem box26397_4_gram40_left_eq : splitChild? row26397Orientation.signs box26397_4_gram20_right 0 0 4 7 (-64837470614227) false = box26397_4_gram40_left := by decide +kernel

private def box26397_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram20_right 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box26397_4_gram40_right : Option (Grid 12) := box26397_4_gram40_rightRows.map Grid.ofRows
private theorem box26397_4_gram40_right_eq : splitChild? row26397Orientation.signs box26397_4_gram20_right 0 0 4 7 (-64837470614227) true = box26397_4_gram40_right := by decide +kernel

private theorem box26397_4_gram41_run : box26397_4_gram40_left.bind (run row26397Orientation.signs 0 0x0) = box26397_4_gram40_left :=
  run_from_zero row26397Orientation.signs 0 box26397_4_gram40_left

private def box26397_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram40_left 0 0 2 4 (-63114371471767) false).map Grid.toRows)
private def box26397_4_gram41_left : Option (Grid 12) := box26397_4_gram41_leftRows.map Grid.ofRows
private theorem box26397_4_gram41_left_eq : splitChild? row26397Orientation.signs box26397_4_gram40_left 0 0 2 4 (-63114371471767) false = box26397_4_gram41_left := by decide +kernel

private def box26397_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram40_left 0 0 2 4 (-63114371471767) true).map Grid.toRows)
private def box26397_4_gram41_right : Option (Grid 12) := box26397_4_gram41_rightRows.map Grid.ofRows
private theorem box26397_4_gram41_right_eq : splitChild? row26397Orientation.signs box26397_4_gram40_left 0 0 2 4 (-63114371471767) true = box26397_4_gram41_right := by decide +kernel

private theorem box26397_4_gram42_run : box26397_4_gram41_left.bind (run row26397Orientation.signs 0 0x0) = box26397_4_gram41_left :=
  run_from_zero row26397Orientation.signs 0 box26397_4_gram41_left

private def box26397_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram41_left 0 0 4 7 (-88303735957386) false).map Grid.toRows)
private def box26397_4_gram42_left : Option (Grid 12) := box26397_4_gram42_leftRows.map Grid.ofRows
private theorem box26397_4_gram42_left_eq : splitChild? row26397Orientation.signs box26397_4_gram41_left 0 0 4 7 (-88303735957386) false = box26397_4_gram42_left := by decide +kernel

private def box26397_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram41_left 0 0 4 7 (-88303735957386) true).map Grid.toRows)
private def box26397_4_gram42_right : Option (Grid 12) := box26397_4_gram42_rightRows.map Grid.ofRows
private theorem box26397_4_gram42_right_eq : splitChild? row26397Orientation.signs box26397_4_gram41_left 0 0 4 7 (-88303735957386) true = box26397_4_gram42_right := by decide +kernel

private def box26397_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram42_left.bind (run row26397Orientation.signs 4 0x9064967492747642))).map Grid.toRows)
private def box26397_4_gram43_run0 : Option (Grid 12) := box26397_4_gram43_run0Rows.map Grid.ofRows
private theorem box26397_4_gram43_run0_eq : (box26397_4_gram42_left.bind (run row26397Orientation.signs 4 0x9064967492747642)) = box26397_4_gram43_run0 := by decide +kernel

private theorem box26397_4_gram43_run : box26397_4_gram42_left.bind (run row26397Orientation.signs 4 0x9064967492747642) = box26397_4_gram43_run0 :=
  box26397_4_gram43_run0_eq

private def box26397_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram43_run0 0 0 2 4 (-85719087243696) false).map Grid.toRows)
private def box26397_4_gram43_left : Option (Grid 12) := box26397_4_gram43_leftRows.map Grid.ofRows
private theorem box26397_4_gram43_left_eq : splitChild? row26397Orientation.signs box26397_4_gram43_run0 0 0 2 4 (-85719087243696) false = box26397_4_gram43_left := by decide +kernel

private def box26397_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram43_run0 0 0 2 4 (-85719087243696) true).map Grid.toRows)
private def box26397_4_gram43_right : Option (Grid 12) := box26397_4_gram43_rightRows.map Grid.ofRows
private theorem box26397_4_gram43_right_eq : splitChild? row26397Orientation.signs box26397_4_gram43_run0 0 0 2 4 (-85719087243696) true = box26397_4_gram43_right := by decide +kernel

private def box26397_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram43_left.bind (run row26397Orientation.signs 32 0xb096b9a5b0955094b084ba7380426042953284325491b47184718271b95196407340924032409140714071203210b387b165219490748074736465935293607276429042704291326340742032106394219470949274b96491647064609290422140))).map Grid.toRows)
private def box26397_4_gram44_run0 : Option (Grid 12) := box26397_4_gram44_run0Rows.map Grid.ofRows
private theorem box26397_4_gram44_run0_eq : (box26397_4_gram43_left.bind (run row26397Orientation.signs 32 0xb096b9a5b0955094b084ba7380426042953284325491b47184718271b95196407340924032409140714071203210b387b165219490748074736465935293607276429042704291326340742032106394219470949274b96491647064609290422140)) = box26397_4_gram44_run0 := by decide +kernel

private def box26397_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram44_run0.bind (run row26397Orientation.signs 17 0xb096b9a5b0955094b084ba7380426042953284325491b47184718271b95196407340))).map Grid.toRows)
private def box26397_4_gram44_run32 : Option (Grid 12) := box26397_4_gram44_run32Rows.map Grid.ofRows
private theorem box26397_4_gram44_run32_eq : (box26397_4_gram44_run0.bind (run row26397Orientation.signs 17 0xb096b9a5b0955094b084ba7380426042953284325491b47184718271b95196407340)) = box26397_4_gram44_run32 := by decide +kernel

private theorem box26397_4_gram44_run : box26397_4_gram43_left.bind (run row26397Orientation.signs 49 0xb096b9a5b0955094b084ba7380426042953284325491b47184718271b95196407340924032409140714071203210b387b165219490748074736465935293607276429042704291326340742032106394219470949274b96491647064609290422140) = box26397_4_gram44_run32 :=
  run_from_eq row26397Orientation.signs 32 17 0xb096b9a5b0955094b084ba7380426042953284325491b47184718271b95196407340924032409140714071203210b387b165219490748074736465935293607276429042704291326340742032106394219470949274b96491647064609290422140 box26397_4_gram44_run0_eq (box26397_4_gram44_run32_eq)

def box26397_4_gram44 : Tree 12 := .close 49 0xb096b9a5b0955094b084ba7380426042953284325491b47184718271b95196407340924032409140714071203210b387b165219490748074736465935293607276429042704291326340742032106394219470949274b96491647064609290422140
private theorem box26397_4_gram44_checked : box26397_4_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram43_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram44_run (by decide +kernel)

private def box26397_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram43_right.bind (run row26397Orientation.signs 6 0x742070947064609276429042))).map Grid.toRows)
private def box26397_4_gram45_run0 : Option (Grid 12) := box26397_4_gram45_run0Rows.map Grid.ofRows
private theorem box26397_4_gram45_run0_eq : (box26397_4_gram43_right.bind (run row26397Orientation.signs 6 0x742070947064609276429042)) = box26397_4_gram45_run0 := by decide +kernel

private theorem box26397_4_gram45_run : box26397_4_gram43_right.bind (run row26397Orientation.signs 6 0x742070947064609276429042) = box26397_4_gram45_run0 :=
  box26397_4_gram45_run0_eq

def box26397_4_gram45 : Tree 12 := .close 6 0x742070947064609276429042
private theorem box26397_4_gram45_checked : box26397_4_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box26397_4_gram45_run (by decide +kernel)

def box26397_4_gram43 : Tree 12 := .split 4 0x9064967492747642 2 4 (-85719087243696) box26397_4_gram44 box26397_4_gram45
private theorem box26397_4_gram43_checked : box26397_4_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram42_left = true :=
  Tree.checkToFrom_split_eq box26397_4_gram43_run box26397_4_gram43_left_eq box26397_4_gram43_right_eq box26397_4_gram44_checked box26397_4_gram45_checked

private def box26397_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram42_right.bind (run row26397Orientation.signs 4 0x6094967492747642))).map Grid.toRows)
private def box26397_4_gram46_run0 : Option (Grid 12) := box26397_4_gram46_run0Rows.map Grid.ofRows
private theorem box26397_4_gram46_run0_eq : (box26397_4_gram42_right.bind (run row26397Orientation.signs 4 0x6094967492747642)) = box26397_4_gram46_run0 := by decide +kernel

private theorem box26397_4_gram46_run : box26397_4_gram42_right.bind (run row26397Orientation.signs 4 0x6094967492747642) = box26397_4_gram46_run0 :=
  box26397_4_gram46_run0_eq

private def box26397_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram46_run0 0 0 2 4 (-85719087243696) false).map Grid.toRows)
private def box26397_4_gram46_left : Option (Grid 12) := box26397_4_gram46_leftRows.map Grid.ofRows
private theorem box26397_4_gram46_left_eq : splitChild? row26397Orientation.signs box26397_4_gram46_run0 0 0 2 4 (-85719087243696) false = box26397_4_gram46_left := by decide +kernel

private def box26397_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram46_run0 0 0 2 4 (-85719087243696) true).map Grid.toRows)
private def box26397_4_gram46_right : Option (Grid 12) := box26397_4_gram46_rightRows.map Grid.ofRows
private theorem box26397_4_gram46_right_eq : splitChild? row26397Orientation.signs box26397_4_gram46_run0 0 0 2 4 (-85719087243696) true = box26397_4_gram46_right := by decide +kernel

private def box26397_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram46_left.bind (run row26397Orientation.signs 8 0x90727042742070969674609276429042))).map Grid.toRows)
private def box26397_4_gram47_run0 : Option (Grid 12) := box26397_4_gram47_run0Rows.map Grid.ofRows
private theorem box26397_4_gram47_run0_eq : (box26397_4_gram46_left.bind (run row26397Orientation.signs 8 0x90727042742070969674609276429042)) = box26397_4_gram47_run0 := by decide +kernel

private theorem box26397_4_gram47_run : box26397_4_gram46_left.bind (run row26397Orientation.signs 8 0x90727042742070969674609276429042) = box26397_4_gram47_run0 :=
  box26397_4_gram47_run0_eq

def box26397_4_gram47 : Tree 12 := .close 8 0x90727042742070969674609276429042
private theorem box26397_4_gram47_checked : box26397_4_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram47_run (by decide +kernel)

private def box26397_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram46_right.bind (run row26397Orientation.signs 4 0x9072706290427042))).map Grid.toRows)
private def box26397_4_gram48_run0 : Option (Grid 12) := box26397_4_gram48_run0Rows.map Grid.ofRows
private theorem box26397_4_gram48_run0_eq : (box26397_4_gram46_right.bind (run row26397Orientation.signs 4 0x9072706290427042)) = box26397_4_gram48_run0 := by decide +kernel

private theorem box26397_4_gram48_run : box26397_4_gram46_right.bind (run row26397Orientation.signs 4 0x9072706290427042) = box26397_4_gram48_run0 :=
  box26397_4_gram48_run0_eq

def box26397_4_gram48 : Tree 12 := .close 4 0x9072706290427042
private theorem box26397_4_gram48_checked : box26397_4_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box26397_4_gram48_run (by decide +kernel)

def box26397_4_gram46 : Tree 12 := .split 4 0x6094967492747642 2 4 (-85719087243696) box26397_4_gram47 box26397_4_gram48
private theorem box26397_4_gram46_checked : box26397_4_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram42_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram46_run box26397_4_gram46_left_eq box26397_4_gram46_right_eq box26397_4_gram47_checked box26397_4_gram48_checked

def box26397_4_gram42 : Tree 12 := .split 0 0x0 4 7 (-88303735957386) box26397_4_gram43 box26397_4_gram46
private theorem box26397_4_gram42_checked : box26397_4_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box26397_4_gram42_run box26397_4_gram42_left_eq box26397_4_gram42_right_eq box26397_4_gram43_checked box26397_4_gram46_checked

private def box26397_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram41_right.bind (run row26397Orientation.signs 2 0x90429274))).map Grid.toRows)
private def box26397_4_gram49_run0 : Option (Grid 12) := box26397_4_gram49_run0Rows.map Grid.ofRows
private theorem box26397_4_gram49_run0_eq : (box26397_4_gram41_right.bind (run row26397Orientation.signs 2 0x90429274)) = box26397_4_gram49_run0 := by decide +kernel

private theorem box26397_4_gram49_run : box26397_4_gram41_right.bind (run row26397Orientation.signs 2 0x90429274) = box26397_4_gram49_run0 :=
  box26397_4_gram49_run0_eq

private def box26397_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram49_run0 0 0 4 7 (-88303735957386) false).map Grid.toRows)
private def box26397_4_gram49_left : Option (Grid 12) := box26397_4_gram49_leftRows.map Grid.ofRows
private theorem box26397_4_gram49_left_eq : splitChild? row26397Orientation.signs box26397_4_gram49_run0 0 0 4 7 (-88303735957386) false = box26397_4_gram49_left := by decide +kernel

private def box26397_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram49_run0 0 0 4 7 (-88303735957386) true).map Grid.toRows)
private def box26397_4_gram49_right : Option (Grid 12) := box26397_4_gram49_rightRows.map Grid.ofRows
private theorem box26397_4_gram49_right_eq : splitChild? row26397Orientation.signs box26397_4_gram49_run0 0 0 4 7 (-88303735957386) true = box26397_4_gram49_right := by decide +kernel

private def box26397_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram49_left.bind (run row26397Orientation.signs 12 0x214021304210219491323290216091409062967492747642))).map Grid.toRows)
private def box26397_4_gram50_run0 : Option (Grid 12) := box26397_4_gram50_run0Rows.map Grid.ofRows
private theorem box26397_4_gram50_run0_eq : (box26397_4_gram49_left.bind (run row26397Orientation.signs 12 0x214021304210219491323290216091409062967492747642)) = box26397_4_gram50_run0 := by decide +kernel

private theorem box26397_4_gram50_run : box26397_4_gram49_left.bind (run row26397Orientation.signs 12 0x214021304210219491323290216091409062967492747642) = box26397_4_gram50_run0 :=
  box26397_4_gram50_run0_eq

def box26397_4_gram50 : Tree 12 := .close 12 0x214021304210219491323290216091409062967492747642
private theorem box26397_4_gram50_checked : box26397_4_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram49_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram50_run (by decide +kernel)

private def box26397_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram49_right.bind (run row26397Orientation.signs 2 0x90727042))).map Grid.toRows)
private def box26397_4_gram51_run0 : Option (Grid 12) := box26397_4_gram51_run0Rows.map Grid.ofRows
private theorem box26397_4_gram51_run0_eq : (box26397_4_gram49_right.bind (run row26397Orientation.signs 2 0x90727042)) = box26397_4_gram51_run0 := by decide +kernel

private theorem box26397_4_gram51_run : box26397_4_gram49_right.bind (run row26397Orientation.signs 2 0x90727042) = box26397_4_gram51_run0 :=
  box26397_4_gram51_run0_eq

def box26397_4_gram51 : Tree 12 := .close 2 0x90727042
private theorem box26397_4_gram51_checked : box26397_4_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box26397_4_gram51_run (by decide +kernel)

def box26397_4_gram49 : Tree 12 := .split 2 0x90429274 4 7 (-88303735957386) box26397_4_gram50 box26397_4_gram51
private theorem box26397_4_gram49_checked : box26397_4_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram49_run box26397_4_gram49_left_eq box26397_4_gram49_right_eq box26397_4_gram50_checked box26397_4_gram51_checked

def box26397_4_gram41 : Tree 12 := .split 0 0x0 2 4 (-63114371471767) box26397_4_gram42 box26397_4_gram49
private theorem box26397_4_gram41_checked : box26397_4_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box26397_4_gram41_run box26397_4_gram41_left_eq box26397_4_gram41_right_eq box26397_4_gram42_checked box26397_4_gram49_checked

private theorem box26397_4_gram52_run : box26397_4_gram40_right.bind (run row26397Orientation.signs 0 0x0) = box26397_4_gram40_right :=
  run_from_zero row26397Orientation.signs 0 box26397_4_gram40_right

private def box26397_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram40_right 0 0 2 4 (-63114371471767) false).map Grid.toRows)
private def box26397_4_gram52_left : Option (Grid 12) := box26397_4_gram52_leftRows.map Grid.ofRows
private theorem box26397_4_gram52_left_eq : splitChild? row26397Orientation.signs box26397_4_gram40_right 0 0 2 4 (-63114371471767) false = box26397_4_gram52_left := by decide +kernel

private def box26397_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram40_right 0 0 2 4 (-63114371471767) true).map Grid.toRows)
private def box26397_4_gram52_right : Option (Grid 12) := box26397_4_gram52_rightRows.map Grid.ofRows
private theorem box26397_4_gram52_right_eq : splitChild? row26397Orientation.signs box26397_4_gram40_right 0 0 2 4 (-63114371471767) true = box26397_4_gram52_right := by decide +kernel

private theorem box26397_4_gram53_run : box26397_4_gram52_left.bind (run row26397Orientation.signs 0 0x0) = box26397_4_gram52_left :=
  run_from_zero row26397Orientation.signs 0 box26397_4_gram52_left

private def box26397_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram52_left 0 0 4 7 (-41371205271069) false).map Grid.toRows)
private def box26397_4_gram53_left : Option (Grid 12) := box26397_4_gram53_leftRows.map Grid.ofRows
private theorem box26397_4_gram53_left_eq : splitChild? row26397Orientation.signs box26397_4_gram52_left 0 0 4 7 (-41371205271069) false = box26397_4_gram53_left := by decide +kernel

private def box26397_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_4_gram52_left 0 0 4 7 (-41371205271069) true).map Grid.toRows)
private def box26397_4_gram53_right : Option (Grid 12) := box26397_4_gram53_rightRows.map Grid.ofRows
private theorem box26397_4_gram53_right_eq : splitChild? row26397Orientation.signs box26397_4_gram52_left 0 0 4 7 (-41371205271069) true = box26397_4_gram53_right := by decide +kernel

private def box26397_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram53_left.bind (run row26397Orientation.signs 10 0x9062604296406094967492749074607476427042))).map Grid.toRows)
private def box26397_4_gram54_run0 : Option (Grid 12) := box26397_4_gram54_run0Rows.map Grid.ofRows
private theorem box26397_4_gram54_run0_eq : (box26397_4_gram53_left.bind (run row26397Orientation.signs 10 0x9062604296406094967492749074607476427042)) = box26397_4_gram54_run0 := by decide +kernel

private theorem box26397_4_gram54_run : box26397_4_gram53_left.bind (run row26397Orientation.signs 10 0x9062604296406094967492749074607476427042) = box26397_4_gram54_run0 :=
  box26397_4_gram54_run0_eq

def box26397_4_gram54 : Tree 12 := .close 10 0x9062604296406094967492749074607476427042
private theorem box26397_4_gram54_checked : box26397_4_gram54.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram53_left = true :=
  Tree.checkToFrom_close_eq box26397_4_gram54_run (by decide +kernel)

private def box26397_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram53_right.bind (run row26397Orientation.signs 32 0xb17575b4b174b75475b3b781b471547173417531b3407340714075a971b870b8a784b174b074b0438043b471847171b884b7b187b476b176762171407130734076427042))).map Grid.toRows)
private def box26397_4_gram55_run0 : Option (Grid 12) := box26397_4_gram55_run0Rows.map Grid.ofRows
private theorem box26397_4_gram55_run0_eq : (box26397_4_gram53_right.bind (run row26397Orientation.signs 32 0xb17575b4b174b75475b3b781b471547173417531b3407340714075a971b870b8a784b174b074b0438043b471847171b884b7b187b476b176762171407130734076427042)) = box26397_4_gram55_run0 := by decide +kernel

private def box26397_4_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram55_run0.bind (run row26397Orientation.signs 2 0xb17575b4))).map Grid.toRows)
private def box26397_4_gram55_run32 : Option (Grid 12) := box26397_4_gram55_run32Rows.map Grid.ofRows
private theorem box26397_4_gram55_run32_eq : (box26397_4_gram55_run0.bind (run row26397Orientation.signs 2 0xb17575b4)) = box26397_4_gram55_run32 := by decide +kernel

private theorem box26397_4_gram55_run : box26397_4_gram53_right.bind (run row26397Orientation.signs 34 0xb17575b4b174b75475b3b781b471547173417531b3407340714075a971b870b8a784b174b074b0438043b471847171b884b7b187b476b176762171407130734076427042) = box26397_4_gram55_run32 :=
  run_from_eq row26397Orientation.signs 32 2 0xb17575b4b174b75475b3b781b471547173417531b3407340714075a971b870b8a784b174b074b0438043b471847171b884b7b187b476b176762171407130734076427042 box26397_4_gram55_run0_eq (box26397_4_gram55_run32_eq)

def box26397_4_gram55 : Tree 12 := .close 34 0xb17575b4b174b75475b3b781b471547173417531b3407340714075a971b870b8a784b174b074b0438043b471847171b884b7b187b476b176762171407130734076427042
private theorem box26397_4_gram55_checked : box26397_4_gram55.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram53_right = true :=
  Tree.checkToFrom_close_eq box26397_4_gram55_run (by decide +kernel)

def box26397_4_gram53 : Tree 12 := .split 0 0x0 4 7 (-41371205271069) box26397_4_gram54 box26397_4_gram55
private theorem box26397_4_gram53_checked : box26397_4_gram53.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram52_left = true :=
  Tree.checkToFrom_split_eq box26397_4_gram53_run box26397_4_gram53_left_eq box26397_4_gram53_right_eq box26397_4_gram54_checked box26397_4_gram55_checked

private def box26397_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_4_gram52_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042))).map Grid.toRows)
private def box26397_4_gram56_run0 : Option (Grid 12) := box26397_4_gram56_run0Rows.map Grid.ofRows
private theorem box26397_4_gram56_run0_eq : (box26397_4_gram52_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042)) = box26397_4_gram56_run0 := by decide +kernel

private theorem box26397_4_gram56_run : box26397_4_gram52_right.bind (run row26397Orientation.signs 9 0x324042303210217432707140713073207042) = box26397_4_gram56_run0 :=
  box26397_4_gram56_run0_eq

def box26397_4_gram56 : Tree 12 := .close 9 0x324042303210217432707140713073207042
private theorem box26397_4_gram56_checked : box26397_4_gram56.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram52_right = true :=
  Tree.checkToFrom_close_eq box26397_4_gram56_run (by decide +kernel)

def box26397_4_gram52 : Tree 12 := .split 0 0x0 2 4 (-63114371471767) box26397_4_gram53 box26397_4_gram56
private theorem box26397_4_gram52_checked : box26397_4_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram40_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram52_run box26397_4_gram52_left_eq box26397_4_gram52_right_eq box26397_4_gram53_checked box26397_4_gram56_checked

def box26397_4_gram40 : Tree 12 := .split 0 0x0 4 7 (-64837470614227) box26397_4_gram41 box26397_4_gram52
private theorem box26397_4_gram40_checked : box26397_4_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram40_run box26397_4_gram40_left_eq box26397_4_gram40_right_eq box26397_4_gram41_checked box26397_4_gram52_checked

def box26397_4_gram20 : Tree 12 := .split 0 0x0 2 4 (-108323803015624) box26397_4_gram21 box26397_4_gram40
private theorem box26397_4_gram20_checked : box26397_4_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_4_gram20_run box26397_4_gram20_left_eq box26397_4_gram20_right_eq box26397_4_gram21_checked box26397_4_gram40_checked

def box26397_4_gram0 : Tree 12 := .split 5 0x95a39043526160313210 4 7 (-111770001300544) box26397_4_gram1 box26397_4_gram20
private theorem box26397_4_gram0_checked : box26397_4_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_4_start = true :=
  Tree.checkToFrom_split_eq box26397_4_gram0_run box26397_4_gram0_left_eq box26397_4_gram0_right_eq box26397_4_gram1_checked box26397_4_gram20_checked

def box26397_4 : CoherenceTree 12 := .box box26397_4_gram0

theorem box26397_4_checked : box26397_4.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box26397_4_gram0)
    box26397_4_start_eq box26397_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
