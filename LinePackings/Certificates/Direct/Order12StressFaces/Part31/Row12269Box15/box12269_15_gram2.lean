module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box15.Bounds

/-! # Gram checks for row 12269 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12269_15_gram2_run : box12269_15_gram1_left.bind (run row12269Orientation.signs 0 0x0) = box12269_15_gram1_left :=
  run_from_zero row12269Orientation.signs 0 box12269_15_gram1_left

private def box12269_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram1_left 0 0 2 8 (-93259581437970) false).map Grid.toRows)
private def box12269_15_gram2_left : Option (Grid 12) := box12269_15_gram2_leftRows.map Grid.ofRows
private theorem box12269_15_gram2_left_eq : splitChild? row12269Orientation.signs box12269_15_gram1_left 0 0 2 8 (-93259581437970) false = box12269_15_gram2_left := by decide +kernel

private def box12269_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram1_left 0 0 2 8 (-93259581437970) true).map Grid.toRows)
private def box12269_15_gram2_right : Option (Grid 12) := box12269_15_gram2_rightRows.map Grid.ofRows
private theorem box12269_15_gram2_right_eq : splitChild? row12269Orientation.signs box12269_15_gram1_left 0 0 2 8 (-93259581437970) true = box12269_15_gram2_right := by decide +kernel

private def box12269_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram2_left.bind (run row12269Orientation.signs 10 0xa2b582b5b28582b5b28582b5b285658282b5b285))).map Grid.toRows)
private def box12269_15_gram3_run0 : Option (Grid 12) := box12269_15_gram3_run0Rows.map Grid.ofRows
private theorem box12269_15_gram3_run0_eq : (box12269_15_gram2_left.bind (run row12269Orientation.signs 10 0xa2b582b5b28582b5b28582b5b285658282b5b285)) = box12269_15_gram3_run0 := by decide +kernel

private theorem box12269_15_gram3_run : box12269_15_gram2_left.bind (run row12269Orientation.signs 10 0xa2b582b5b28582b5b28582b5b285658282b5b285) = box12269_15_gram3_run0 :=
  box12269_15_gram3_run0_eq

private def box12269_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram3_run0 0 0 3 6 (74831993377561) false).map Grid.toRows)
private def box12269_15_gram3_left : Option (Grid 12) := box12269_15_gram3_leftRows.map Grid.ofRows
private theorem box12269_15_gram3_left_eq : splitChild? row12269Orientation.signs box12269_15_gram3_run0 0 0 3 6 (74831993377561) false = box12269_15_gram3_left := by decide +kernel

private def box12269_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram3_run0 0 0 3 6 (74831993377561) true).map Grid.toRows)
private def box12269_15_gram3_right : Option (Grid 12) := box12269_15_gram3_rightRows.map Grid.ofRows
private theorem box12269_15_gram3_right_eq : splitChild? row12269Orientation.signs box12269_15_gram3_run0 0 0 3 6 (74831993377561) true = box12269_15_gram3_right := by decide +kernel

private def box12269_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram3_left.bind (run row12269Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12269_15_gram4_run0 : Option (Grid 12) := box12269_15_gram4_run0Rows.map Grid.ofRows
private theorem box12269_15_gram4_run0_eq : (box12269_15_gram3_left.bind (run row12269Orientation.signs 1 0x6173)) = box12269_15_gram4_run0 := by decide +kernel

private theorem box12269_15_gram4_run : box12269_15_gram3_left.bind (run row12269Orientation.signs 1 0x6173) = box12269_15_gram4_run0 :=
  box12269_15_gram4_run0_eq

private def box12269_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram4_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
private def box12269_15_gram4_left : Option (Grid 12) := box12269_15_gram4_leftRows.map Grid.ofRows
private theorem box12269_15_gram4_left_eq : splitChild? row12269Orientation.signs box12269_15_gram4_run0 0 0 2 3 (61567976857384) false = box12269_15_gram4_left := by decide +kernel

private def box12269_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram4_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
private def box12269_15_gram4_right : Option (Grid 12) := box12269_15_gram4_rightRows.map Grid.ofRows
private theorem box12269_15_gram4_right_eq : splitChild? row12269Orientation.signs box12269_15_gram4_run0 0 0 2 3 (61567976857384) true = box12269_15_gram4_right := by decide +kernel

private def box12269_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram4_left.bind (run row12269Orientation.signs 4 0x8362865286326532))).map Grid.toRows)
private def box12269_15_gram5_run0 : Option (Grid 12) := box12269_15_gram5_run0Rows.map Grid.ofRows
private theorem box12269_15_gram5_run0_eq : (box12269_15_gram4_left.bind (run row12269Orientation.signs 4 0x8362865286326532)) = box12269_15_gram5_run0 := by decide +kernel

private theorem box12269_15_gram5_run : box12269_15_gram4_left.bind (run row12269Orientation.signs 4 0x8362865286326532) = box12269_15_gram5_run0 :=
  box12269_15_gram5_run0_eq

def box12269_15_gram5 : Tree 12 := .close 4 0x8362865286326532
private theorem box12269_15_gram5_checked : box12269_15_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram5_run (by decide +kernel)

private def box12269_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram4_right.bind (run row12269Orientation.signs 3 0xb38265322130))).map Grid.toRows)
private def box12269_15_gram6_run0 : Option (Grid 12) := box12269_15_gram6_run0Rows.map Grid.ofRows
private theorem box12269_15_gram6_run0_eq : (box12269_15_gram4_right.bind (run row12269Orientation.signs 3 0xb38265322130)) = box12269_15_gram6_run0 := by decide +kernel

private theorem box12269_15_gram6_run : box12269_15_gram4_right.bind (run row12269Orientation.signs 3 0xb38265322130) = box12269_15_gram6_run0 :=
  box12269_15_gram6_run0_eq

private def box12269_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram6_run0 0 0 3 6 (52354182665581) false).map Grid.toRows)
private def box12269_15_gram6_left : Option (Grid 12) := box12269_15_gram6_leftRows.map Grid.ofRows
private theorem box12269_15_gram6_left_eq : splitChild? row12269Orientation.signs box12269_15_gram6_run0 0 0 3 6 (52354182665581) false = box12269_15_gram6_left := by decide +kernel

private def box12269_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram6_run0 0 0 3 6 (52354182665581) true).map Grid.toRows)
private def box12269_15_gram6_right : Option (Grid 12) := box12269_15_gram6_rightRows.map Grid.ofRows
private theorem box12269_15_gram6_right_eq : splitChild? row12269Orientation.signs box12269_15_gram6_run0 0 0 3 6 (52354182665581) true = box12269_15_gram6_right := by decide +kernel

private def box12269_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram6_left.bind (run row12269Orientation.signs 6 0x5120b1838163506361326032))).map Grid.toRows)
private def box12269_15_gram7_run0 : Option (Grid 12) := box12269_15_gram7_run0Rows.map Grid.ofRows
private theorem box12269_15_gram7_run0_eq : (box12269_15_gram6_left.bind (run row12269Orientation.signs 6 0x5120b1838163506361326032)) = box12269_15_gram7_run0 := by decide +kernel

private theorem box12269_15_gram7_run : box12269_15_gram6_left.bind (run row12269Orientation.signs 6 0x5120b1838163506361326032) = box12269_15_gram7_run0 :=
  box12269_15_gram7_run0_eq

private def box12269_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram7_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box12269_15_gram7_left : Option (Grid 12) := box12269_15_gram7_leftRows.map Grid.ofRows
private theorem box12269_15_gram7_left_eq : splitChild? row12269Orientation.signs box12269_15_gram7_run0 0 0 2 3 (77413779309275) false = box12269_15_gram7_left := by decide +kernel

private def box12269_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram7_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box12269_15_gram7_right : Option (Grid 12) := box12269_15_gram7_rightRows.map Grid.ofRows
private theorem box12269_15_gram7_right_eq : splitChild? row12269Orientation.signs box12269_15_gram7_run0 0 0 2 3 (77413779309275) true = box12269_15_gram7_right := by decide +kernel

private def box12269_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram7_left.bind (run row12269Orientation.signs 19 0xb6a7a6b3b762b362a321b6a772969286a276b732b6328632a6717263b382b652865265326132))).map Grid.toRows)
private def box12269_15_gram8_run0 : Option (Grid 12) := box12269_15_gram8_run0Rows.map Grid.ofRows
private theorem box12269_15_gram8_run0_eq : (box12269_15_gram7_left.bind (run row12269Orientation.signs 19 0xb6a7a6b3b762b362a321b6a772969286a276b732b6328632a6717263b382b652865265326132)) = box12269_15_gram8_run0 := by decide +kernel

private theorem box12269_15_gram8_run : box12269_15_gram7_left.bind (run row12269Orientation.signs 19 0xb6a7a6b3b762b362a321b6a772969286a276b732b6328632a6717263b382b652865265326132) = box12269_15_gram8_run0 :=
  box12269_15_gram8_run0_eq

def box12269_15_gram8 : Tree 12 := .close 19 0xb6a7a6b3b762b362a321b6a772969286a276b732b6328632a6717263b382b652865265326132
private theorem box12269_15_gram8_checked : box12269_15_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram8_run (by decide +kernel)

private def box12269_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram7_right.bind (run row12269Orientation.signs 9 0xa19491b2b132a67192767263b38261322130))).map Grid.toRows)
private def box12269_15_gram9_run0 : Option (Grid 12) := box12269_15_gram9_run0Rows.map Grid.ofRows
private theorem box12269_15_gram9_run0_eq : (box12269_15_gram7_right.bind (run row12269Orientation.signs 9 0xa19491b2b132a67192767263b38261322130)) = box12269_15_gram9_run0 := by decide +kernel

private theorem box12269_15_gram9_run : box12269_15_gram7_right.bind (run row12269Orientation.signs 9 0xa19491b2b132a67192767263b38261322130) = box12269_15_gram9_run0 :=
  box12269_15_gram9_run0_eq

private def box12269_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram9_run0 0 0 3 6 (41115277309591) false).map Grid.toRows)
private def box12269_15_gram9_left : Option (Grid 12) := box12269_15_gram9_leftRows.map Grid.ofRows
private theorem box12269_15_gram9_left_eq : splitChild? row12269Orientation.signs box12269_15_gram9_run0 0 0 3 6 (41115277309591) false = box12269_15_gram9_left := by decide +kernel

private def box12269_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram9_run0 0 0 3 6 (41115277309591) true).map Grid.toRows)
private def box12269_15_gram9_right : Option (Grid 12) := box12269_15_gram9_rightRows.map Grid.ofRows
private theorem box12269_15_gram9_right_eq : splitChild? row12269Orientation.signs box12269_15_gram9_run0 0 0 3 6 (41115277309591) true = box12269_15_gram9_right := by decide +kernel

private def box12269_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram9_left.bind (run row12269Orientation.signs 5 0xa6719276976372636132))).map Grid.toRows)
private def box12269_15_gram10_run0 : Option (Grid 12) := box12269_15_gram10_run0Rows.map Grid.ofRows
private theorem box12269_15_gram10_run0_eq : (box12269_15_gram9_left.bind (run row12269Orientation.signs 5 0xa6719276976372636132)) = box12269_15_gram10_run0 := by decide +kernel

private theorem box12269_15_gram10_run : box12269_15_gram9_left.bind (run row12269Orientation.signs 5 0xa6719276976372636132) = box12269_15_gram10_run0 :=
  box12269_15_gram10_run0_eq

private def box12269_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram10_run0 0 0 2 3 (85336680535221) false).map Grid.toRows)
private def box12269_15_gram10_left : Option (Grid 12) := box12269_15_gram10_leftRows.map Grid.ofRows
private theorem box12269_15_gram10_left_eq : splitChild? row12269Orientation.signs box12269_15_gram10_run0 0 0 2 3 (85336680535221) false = box12269_15_gram10_left := by decide +kernel

private def box12269_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram10_run0 0 0 2 3 (85336680535221) true).map Grid.toRows)
private def box12269_15_gram10_right : Option (Grid 12) := box12269_15_gram10_rightRows.map Grid.ofRows
private theorem box12269_15_gram10_right_eq : splitChild? row12269Orientation.signs box12269_15_gram10_run0 0 0 2 3 (85336680535221) true = box12269_15_gram10_right := by decide +kernel

private def box12269_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram10_left.bind (run row12269Orientation.signs 24 0xa673a3b2a241a32142969286a1b2b3828652b1526532b1325132421064b9a2769276b3857263b3825382b65265322130))).map Grid.toRows)
private def box12269_15_gram11_run0 : Option (Grid 12) := box12269_15_gram11_run0Rows.map Grid.ofRows
private theorem box12269_15_gram11_run0_eq : (box12269_15_gram10_left.bind (run row12269Orientation.signs 24 0xa673a3b2a241a32142969286a1b2b3828652b1526532b1325132421064b9a2769276b3857263b3825382b65265322130)) = box12269_15_gram11_run0 := by decide +kernel

private theorem box12269_15_gram11_run : box12269_15_gram10_left.bind (run row12269Orientation.signs 24 0xa673a3b2a241a32142969286a1b2b3828652b1526532b1325132421064b9a2769276b3857263b3825382b65265322130) = box12269_15_gram11_run0 :=
  box12269_15_gram11_run0_eq

def box12269_15_gram11 : Tree 12 := .close 24 0xa673a3b2a241a32142969286a1b2b3828652b1526532b1325132421064b9a2769276b3857263b3825382b65265322130
private theorem box12269_15_gram11_checked : box12269_15_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram11_run (by decide +kernel)

private def box12269_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram10_right.bind (run row12269Orientation.signs 18 0x6194643040314321429692b14391421064b993b291b2b182b65265328132613260322130))).map Grid.toRows)
private def box12269_15_gram12_run0 : Option (Grid 12) := box12269_15_gram12_run0Rows.map Grid.ofRows
private theorem box12269_15_gram12_run0_eq : (box12269_15_gram10_right.bind (run row12269Orientation.signs 18 0x6194643040314321429692b14391421064b993b291b2b182b65265328132613260322130)) = box12269_15_gram12_run0 := by decide +kernel

private theorem box12269_15_gram12_run : box12269_15_gram10_right.bind (run row12269Orientation.signs 18 0x6194643040314321429692b14391421064b993b291b2b182b65265328132613260322130) = box12269_15_gram12_run0 :=
  box12269_15_gram12_run0_eq

def box12269_15_gram12 : Tree 12 := .close 18 0x6194643040314321429692b14391421064b993b291b2b182b65265328132613260322130
private theorem box12269_15_gram12_checked : box12269_15_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram12_run (by decide +kernel)

def box12269_15_gram10 : Tree 12 := .split 5 0xa6719276976372636132 2 3 (85336680535221) box12269_15_gram11 box12269_15_gram12
private theorem box12269_15_gram10_checked : box12269_15_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram10_run box12269_15_gram10_left_eq box12269_15_gram10_right_eq box12269_15_gram11_checked box12269_15_gram12_checked

private def box12269_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram9_right.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b98292b192b6a276a285a194a653a941a5b8b6a7a673a8b2a3b2a1b291b2b1a2b36292b1b721a321b6a7a276a8b5a194a5b291b2b1a2a671a271a941b721a276a194a1b291b2b1a2a6717130a27692767263706361326032))).map Grid.toRows)
private def box12269_15_gram13_run0 : Option (Grid 12) := box12269_15_gram13_run0Rows.map Grid.ofRows
private theorem box12269_15_gram13_run0_eq : (box12269_15_gram9_right.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b98292b192b6a276a285a194a653a941a5b8b6a7a673a8b2a3b2a1b291b2b1a2b36292b1b721a321b6a7a276a8b5a194a5b291b2b1a2a671a271a941b721a276a194a1b291b2b1a2a6717130a27692767263706361326032)) = box12269_15_gram13_run0 := by decide +kernel

private def box12269_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram13_run0.bind (run row12269Orientation.signs 17 0x91a4a9b2a1b291b2b1a2b98292b192b6a276a285a194a653a941a5b8b6a7a673a8b2))).map Grid.toRows)
private def box12269_15_gram13_run32 : Option (Grid 12) := box12269_15_gram13_run32Rows.map Grid.ofRows
private theorem box12269_15_gram13_run32_eq : (box12269_15_gram13_run0.bind (run row12269Orientation.signs 17 0x91a4a9b2a1b291b2b1a2b98292b192b6a276a285a194a653a941a5b8b6a7a673a8b2)) = box12269_15_gram13_run32 := by decide +kernel

private theorem box12269_15_gram13_run : box12269_15_gram9_right.bind (run row12269Orientation.signs 49 0x91a4a9b2a1b291b2b1a2b98292b192b6a276a285a194a653a941a5b8b6a7a673a8b2a3b2a1b291b2b1a2b36292b1b721a321b6a7a276a8b5a194a5b291b2b1a2a671a271a941b721a276a194a1b291b2b1a2a6717130a27692767263706361326032) = box12269_15_gram13_run32 :=
  run_from_eq row12269Orientation.signs 32 17 0x91a4a9b2a1b291b2b1a2b98292b192b6a276a285a194a653a941a5b8b6a7a673a8b2a3b2a1b291b2b1a2b36292b1b721a321b6a7a276a8b5a194a5b291b2b1a2a671a271a941b721a276a194a1b291b2b1a2a6717130a27692767263706361326032 box12269_15_gram13_run0_eq (box12269_15_gram13_run32_eq)

def box12269_15_gram13 : Tree 12 := .close 49 0x91a4a9b2a1b291b2b1a2b98292b192b6a276a285a194a653a941a5b8b6a7a673a8b2a3b2a1b291b2b1a2b36292b1b721a321b6a7a276a8b5a194a5b291b2b1a2a671a271a941b721a276a194a1b291b2b1a2a6717130a27692767263706361326032
private theorem box12269_15_gram13_checked : box12269_15_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram13_run (by decide +kernel)

def box12269_15_gram9 : Tree 12 := .split 9 0xa19491b2b132a67192767263b38261322130 3 6 (41115277309591) box12269_15_gram10 box12269_15_gram13
private theorem box12269_15_gram9_checked : box12269_15_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram9_run box12269_15_gram9_left_eq box12269_15_gram9_right_eq box12269_15_gram10_checked box12269_15_gram13_checked

def box12269_15_gram7 : Tree 12 := .split 6 0x5120b1838163506361326032 2 3 (77413779309275) box12269_15_gram8 box12269_15_gram9
private theorem box12269_15_gram7_checked : box12269_15_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram7_run box12269_15_gram7_left_eq box12269_15_gram7_right_eq box12269_15_gram8_checked box12269_15_gram9_checked

private def box12269_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram6_right.bind (run row12269Orientation.signs 13 0xb6a7b7215120a276b182b132a671b18372638163506361326032))).map Grid.toRows)
private def box12269_15_gram14_run0 : Option (Grid 12) := box12269_15_gram14_run0Rows.map Grid.ofRows
private theorem box12269_15_gram14_run0_eq : (box12269_15_gram6_right.bind (run row12269Orientation.signs 13 0xb6a7b7215120a276b182b132a671b18372638163506361326032)) = box12269_15_gram14_run0 := by decide +kernel

private theorem box12269_15_gram14_run : box12269_15_gram6_right.bind (run row12269Orientation.signs 13 0xb6a7b7215120a276b182b132a671b18372638163506361326032) = box12269_15_gram14_run0 :=
  box12269_15_gram14_run0_eq

private def box12269_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram14_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box12269_15_gram14_left : Option (Grid 12) := box12269_15_gram14_leftRows.map Grid.ofRows
private theorem box12269_15_gram14_left_eq : splitChild? row12269Orientation.signs box12269_15_gram14_run0 0 0 2 3 (77413779309275) false = box12269_15_gram14_left := by decide +kernel

private def box12269_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram14_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box12269_15_gram14_right : Option (Grid 12) := box12269_15_gram14_rightRows.map Grid.ofRows
private theorem box12269_15_gram14_right_eq : splitChild? row12269Orientation.signs box12269_15_gram14_run0 0 0 2 3 (77413779309275) true = box12269_15_gram14_right := by decide +kernel

private def box12269_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram14_left.bind (run row12269Orientation.signs 12 0x863263baa3b7a6b3b382b362b65286526532b721a3212130))).map Grid.toRows)
private def box12269_15_gram15_run0 : Option (Grid 12) := box12269_15_gram15_run0Rows.map Grid.ofRows
private theorem box12269_15_gram15_run0_eq : (box12269_15_gram14_left.bind (run row12269Orientation.signs 12 0x863263baa3b7a6b3b382b362b65286526532b721a3212130)) = box12269_15_gram15_run0 := by decide +kernel

private theorem box12269_15_gram15_run : box12269_15_gram14_left.bind (run row12269Orientation.signs 12 0x863263baa3b7a6b3b382b362b65286526532b721a3212130) = box12269_15_gram15_run0 :=
  box12269_15_gram15_run0_eq

def box12269_15_gram15 : Tree 12 := .close 12 0x863263baa3b7a6b3b382b362b65286526532b721a3212130
private theorem box12269_15_gram15_checked : box12269_15_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram15_run (by decide +kernel)

private def box12269_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram14_right.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b98292b1a251a521a5b892b6a276a194a653a8b2a5b2a3b2b982b132513292b172b1a271a941a5b853b8b6a792b6a276a1b4a8b2a1b291b2b362b132713292b172b1a671a271b721a3b7b6a792b6a276a8b5a194a5b2a1b291b2b362b132713292b172b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b16292b1a671a271b721b6a7a276a1b27132a671a271b721a2767263a1b2b182b6526532b1328132713261322130))).map Grid.toRows)
private def box12269_15_gram16_run0 : Option (Grid 12) := box12269_15_gram16_run0Rows.map Grid.ofRows
private theorem box12269_15_gram16_run0_eq : (box12269_15_gram14_right.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b98292b1a251a521a5b892b6a276a194a653a8b2a5b2a3b2b982b132513292b172b1a271a941a5b853b8b6a792b6a276a1b4a8b2a1b291b2b362b132713292b172b1a671a271b721a3b7b6a792b6a276a8b5a194a5b2a1b291b2b362b132713292b172b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b16292b1a671a271b721b6a7a276a1b27132a671a271b721a2767263a1b2b182b6526532b1328132713261322130)) = box12269_15_gram16_run0 := by decide +kernel

private def box12269_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram16_run0.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b98292b1a251a521a5b892b6a276a194a653a8b2a5b2a3b2b982b132513292b172b1a271a941a5b853b8b6a792b6a276a1b4a8b2a1b291b2b362b132713292b172b1a671a271b721a3b7b6a792b6a276a8b5a194a5b2a1b291b2b362b132713292b172b1a671a271b721b6a7a276a194a1b291b2b362b13292b1))).map Grid.toRows)
private def box12269_15_gram16_run32 : Option (Grid 12) := box12269_15_gram16_run32Rows.map Grid.ofRows
private theorem box12269_15_gram16_run32_eq : (box12269_15_gram16_run0.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b98292b1a251a521a5b892b6a276a194a653a8b2a5b2a3b2b982b132513292b172b1a271a941a5b853b8b6a792b6a276a1b4a8b2a1b291b2b362b132713292b172b1a671a271b721a3b7b6a792b6a276a8b5a194a5b2a1b291b2b362b132713292b172b1a671a271b721b6a7a276a194a1b291b2b362b13292b1)) = box12269_15_gram16_run32 := by decide +kernel

private def box12269_15_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram16_run32.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b98292b1a251a521a5b892b6a276a194a653a8b2a5b2a3b2b982b132513292b172b1a271a941a5b853b8b6a792b6a276a1b4a8b2a1b291b2b362))).map Grid.toRows)
private def box12269_15_gram16_run64 : Option (Grid 12) := box12269_15_gram16_run64Rows.map Grid.ofRows
private theorem box12269_15_gram16_run64_eq : (box12269_15_gram16_run32.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b98292b1a251a521a5b892b6a276a194a653a8b2a5b2a3b2b982b132513292b172b1a271a941a5b853b8b6a792b6a276a1b4a8b2a1b291b2b362)) = box12269_15_gram16_run64 := by decide +kernel

private def box12269_15_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram16_run64.bind (run row12269Orientation.signs 2 0x91a4a9b2))).map Grid.toRows)
private def box12269_15_gram16_run96 : Option (Grid 12) := box12269_15_gram16_run96Rows.map Grid.ofRows
private theorem box12269_15_gram16_run96_eq : (box12269_15_gram16_run64.bind (run row12269Orientation.signs 2 0x91a4a9b2)) = box12269_15_gram16_run96 := by decide +kernel

private theorem box12269_15_gram16_run : box12269_15_gram14_right.bind (run row12269Orientation.signs 98 0x91a4a9b2a1b291b2b1a2b98292b1a251a521a5b892b6a276a194a653a8b2a5b2a3b2b982b132513292b172b1a271a941a5b853b8b6a792b6a276a1b4a8b2a1b291b2b362b132713292b172b1a671a271b721a3b7b6a792b6a276a8b5a194a5b2a1b291b2b362b132713292b172b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b16292b1a671a271b721b6a7a276a1b27132a671a271b721a2767263a1b2b182b6526532b1328132713261322130) = box12269_15_gram16_run96 :=
  run_from_eq row12269Orientation.signs 32 66 0x91a4a9b2a1b291b2b1a2b98292b1a251a521a5b892b6a276a194a653a8b2a5b2a3b2b982b132513292b172b1a271a941a5b853b8b6a792b6a276a1b4a8b2a1b291b2b362b132713292b172b1a671a271b721a3b7b6a792b6a276a8b5a194a5b2a1b291b2b362b132713292b172b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b16292b1a671a271b721b6a7a276a1b27132a671a271b721a2767263a1b2b182b6526532b1328132713261322130 box12269_15_gram16_run0_eq (run_from_eq row12269Orientation.signs 32 34 0x91a4a9b2a1b291b2b1a2b98292b1a251a521a5b892b6a276a194a653a8b2a5b2a3b2b982b132513292b172b1a271a941a5b853b8b6a792b6a276a1b4a8b2a1b291b2b362b132713292b172b1a671a271b721a3b7b6a792b6a276a8b5a194a5b2a1b291b2b362b132713292b172b1a671a271b721b6a7a276a194a1b291b2b362b13292b1 box12269_15_gram16_run32_eq (run_from_eq row12269Orientation.signs 32 2 0x91a4a9b2a1b291b2b1a2b98292b1a251a521a5b892b6a276a194a653a8b2a5b2a3b2b982b132513292b172b1a271a941a5b853b8b6a792b6a276a1b4a8b2a1b291b2b362 box12269_15_gram16_run64_eq (box12269_15_gram16_run96_eq)))

def box12269_15_gram16 : Tree 12 := .close 98 0x91a4a9b2a1b291b2b1a2b98292b1a251a521a5b892b6a276a194a653a8b2a5b2a3b2b982b132513292b172b1a271a941a5b853b8b6a792b6a276a1b4a8b2a1b291b2b362b132713292b172b1a671a271b721a3b7b6a792b6a276a8b5a194a5b2a1b291b2b362b132713292b172b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b16292b1a671a271b721b6a7a276a1b27132a671a271b721a2767263a1b2b182b6526532b1328132713261322130
private theorem box12269_15_gram16_checked : box12269_15_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram16_run (by decide +kernel)

def box12269_15_gram14 : Tree 12 := .split 13 0xb6a7b7215120a276b182b132a671b18372638163506361326032 2 3 (77413779309275) box12269_15_gram15 box12269_15_gram16
private theorem box12269_15_gram14_checked : box12269_15_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram14_run box12269_15_gram14_left_eq box12269_15_gram14_right_eq box12269_15_gram15_checked box12269_15_gram16_checked

def box12269_15_gram6 : Tree 12 := .split 3 0xb38265322130 3 6 (52354182665581) box12269_15_gram7 box12269_15_gram14
private theorem box12269_15_gram6_checked : box12269_15_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram6_run box12269_15_gram6_left_eq box12269_15_gram6_right_eq box12269_15_gram7_checked box12269_15_gram14_checked

def box12269_15_gram4 : Tree 12 := .split 1 0x6173 2 3 (61567976857384) box12269_15_gram5 box12269_15_gram6
private theorem box12269_15_gram4_checked : box12269_15_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram4_run box12269_15_gram4_left_eq box12269_15_gram4_right_eq box12269_15_gram5_checked box12269_15_gram6_checked

private def box12269_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram3_right.bind (run row12269Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12269_15_gram17_run0 : Option (Grid 12) := box12269_15_gram17_run0Rows.map Grid.ofRows
private theorem box12269_15_gram17_run0_eq : (box12269_15_gram3_right.bind (run row12269Orientation.signs 2 0x65828632)) = box12269_15_gram17_run0 := by decide +kernel

private theorem box12269_15_gram17_run : box12269_15_gram3_right.bind (run row12269Orientation.signs 2 0x65828632) = box12269_15_gram17_run0 :=
  box12269_15_gram17_run0_eq

private def box12269_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram17_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
private def box12269_15_gram17_left : Option (Grid 12) := box12269_15_gram17_leftRows.map Grid.ofRows
private theorem box12269_15_gram17_left_eq : splitChild? row12269Orientation.signs box12269_15_gram17_run0 0 0 2 3 (61567976857384) false = box12269_15_gram17_left := by decide +kernel

private def box12269_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram17_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
private def box12269_15_gram17_right : Option (Grid 12) := box12269_15_gram17_rightRows.map Grid.ofRows
private theorem box12269_15_gram17_right_eq : splitChild? row12269Orientation.signs box12269_15_gram17_run0 0 0 2 3 (61567976857384) true = box12269_15_gram17_right := by decide +kernel

private def box12269_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram17_left.bind (run row12269Orientation.signs 6 0x63b2b682b382b65286326532))).map Grid.toRows)
private def box12269_15_gram18_run0 : Option (Grid 12) := box12269_15_gram18_run0Rows.map Grid.ofRows
private theorem box12269_15_gram18_run0_eq : (box12269_15_gram17_left.bind (run row12269Orientation.signs 6 0x63b2b682b382b65286326532)) = box12269_15_gram18_run0 := by decide +kernel

private theorem box12269_15_gram18_run : box12269_15_gram17_left.bind (run row12269Orientation.signs 6 0x63b2b682b382b65286326532) = box12269_15_gram18_run0 :=
  box12269_15_gram18_run0_eq

def box12269_15_gram18 : Tree 12 := .close 6 0x63b2b682b382b65286326532
private theorem box12269_15_gram18_checked : box12269_15_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram18_run (by decide +kernel)

private def box12269_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram17_right.bind (run row12269Orientation.signs 2 0xb3822130))).map Grid.toRows)
private def box12269_15_gram19_run0 : Option (Grid 12) := box12269_15_gram19_run0Rows.map Grid.ofRows
private theorem box12269_15_gram19_run0_eq : (box12269_15_gram17_right.bind (run row12269Orientation.signs 2 0xb3822130)) = box12269_15_gram19_run0 := by decide +kernel

private theorem box12269_15_gram19_run : box12269_15_gram17_right.bind (run row12269Orientation.signs 2 0xb3822130) = box12269_15_gram19_run0 :=
  box12269_15_gram19_run0_eq

private def box12269_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram19_run0 0 0 3 6 (97309804089540) false).map Grid.toRows)
private def box12269_15_gram19_left : Option (Grid 12) := box12269_15_gram19_leftRows.map Grid.ofRows
private theorem box12269_15_gram19_left_eq : splitChild? row12269Orientation.signs box12269_15_gram19_run0 0 0 3 6 (97309804089540) false = box12269_15_gram19_left := by decide +kernel

private def box12269_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram19_run0 0 0 3 6 (97309804089540) true).map Grid.toRows)
private def box12269_15_gram19_right : Option (Grid 12) := box12269_15_gram19_rightRows.map Grid.ofRows
private theorem box12269_15_gram19_right_eq : splitChild? row12269Orientation.signs box12269_15_gram19_run0 0 0 3 6 (97309804089540) true = box12269_15_gram19_right := by decide +kernel

private def box12269_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram19_left.bind (run row12269Orientation.signs 14 0xb132b362b6a7b721b132a671b386b18372638163b652653261326130))).map Grid.toRows)
private def box12269_15_gram20_run0 : Option (Grid 12) := box12269_15_gram20_run0Rows.map Grid.ofRows
private theorem box12269_15_gram20_run0_eq : (box12269_15_gram19_left.bind (run row12269Orientation.signs 14 0xb132b362b6a7b721b132a671b386b18372638163b652653261326130)) = box12269_15_gram20_run0 := by decide +kernel

private theorem box12269_15_gram20_run : box12269_15_gram19_left.bind (run row12269Orientation.signs 14 0xb132b362b6a7b721b132a671b386b18372638163b652653261326130) = box12269_15_gram20_run0 :=
  box12269_15_gram20_run0_eq

private def box12269_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram20_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box12269_15_gram20_left : Option (Grid 12) := box12269_15_gram20_leftRows.map Grid.ofRows
private theorem box12269_15_gram20_left_eq : splitChild? row12269Orientation.signs box12269_15_gram20_run0 0 0 2 3 (77413779309275) false = box12269_15_gram20_left := by decide +kernel

private def box12269_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram20_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box12269_15_gram20_right : Option (Grid 12) := box12269_15_gram20_rightRows.map Grid.ofRows
private theorem box12269_15_gram20_right_eq : splitChild? row12269Orientation.signs box12269_15_gram20_run0 0 0 2 3 (77413779309275) true = box12269_15_gram20_right := by decide +kernel

private def box12269_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram20_left.bind (run row12269Orientation.signs 8 0xb182b172816286528632653261322130))).map Grid.toRows)
private def box12269_15_gram21_run0 : Option (Grid 12) := box12269_15_gram21_run0Rows.map Grid.ofRows
private theorem box12269_15_gram21_run0_eq : (box12269_15_gram20_left.bind (run row12269Orientation.signs 8 0xb182b172816286528632653261322130)) = box12269_15_gram21_run0 := by decide +kernel

private theorem box12269_15_gram21_run : box12269_15_gram20_left.bind (run row12269Orientation.signs 8 0xb182b172816286528632653261322130) = box12269_15_gram21_run0 :=
  box12269_15_gram21_run0_eq

def box12269_15_gram21 : Tree 12 := .close 8 0xb182b172816286528632653261322130
private theorem box12269_15_gram21_checked : box12269_15_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram21_run (by decide +kernel)

private def box12269_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram20_right.bind (run row12269Orientation.signs 15 0xb372b362b63272b1b321b6a77263b182b1728162865271326132b7212130))).map Grid.toRows)
private def box12269_15_gram22_run0 : Option (Grid 12) := box12269_15_gram22_run0Rows.map Grid.ofRows
private theorem box12269_15_gram22_run0_eq : (box12269_15_gram20_right.bind (run row12269Orientation.signs 15 0xb372b362b63272b1b321b6a77263b182b1728162865271326132b7212130)) = box12269_15_gram22_run0 := by decide +kernel

private theorem box12269_15_gram22_run : box12269_15_gram20_right.bind (run row12269Orientation.signs 15 0xb372b362b63272b1b321b6a77263b182b1728162865271326132b7212130) = box12269_15_gram22_run0 :=
  box12269_15_gram22_run0_eq

def box12269_15_gram22 : Tree 12 := .close 15 0xb372b362b63272b1b321b6a77263b182b1728162865271326132b7212130
private theorem box12269_15_gram22_checked : box12269_15_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram22_run (by decide +kernel)

def box12269_15_gram20 : Tree 12 := .split 14 0xb132b362b6a7b721b132a671b386b18372638163b652653261326130 2 3 (77413779309275) box12269_15_gram21 box12269_15_gram22
private theorem box12269_15_gram20_checked : box12269_15_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram20_run box12269_15_gram20_left_eq box12269_15_gram20_right_eq box12269_15_gram21_checked box12269_15_gram22_checked

private def box12269_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram19_right.bind (run row12269Orientation.signs 15 0x31b2b372b172b1327132b721b386b18372638162b6528652653261326130))).map Grid.toRows)
private def box12269_15_gram23_run0 : Option (Grid 12) := box12269_15_gram23_run0Rows.map Grid.ofRows
private theorem box12269_15_gram23_run0_eq : (box12269_15_gram19_right.bind (run row12269Orientation.signs 15 0x31b2b372b172b1327132b721b386b18372638162b6528652653261326130)) = box12269_15_gram23_run0 := by decide +kernel

private theorem box12269_15_gram23_run : box12269_15_gram19_right.bind (run row12269Orientation.signs 15 0x31b2b372b172b1327132b721b386b18372638162b6528652653261326130) = box12269_15_gram23_run0 :=
  box12269_15_gram23_run0_eq

def box12269_15_gram23 : Tree 12 := .close 15 0x31b2b372b172b1327132b721b386b18372638162b6528652653261326130
private theorem box12269_15_gram23_checked : box12269_15_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram23_run (by decide +kernel)

def box12269_15_gram19 : Tree 12 := .split 2 0xb3822130 3 6 (97309804089540) box12269_15_gram20 box12269_15_gram23
private theorem box12269_15_gram19_checked : box12269_15_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram19_run box12269_15_gram19_left_eq box12269_15_gram19_right_eq box12269_15_gram20_checked box12269_15_gram23_checked

def box12269_15_gram17 : Tree 12 := .split 2 0x65828632 2 3 (61567976857384) box12269_15_gram18 box12269_15_gram19
private theorem box12269_15_gram17_checked : box12269_15_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram17_run box12269_15_gram17_left_eq box12269_15_gram17_right_eq box12269_15_gram18_checked box12269_15_gram19_checked

def box12269_15_gram3 : Tree 12 := .split 10 0xa2b582b5b28582b5b28582b5b285658282b5b285 3 6 (74831993377561) box12269_15_gram4 box12269_15_gram17
private theorem box12269_15_gram3_checked : box12269_15_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram3_run box12269_15_gram3_left_eq box12269_15_gram3_right_eq box12269_15_gram4_checked box12269_15_gram17_checked

private theorem box12269_15_gram24_run : box12269_15_gram2_right.bind (run row12269Orientation.signs 0 0x0) = box12269_15_gram2_right :=
  run_from_zero row12269Orientation.signs 0 box12269_15_gram2_right

private def box12269_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram2_right 0 0 3 6 (74831993377561) false).map Grid.toRows)
private def box12269_15_gram24_left : Option (Grid 12) := box12269_15_gram24_leftRows.map Grid.ofRows
private theorem box12269_15_gram24_left_eq : splitChild? row12269Orientation.signs box12269_15_gram2_right 0 0 3 6 (74831993377561) false = box12269_15_gram24_left := by decide +kernel

private def box12269_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram2_right 0 0 3 6 (74831993377561) true).map Grid.toRows)
private def box12269_15_gram24_right : Option (Grid 12) := box12269_15_gram24_rightRows.map Grid.ofRows
private theorem box12269_15_gram24_right_eq : splitChild? row12269Orientation.signs box12269_15_gram2_right 0 0 3 6 (74831993377561) true = box12269_15_gram24_right := by decide +kernel

private def box12269_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram24_left.bind (run row12269Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12269_15_gram25_run0 : Option (Grid 12) := box12269_15_gram25_run0Rows.map Grid.ofRows
private theorem box12269_15_gram25_run0_eq : (box12269_15_gram24_left.bind (run row12269Orientation.signs 1 0x6173)) = box12269_15_gram25_run0 := by decide +kernel

private theorem box12269_15_gram25_run : box12269_15_gram24_left.bind (run row12269Orientation.signs 1 0x6173) = box12269_15_gram25_run0 :=
  box12269_15_gram25_run0_eq

private def box12269_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram25_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
private def box12269_15_gram25_left : Option (Grid 12) := box12269_15_gram25_leftRows.map Grid.ofRows
private theorem box12269_15_gram25_left_eq : splitChild? row12269Orientation.signs box12269_15_gram25_run0 0 0 2 3 (61567976857384) false = box12269_15_gram25_left := by decide +kernel

private def box12269_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram25_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
private def box12269_15_gram25_right : Option (Grid 12) := box12269_15_gram25_rightRows.map Grid.ofRows
private theorem box12269_15_gram25_right_eq : splitChild? row12269Orientation.signs box12269_15_gram25_run0 0 0 2 3 (61567976857384) true = box12269_15_gram25_right := by decide +kernel

private def box12269_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram25_left.bind (run row12269Orientation.signs 4 0x8263638286526532))).map Grid.toRows)
private def box12269_15_gram26_run0 : Option (Grid 12) := box12269_15_gram26_run0Rows.map Grid.ofRows
private theorem box12269_15_gram26_run0_eq : (box12269_15_gram25_left.bind (run row12269Orientation.signs 4 0x8263638286526532)) = box12269_15_gram26_run0 := by decide +kernel

private theorem box12269_15_gram26_run : box12269_15_gram25_left.bind (run row12269Orientation.signs 4 0x8263638286526532) = box12269_15_gram26_run0 :=
  box12269_15_gram26_run0_eq

def box12269_15_gram26 : Tree 12 := .close 4 0x8263638286526532
private theorem box12269_15_gram26_checked : box12269_15_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram26_run (by decide +kernel)

private def box12269_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram25_right.bind (run row12269Orientation.signs 2 0x61322130))).map Grid.toRows)
private def box12269_15_gram27_run0 : Option (Grid 12) := box12269_15_gram27_run0Rows.map Grid.ofRows
private theorem box12269_15_gram27_run0_eq : (box12269_15_gram25_right.bind (run row12269Orientation.signs 2 0x61322130)) = box12269_15_gram27_run0 := by decide +kernel

private theorem box12269_15_gram27_run : box12269_15_gram25_right.bind (run row12269Orientation.signs 2 0x61322130) = box12269_15_gram27_run0 :=
  box12269_15_gram27_run0_eq

private def box12269_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram27_run0 0 0 2 8 (-61567976695786) false).map Grid.toRows)
private def box12269_15_gram27_left : Option (Grid 12) := box12269_15_gram27_leftRows.map Grid.ofRows
private theorem box12269_15_gram27_left_eq : splitChild? row12269Orientation.signs box12269_15_gram27_run0 0 0 2 8 (-61567976695786) false = box12269_15_gram27_left := by decide +kernel

private def box12269_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram27_run0 0 0 2 8 (-61567976695786) true).map Grid.toRows)
private def box12269_15_gram27_right : Option (Grid 12) := box12269_15_gram27_rightRows.map Grid.ofRows
private theorem box12269_15_gram27_right_eq : splitChild? row12269Orientation.signs box12269_15_gram27_run0 0 0 2 8 (-61567976695786) true = box12269_15_gram27_right := by decide +kernel

private def box12269_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram27_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_15_gram28_run0 : Option (Grid 12) := box12269_15_gram28_run0Rows.map Grid.ofRows
private theorem box12269_15_gram28_run0_eq : (box12269_15_gram27_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_15_gram28_run0 := by decide +kernel

private theorem box12269_15_gram28_run : box12269_15_gram27_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_15_gram28_run0 :=
  box12269_15_gram28_run0_eq

private def box12269_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram28_run0 0 0 3 6 (52354182665581) false).map Grid.toRows)
private def box12269_15_gram28_left : Option (Grid 12) := box12269_15_gram28_leftRows.map Grid.ofRows
private theorem box12269_15_gram28_left_eq : splitChild? row12269Orientation.signs box12269_15_gram28_run0 0 0 3 6 (52354182665581) false = box12269_15_gram28_left := by decide +kernel

private def box12269_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram28_run0 0 0 3 6 (52354182665581) true).map Grid.toRows)
private def box12269_15_gram28_right : Option (Grid 12) := box12269_15_gram28_rightRows.map Grid.ofRows
private theorem box12269_15_gram28_right_eq : splitChild? row12269Orientation.signs box12269_15_gram28_run0 0 0 3 6 (52354182665581) true = box12269_15_gram28_right := by decide +kernel

private def box12269_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram28_left.bind (run row12269Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12269_15_gram29_run0 : Option (Grid 12) := box12269_15_gram29_run0Rows.map Grid.ofRows
private theorem box12269_15_gram29_run0_eq : (box12269_15_gram28_left.bind (run row12269Orientation.signs 5 0x50635162653261326032)) = box12269_15_gram29_run0 := by decide +kernel

private theorem box12269_15_gram29_run : box12269_15_gram28_left.bind (run row12269Orientation.signs 5 0x50635162653261326032) = box12269_15_gram29_run0 :=
  box12269_15_gram29_run0_eq

private def box12269_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram29_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box12269_15_gram29_left : Option (Grid 12) := box12269_15_gram29_leftRows.map Grid.ofRows
private theorem box12269_15_gram29_left_eq : splitChild? row12269Orientation.signs box12269_15_gram29_run0 0 0 2 3 (77413779309275) false = box12269_15_gram29_left := by decide +kernel

private def box12269_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram29_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box12269_15_gram29_right : Option (Grid 12) := box12269_15_gram29_rightRows.map Grid.ofRows
private theorem box12269_15_gram29_right_eq : splitChild? row12269Orientation.signs box12269_15_gram29_run0 0 0 2 3 (77413779309275) true = box12269_15_gram29_right := by decide +kernel

private def box12269_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram29_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_15_gram30_run0 : Option (Grid 12) := box12269_15_gram30_run0Rows.map Grid.ofRows
private theorem box12269_15_gram30_run0_eq : (box12269_15_gram29_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_15_gram30_run0 := by decide +kernel

private theorem box12269_15_gram30_run : box12269_15_gram29_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_15_gram30_run0 :=
  box12269_15_gram30_run0_eq

def box12269_15_gram30 : Tree 12 := .close 3 0x865286326532
private theorem box12269_15_gram30_checked : box12269_15_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram30_run (by decide +kernel)

private def box12269_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram29_right.bind (run row12269Orientation.signs 4 0x92767263b0522130))).map Grid.toRows)
private def box12269_15_gram31_run0 : Option (Grid 12) := box12269_15_gram31_run0Rows.map Grid.ofRows
private theorem box12269_15_gram31_run0_eq : (box12269_15_gram29_right.bind (run row12269Orientation.signs 4 0x92767263b0522130)) = box12269_15_gram31_run0 := by decide +kernel

private theorem box12269_15_gram31_run : box12269_15_gram29_right.bind (run row12269Orientation.signs 4 0x92767263b0522130) = box12269_15_gram31_run0 :=
  box12269_15_gram31_run0_eq

private def box12269_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram31_run0 0 0 2 8 (-77413779066878) false).map Grid.toRows)
private def box12269_15_gram31_left : Option (Grid 12) := box12269_15_gram31_leftRows.map Grid.ofRows
private theorem box12269_15_gram31_left_eq : splitChild? row12269Orientation.signs box12269_15_gram31_run0 0 0 2 8 (-77413779066878) false = box12269_15_gram31_left := by decide +kernel

private def box12269_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram31_run0 0 0 2 8 (-77413779066878) true).map Grid.toRows)
private def box12269_15_gram31_right : Option (Grid 12) := box12269_15_gram31_rightRows.map Grid.ofRows
private theorem box12269_15_gram31_right_eq : splitChild? row12269Orientation.signs box12269_15_gram31_run0 0 0 2 8 (-77413779066878) true = box12269_15_gram31_right := by decide +kernel

private def box12269_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram31_left.bind (run row12269Orientation.signs 27 0x42818461864184318621432142966194648164b9928691826182b63286328132b382b6528652815265325132b320b2855382b0828032))).map Grid.toRows)
private def box12269_15_gram32_run0 : Option (Grid 12) := box12269_15_gram32_run0Rows.map Grid.ofRows
private theorem box12269_15_gram32_run0_eq : (box12269_15_gram31_left.bind (run row12269Orientation.signs 27 0x42818461864184318621432142966194648164b9928691826182b63286328132b382b6528652815265325132b320b2855382b0828032)) = box12269_15_gram32_run0 := by decide +kernel

private theorem box12269_15_gram32_run : box12269_15_gram31_left.bind (run row12269Orientation.signs 27 0x42818461864184318621432142966194648164b9928691826182b63286328132b382b6528652815265325132b320b2855382b0828032) = box12269_15_gram32_run0 :=
  box12269_15_gram32_run0_eq

def box12269_15_gram32 : Tree 12 := .close 27 0x42818461864184318621432142966194648164b9928691826182b63286328132b382b6528652815265325132b320b2855382b0828032
private theorem box12269_15_gram32_checked : box12269_15_gram32.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram32_run (by decide +kernel)

private def box12269_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram31_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_15_gram33_run0 : Option (Grid 12) := box12269_15_gram33_run0Rows.map Grid.ofRows
private theorem box12269_15_gram33_run0_eq : (box12269_15_gram31_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_15_gram33_run0 := by decide +kernel

private theorem box12269_15_gram33_run : box12269_15_gram31_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_15_gram33_run0 :=
  box12269_15_gram33_run0_eq

def box12269_15_gram33 : Tree 12 := .close 2 0x86528632
private theorem box12269_15_gram33_checked : box12269_15_gram33.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram33_run (by decide +kernel)

def box12269_15_gram31 : Tree 12 := .split 4 0x92767263b0522130 2 8 (-77413779066878) box12269_15_gram32 box12269_15_gram33
private theorem box12269_15_gram31_checked : box12269_15_gram31.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram31_run box12269_15_gram31_left_eq box12269_15_gram31_right_eq box12269_15_gram32_checked box12269_15_gram33_checked

def box12269_15_gram29 : Tree 12 := .split 5 0x50635162653261326032 2 3 (77413779309275) box12269_15_gram30 box12269_15_gram31
private theorem box12269_15_gram29_checked : box12269_15_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram29_run box12269_15_gram29_left_eq box12269_15_gram29_right_eq box12269_15_gram30_checked box12269_15_gram31_checked

private theorem box12269_15_gram34_run : box12269_15_gram28_right.bind (run row12269Orientation.signs 0 0x0) = box12269_15_gram28_right :=
  run_from_zero row12269Orientation.signs 0 box12269_15_gram28_right

private def box12269_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram28_right 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box12269_15_gram34_left : Option (Grid 12) := box12269_15_gram34_leftRows.map Grid.ofRows
private theorem box12269_15_gram34_left_eq : splitChild? row12269Orientation.signs box12269_15_gram28_right 0 0 2 3 (77413779309275) false = box12269_15_gram34_left := by decide +kernel

private def box12269_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram28_right 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box12269_15_gram34_right : Option (Grid 12) := box12269_15_gram34_rightRows.map Grid.ofRows
private theorem box12269_15_gram34_right_eq : splitChild? row12269Orientation.signs box12269_15_gram28_right 0 0 2 3 (77413779309275) true = box12269_15_gram34_right := by decide +kernel

private def box12269_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram34_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_15_gram35_run0 : Option (Grid 12) := box12269_15_gram35_run0Rows.map Grid.ofRows
private theorem box12269_15_gram35_run0_eq : (box12269_15_gram34_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_15_gram35_run0 := by decide +kernel

private theorem box12269_15_gram35_run : box12269_15_gram34_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_15_gram35_run0 :=
  box12269_15_gram35_run0_eq

def box12269_15_gram35 : Tree 12 := .close 3 0x865286326532
private theorem box12269_15_gram35_checked : box12269_15_gram35.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram35_run (by decide +kernel)

private def box12269_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram34_right.bind (run row12269Orientation.signs 17 0xb721a276b152b05271325132a6717263b18281625162506286526532613260322130))).map Grid.toRows)
private def box12269_15_gram36_run0 : Option (Grid 12) := box12269_15_gram36_run0Rows.map Grid.ofRows
private theorem box12269_15_gram36_run0_eq : (box12269_15_gram34_right.bind (run row12269Orientation.signs 17 0xb721a276b152b05271325132a6717263b18281625162506286526532613260322130)) = box12269_15_gram36_run0 := by decide +kernel

private theorem box12269_15_gram36_run : box12269_15_gram34_right.bind (run row12269Orientation.signs 17 0xb721a276b152b05271325132a6717263b18281625162506286526532613260322130) = box12269_15_gram36_run0 :=
  box12269_15_gram36_run0_eq

private def box12269_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram36_run0 0 0 2 8 (-77413779066878) false).map Grid.toRows)
private def box12269_15_gram36_left : Option (Grid 12) := box12269_15_gram36_leftRows.map Grid.ofRows
private theorem box12269_15_gram36_left_eq : splitChild? row12269Orientation.signs box12269_15_gram36_run0 0 0 2 8 (-77413779066878) false = box12269_15_gram36_left := by decide +kernel

private def box12269_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram36_run0 0 0 2 8 (-77413779066878) true).map Grid.toRows)
private def box12269_15_gram36_right : Option (Grid 12) := box12269_15_gram36_rightRows.map Grid.ofRows
private theorem box12269_15_gram36_right_eq : splitChild? row12269Orientation.signs box12269_15_gram36_run0 0 0 2 8 (-77413779066878) true = box12269_15_gram36_right := by decide +kernel

private def box12269_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram36_left.bind (run row12269Orientation.signs 22 0x32baa376a276a6b37263b653b3826382b362b65286526532a321b320b6a7b285a1b25382b182b0828032a271))).map Grid.toRows)
private def box12269_15_gram37_run0 : Option (Grid 12) := box12269_15_gram37_run0Rows.map Grid.ofRows
private theorem box12269_15_gram37_run0_eq : (box12269_15_gram36_left.bind (run row12269Orientation.signs 22 0x32baa376a276a6b37263b653b3826382b362b65286526532a321b320b6a7b285a1b25382b182b0828032a271)) = box12269_15_gram37_run0 := by decide +kernel

private theorem box12269_15_gram37_run : box12269_15_gram36_left.bind (run row12269Orientation.signs 22 0x32baa376a276a6b37263b653b3826382b362b65286526532a321b320b6a7b285a1b25382b182b0828032a271) = box12269_15_gram37_run0 :=
  box12269_15_gram37_run0_eq

def box12269_15_gram37 : Tree 12 := .close 22 0x32baa376a276a6b37263b653b3826382b362b65286526532a321b320b6a7b285a1b25382b182b0828032a271
private theorem box12269_15_gram37_checked : box12269_15_gram37.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram37_run (by decide +kernel)

private def box12269_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram36_right.bind (run row12269Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12269_15_gram38_run0 : Option (Grid 12) := box12269_15_gram38_run0Rows.map Grid.ofRows
private theorem box12269_15_gram38_run0_eq : (box12269_15_gram36_right.bind (run row12269Orientation.signs 2 0x86328620)) = box12269_15_gram38_run0 := by decide +kernel

private theorem box12269_15_gram38_run : box12269_15_gram36_right.bind (run row12269Orientation.signs 2 0x86328620) = box12269_15_gram38_run0 :=
  box12269_15_gram38_run0_eq

def box12269_15_gram38 : Tree 12 := .close 2 0x86328620
private theorem box12269_15_gram38_checked : box12269_15_gram38.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram38_run (by decide +kernel)

def box12269_15_gram36 : Tree 12 := .split 17 0xb721a276b152b05271325132a6717263b18281625162506286526532613260322130 2 8 (-77413779066878) box12269_15_gram37 box12269_15_gram38
private theorem box12269_15_gram36_checked : box12269_15_gram36.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram36_run box12269_15_gram36_left_eq box12269_15_gram36_right_eq box12269_15_gram37_checked box12269_15_gram38_checked

def box12269_15_gram34 : Tree 12 := .split 0 0x0 2 3 (77413779309275) box12269_15_gram35 box12269_15_gram36
private theorem box12269_15_gram34_checked : box12269_15_gram34.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram34_run box12269_15_gram34_left_eq box12269_15_gram34_right_eq box12269_15_gram35_checked box12269_15_gram36_checked

def box12269_15_gram28 : Tree 12 := .split 1 0xb285 3 6 (52354182665581) box12269_15_gram29 box12269_15_gram34
private theorem box12269_15_gram28_checked : box12269_15_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram28_run box12269_15_gram28_left_eq box12269_15_gram28_right_eq box12269_15_gram29_checked box12269_15_gram34_checked

private def box12269_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram27_right.bind (run row12269Orientation.signs 5 0x86318621618386328132))).map Grid.toRows)
private def box12269_15_gram39_run0 : Option (Grid 12) := box12269_15_gram39_run0Rows.map Grid.ofRows
private theorem box12269_15_gram39_run0_eq : (box12269_15_gram27_right.bind (run row12269Orientation.signs 5 0x86318621618386328132)) = box12269_15_gram39_run0 := by decide +kernel

private theorem box12269_15_gram39_run : box12269_15_gram27_right.bind (run row12269Orientation.signs 5 0x86318621618386328132) = box12269_15_gram39_run0 :=
  box12269_15_gram39_run0_eq

def box12269_15_gram39 : Tree 12 := .close 5 0x86318621618386328132
private theorem box12269_15_gram39_checked : box12269_15_gram39.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram39_run (by decide +kernel)

def box12269_15_gram27 : Tree 12 := .split 2 0x61322130 2 8 (-61567976695786) box12269_15_gram28 box12269_15_gram39
private theorem box12269_15_gram27_checked : box12269_15_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram27_run box12269_15_gram27_left_eq box12269_15_gram27_right_eq box12269_15_gram28_checked box12269_15_gram39_checked

def box12269_15_gram25 : Tree 12 := .split 1 0x6173 2 3 (61567976857384) box12269_15_gram26 box12269_15_gram27
private theorem box12269_15_gram25_checked : box12269_15_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram25_run box12269_15_gram25_left_eq box12269_15_gram25_right_eq box12269_15_gram26_checked box12269_15_gram27_checked

private def box12269_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram24_right.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_15_gram40_run0 : Option (Grid 12) := box12269_15_gram40_run0Rows.map Grid.ofRows
private theorem box12269_15_gram40_run0_eq : (box12269_15_gram24_right.bind (run row12269Orientation.signs 1 0x6130)) = box12269_15_gram40_run0 := by decide +kernel

private theorem box12269_15_gram40_run : box12269_15_gram24_right.bind (run row12269Orientation.signs 1 0x6130) = box12269_15_gram40_run0 :=
  box12269_15_gram40_run0_eq

private def box12269_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram40_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
private def box12269_15_gram40_left : Option (Grid 12) := box12269_15_gram40_leftRows.map Grid.ofRows
private theorem box12269_15_gram40_left_eq : splitChild? row12269Orientation.signs box12269_15_gram40_run0 0 0 2 3 (61567976857384) false = box12269_15_gram40_left := by decide +kernel

private def box12269_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram40_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
private def box12269_15_gram40_right : Option (Grid 12) := box12269_15_gram40_rightRows.map Grid.ofRows
private theorem box12269_15_gram40_right_eq : splitChild? row12269Orientation.signs box12269_15_gram40_run0 0 0 2 3 (61567976857384) true = box12269_15_gram40_right := by decide +kernel

private def box12269_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram40_left.bind (run row12269Orientation.signs 3 0x726360322130))).map Grid.toRows)
private def box12269_15_gram41_run0 : Option (Grid 12) := box12269_15_gram41_run0Rows.map Grid.ofRows
private theorem box12269_15_gram41_run0_eq : (box12269_15_gram40_left.bind (run row12269Orientation.signs 3 0x726360322130)) = box12269_15_gram41_run0 := by decide +kernel

private theorem box12269_15_gram41_run : box12269_15_gram40_left.bind (run row12269Orientation.signs 3 0x726360322130) = box12269_15_gram41_run0 :=
  box12269_15_gram41_run0_eq

private def box12269_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram41_run0 0 0 2 8 (-61567976695786) false).map Grid.toRows)
private def box12269_15_gram41_left : Option (Grid 12) := box12269_15_gram41_leftRows.map Grid.ofRows
private theorem box12269_15_gram41_left_eq : splitChild? row12269Orientation.signs box12269_15_gram41_run0 0 0 2 8 (-61567976695786) false = box12269_15_gram41_left := by decide +kernel

private def box12269_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram41_run0 0 0 2 8 (-61567976695786) true).map Grid.toRows)
private def box12269_15_gram41_right : Option (Grid 12) := box12269_15_gram41_rightRows.map Grid.ofRows
private theorem box12269_15_gram41_right_eq : splitChild? row12269Orientation.signs box12269_15_gram41_run0 0 0 2 8 (-61567976695786) true = box12269_15_gram41_right := by decide +kernel

private def box12269_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram41_left.bind (run row12269Orientation.signs 7 0xb632b620b683b083b382b032b285))).map Grid.toRows)
private def box12269_15_gram42_run0 : Option (Grid 12) := box12269_15_gram42_run0Rows.map Grid.ofRows
private theorem box12269_15_gram42_run0_eq : (box12269_15_gram41_left.bind (run row12269Orientation.signs 7 0xb632b620b683b083b382b032b285)) = box12269_15_gram42_run0 := by decide +kernel

private theorem box12269_15_gram42_run : box12269_15_gram41_left.bind (run row12269Orientation.signs 7 0xb632b620b683b083b382b032b285) = box12269_15_gram42_run0 :=
  box12269_15_gram42_run0_eq

def box12269_15_gram42 : Tree 12 := .close 7 0xb632b620b683b083b382b032b285
private theorem box12269_15_gram42_checked : box12269_15_gram42.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram42_run (by decide +kernel)

private def box12269_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram41_right.bind (run row12269Orientation.signs 5 0x31202183817287628620))).map Grid.toRows)
private def box12269_15_gram43_run0 : Option (Grid 12) := box12269_15_gram43_run0Rows.map Grid.ofRows
private theorem box12269_15_gram43_run0_eq : (box12269_15_gram41_right.bind (run row12269Orientation.signs 5 0x31202183817287628620)) = box12269_15_gram43_run0 := by decide +kernel

private theorem box12269_15_gram43_run : box12269_15_gram41_right.bind (run row12269Orientation.signs 5 0x31202183817287628620) = box12269_15_gram43_run0 :=
  box12269_15_gram43_run0_eq

def box12269_15_gram43 : Tree 12 := .close 5 0x31202183817287628620
private theorem box12269_15_gram43_checked : box12269_15_gram43.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram43_run (by decide +kernel)

def box12269_15_gram41 : Tree 12 := .split 3 0x726360322130 2 8 (-61567976695786) box12269_15_gram42 box12269_15_gram43
private theorem box12269_15_gram41_checked : box12269_15_gram41.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram41_run box12269_15_gram41_left_eq box12269_15_gram41_right_eq box12269_15_gram42_checked box12269_15_gram43_checked

private def box12269_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram40_right.bind (run row12269Orientation.signs 2 0x61322130))).map Grid.toRows)
private def box12269_15_gram44_run0 : Option (Grid 12) := box12269_15_gram44_run0Rows.map Grid.ofRows
private theorem box12269_15_gram44_run0_eq : (box12269_15_gram40_right.bind (run row12269Orientation.signs 2 0x61322130)) = box12269_15_gram44_run0 := by decide +kernel

private theorem box12269_15_gram44_run : box12269_15_gram40_right.bind (run row12269Orientation.signs 2 0x61322130) = box12269_15_gram44_run0 :=
  box12269_15_gram44_run0_eq

private def box12269_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram44_run0 0 0 2 8 (-61567976695786) false).map Grid.toRows)
private def box12269_15_gram44_left : Option (Grid 12) := box12269_15_gram44_leftRows.map Grid.ofRows
private theorem box12269_15_gram44_left_eq : splitChild? row12269Orientation.signs box12269_15_gram44_run0 0 0 2 8 (-61567976695786) false = box12269_15_gram44_left := by decide +kernel

private def box12269_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram44_run0 0 0 2 8 (-61567976695786) true).map Grid.toRows)
private def box12269_15_gram44_right : Option (Grid 12) := box12269_15_gram44_rightRows.map Grid.ofRows
private theorem box12269_15_gram44_right_eq : splitChild? row12269Orientation.signs box12269_15_gram44_run0 0 0 2 8 (-61567976695786) true = box12269_15_gram44_right := by decide +kernel

private def box12269_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram44_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_15_gram45_run0 : Option (Grid 12) := box12269_15_gram45_run0Rows.map Grid.ofRows
private theorem box12269_15_gram45_run0_eq : (box12269_15_gram44_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_15_gram45_run0 := by decide +kernel

private theorem box12269_15_gram45_run : box12269_15_gram44_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_15_gram45_run0 :=
  box12269_15_gram45_run0_eq

private def box12269_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram45_run0 0 0 3 6 (97309804089540) false).map Grid.toRows)
private def box12269_15_gram45_left : Option (Grid 12) := box12269_15_gram45_leftRows.map Grid.ofRows
private theorem box12269_15_gram45_left_eq : splitChild? row12269Orientation.signs box12269_15_gram45_run0 0 0 3 6 (97309804089540) false = box12269_15_gram45_left := by decide +kernel

private def box12269_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram45_run0 0 0 3 6 (97309804089540) true).map Grid.toRows)
private def box12269_15_gram45_right : Option (Grid 12) := box12269_15_gram45_rightRows.map Grid.ofRows
private theorem box12269_15_gram45_right_eq : splitChild? row12269Orientation.signs box12269_15_gram45_run0 0 0 3 6 (97309804089540) true = box12269_15_gram45_right := by decide +kernel

private def box12269_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram45_left.bind (run row12269Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12269_15_gram46_run0 : Option (Grid 12) := box12269_15_gram46_run0Rows.map Grid.ofRows
private theorem box12269_15_gram46_run0_eq : (box12269_15_gram45_left.bind (run row12269Orientation.signs 2 0x65828632)) = box12269_15_gram46_run0 := by decide +kernel

private theorem box12269_15_gram46_run : box12269_15_gram45_left.bind (run row12269Orientation.signs 2 0x65828632) = box12269_15_gram46_run0 :=
  box12269_15_gram46_run0_eq

private def box12269_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram46_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box12269_15_gram46_left : Option (Grid 12) := box12269_15_gram46_leftRows.map Grid.ofRows
private theorem box12269_15_gram46_left_eq : splitChild? row12269Orientation.signs box12269_15_gram46_run0 0 0 2 3 (77413779309275) false = box12269_15_gram46_left := by decide +kernel

private def box12269_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram46_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box12269_15_gram46_right : Option (Grid 12) := box12269_15_gram46_rightRows.map Grid.ofRows
private theorem box12269_15_gram46_right_eq : splitChild? row12269Orientation.signs box12269_15_gram46_run0 0 0 2 3 (77413779309275) true = box12269_15_gram46_right := by decide +kernel

private def box12269_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram46_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_15_gram47_run0 : Option (Grid 12) := box12269_15_gram47_run0Rows.map Grid.ofRows
private theorem box12269_15_gram47_run0_eq : (box12269_15_gram46_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_15_gram47_run0 := by decide +kernel

private theorem box12269_15_gram47_run : box12269_15_gram46_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_15_gram47_run0 :=
  box12269_15_gram47_run0_eq

def box12269_15_gram47 : Tree 12 := .close 3 0x865286326532
private theorem box12269_15_gram47_checked : box12269_15_gram47.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box12269_15_gram47_run (by decide +kernel)

private def box12269_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram46_right.bind (run row12269Orientation.signs 8 0x21838162865265326582863261322130))).map Grid.toRows)
private def box12269_15_gram48_run0 : Option (Grid 12) := box12269_15_gram48_run0Rows.map Grid.ofRows
private theorem box12269_15_gram48_run0_eq : (box12269_15_gram46_right.bind (run row12269Orientation.signs 8 0x21838162865265326582863261322130)) = box12269_15_gram48_run0 := by decide +kernel

private theorem box12269_15_gram48_run : box12269_15_gram46_right.bind (run row12269Orientation.signs 8 0x21838162865265326582863261322130) = box12269_15_gram48_run0 :=
  box12269_15_gram48_run0_eq

def box12269_15_gram48 : Tree 12 := .close 8 0x21838162865265326582863261322130
private theorem box12269_15_gram48_checked : box12269_15_gram48.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram48_run (by decide +kernel)

def box12269_15_gram46 : Tree 12 := .split 2 0x65828632 2 3 (77413779309275) box12269_15_gram47 box12269_15_gram48
private theorem box12269_15_gram46_checked : box12269_15_gram46.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram46_run box12269_15_gram46_left_eq box12269_15_gram46_right_eq box12269_15_gram47_checked box12269_15_gram48_checked

private def box12269_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram45_right.bind (run row12269Orientation.signs 20 0x318281328130213032b8b386b68580628652653265b2b632b682b652658286738721726381636032))).map Grid.toRows)
private def box12269_15_gram49_run0 : Option (Grid 12) := box12269_15_gram49_run0Rows.map Grid.ofRows
private theorem box12269_15_gram49_run0_eq : (box12269_15_gram45_right.bind (run row12269Orientation.signs 20 0x318281328130213032b8b386b68580628652653265b2b632b682b652658286738721726381636032)) = box12269_15_gram49_run0 := by decide +kernel

private theorem box12269_15_gram49_run : box12269_15_gram45_right.bind (run row12269Orientation.signs 20 0x318281328130213032b8b386b68580628652653265b2b632b682b652658286738721726381636032) = box12269_15_gram49_run0 :=
  box12269_15_gram49_run0_eq

def box12269_15_gram49 : Tree 12 := .close 20 0x318281328130213032b8b386b68580628652653265b2b632b682b652658286738721726381636032
private theorem box12269_15_gram49_checked : box12269_15_gram49.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram49_run (by decide +kernel)

def box12269_15_gram45 : Tree 12 := .split 1 0xb285 3 6 (97309804089540) box12269_15_gram46 box12269_15_gram49
private theorem box12269_15_gram45_checked : box12269_15_gram45.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram45_run box12269_15_gram45_left_eq box12269_15_gram45_right_eq box12269_15_gram46_checked box12269_15_gram49_checked

private def box12269_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_gram44_right.bind (run row12269Orientation.signs 5 0x21838163618286328132))).map Grid.toRows)
private def box12269_15_gram50_run0 : Option (Grid 12) := box12269_15_gram50_run0Rows.map Grid.ofRows
private theorem box12269_15_gram50_run0_eq : (box12269_15_gram44_right.bind (run row12269Orientation.signs 5 0x21838163618286328132)) = box12269_15_gram50_run0 := by decide +kernel

private theorem box12269_15_gram50_run : box12269_15_gram44_right.bind (run row12269Orientation.signs 5 0x21838163618286328132) = box12269_15_gram50_run0 :=
  box12269_15_gram50_run0_eq

def box12269_15_gram50 : Tree 12 := .close 5 0x21838163618286328132
private theorem box12269_15_gram50_checked : box12269_15_gram50.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box12269_15_gram50_run (by decide +kernel)

def box12269_15_gram44 : Tree 12 := .split 2 0x61322130 2 8 (-61567976695786) box12269_15_gram45 box12269_15_gram50
private theorem box12269_15_gram44_checked : box12269_15_gram44.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram44_run box12269_15_gram44_left_eq box12269_15_gram44_right_eq box12269_15_gram45_checked box12269_15_gram50_checked

def box12269_15_gram40 : Tree 12 := .split 1 0x6130 2 3 (61567976857384) box12269_15_gram41 box12269_15_gram44
private theorem box12269_15_gram40_checked : box12269_15_gram40.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram40_run box12269_15_gram40_left_eq box12269_15_gram40_right_eq box12269_15_gram41_checked box12269_15_gram44_checked

def box12269_15_gram24 : Tree 12 := .split 0 0x0 3 6 (74831993377561) box12269_15_gram25 box12269_15_gram40
private theorem box12269_15_gram24_checked : box12269_15_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12269_15_gram24_run box12269_15_gram24_left_eq box12269_15_gram24_right_eq box12269_15_gram25_checked box12269_15_gram40_checked

def box12269_15_gram2 : Tree 12 := .split 0 0x0 2 8 (-93259581437970) box12269_15_gram3 box12269_15_gram24
theorem box12269_15_gram2_checked : box12269_15_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram2_run box12269_15_gram2_left_eq box12269_15_gram2_right_eq box12269_15_gram3_checked box12269_15_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
