module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box14.Bounds

/-! # Gram checks for row 12269 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12269_14_gram2_run : box12269_14_gram1_left.bind (run row12269Orientation.signs 0 0x0) = box12269_14_gram1_left :=
  run_from_zero row12269Orientation.signs 0 box12269_14_gram1_left

private def box12269_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram1_left 0 0 2 8 (-92434832834618) false).map Grid.toRows)
private def box12269_14_gram2_left : Option (Grid 12) := box12269_14_gram2_leftRows.map Grid.ofRows
private theorem box12269_14_gram2_left_eq : splitChild? row12269Orientation.signs box12269_14_gram1_left 0 0 2 8 (-92434832834618) false = box12269_14_gram2_left := by decide +kernel

private def box12269_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram1_left 0 0 2 8 (-92434832834618) true).map Grid.toRows)
private def box12269_14_gram2_right : Option (Grid 12) := box12269_14_gram2_rightRows.map Grid.ofRows
private theorem box12269_14_gram2_right_eq : splitChild? row12269Orientation.signs box12269_14_gram1_left 0 0 2 8 (-92434832834618) true = box12269_14_gram2_right := by decide +kernel

private def box12269_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram2_left.bind (run row12269Orientation.signs 15 0xa2b5b285658282b5b28582b5b28582b5b28582b5b28582b5b28582b5b285))).map Grid.toRows)
private def box12269_14_gram3_run0 : Option (Grid 12) := box12269_14_gram3_run0Rows.map Grid.ofRows
private theorem box12269_14_gram3_run0_eq : (box12269_14_gram2_left.bind (run row12269Orientation.signs 15 0xa2b5b285658282b5b28582b5b28582b5b28582b5b28582b5b28582b5b285)) = box12269_14_gram3_run0 := by decide +kernel

private theorem box12269_14_gram3_run : box12269_14_gram2_left.bind (run row12269Orientation.signs 15 0xa2b5b285658282b5b28582b5b28582b5b28582b5b28582b5b28582b5b285) = box12269_14_gram3_run0 :=
  box12269_14_gram3_run0_eq

private def box12269_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram3_run0 0 0 3 6 (73916127129659) false).map Grid.toRows)
private def box12269_14_gram3_left : Option (Grid 12) := box12269_14_gram3_leftRows.map Grid.ofRows
private theorem box12269_14_gram3_left_eq : splitChild? row12269Orientation.signs box12269_14_gram3_run0 0 0 3 6 (73916127129659) false = box12269_14_gram3_left := by decide +kernel

private def box12269_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram3_run0 0 0 3 6 (73916127129659) true).map Grid.toRows)
private def box12269_14_gram3_right : Option (Grid 12) := box12269_14_gram3_rightRows.map Grid.ofRows
private theorem box12269_14_gram3_right_eq : splitChild? row12269Orientation.signs box12269_14_gram3_run0 0 0 3 6 (73916127129659) true = box12269_14_gram3_right := by decide +kernel

private def box12269_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram3_left.bind (run row12269Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12269_14_gram4_run0 : Option (Grid 12) := box12269_14_gram4_run0Rows.map Grid.ofRows
private theorem box12269_14_gram4_run0_eq : (box12269_14_gram3_left.bind (run row12269Orientation.signs 1 0x6173)) = box12269_14_gram4_run0 := by decide +kernel

private theorem box12269_14_gram4_run : box12269_14_gram3_left.bind (run row12269Orientation.signs 1 0x6173) = box12269_14_gram4_run0 :=
  box12269_14_gram4_run0_eq

private def box12269_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram4_run0 0 0 2 3 (60606597705365) false).map Grid.toRows)
private def box12269_14_gram4_left : Option (Grid 12) := box12269_14_gram4_leftRows.map Grid.ofRows
private theorem box12269_14_gram4_left_eq : splitChild? row12269Orientation.signs box12269_14_gram4_run0 0 0 2 3 (60606597705365) false = box12269_14_gram4_left := by decide +kernel

private def box12269_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram4_run0 0 0 2 3 (60606597705365) true).map Grid.toRows)
private def box12269_14_gram4_right : Option (Grid 12) := box12269_14_gram4_rightRows.map Grid.ofRows
private theorem box12269_14_gram4_right_eq : splitChild? row12269Orientation.signs box12269_14_gram4_run0 0 0 2 3 (60606597705365) true = box12269_14_gram4_right := by decide +kernel

private def box12269_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram4_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_14_gram5_run0 : Option (Grid 12) := box12269_14_gram5_run0Rows.map Grid.ofRows
private theorem box12269_14_gram5_run0_eq : (box12269_14_gram4_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_14_gram5_run0 := by decide +kernel

private theorem box12269_14_gram5_run : box12269_14_gram4_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_14_gram5_run0 :=
  box12269_14_gram5_run0_eq

def box12269_14_gram5 : Tree 12 := .close 3 0x865286326532
private theorem box12269_14_gram5_checked : box12269_14_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram5_run (by decide +kernel)

private def box12269_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram4_right.bind (run row12269Orientation.signs 3 0xb38265322130))).map Grid.toRows)
private def box12269_14_gram6_run0 : Option (Grid 12) := box12269_14_gram6_run0Rows.map Grid.ofRows
private theorem box12269_14_gram6_run0_eq : (box12269_14_gram4_right.bind (run row12269Orientation.signs 3 0xb38265322130)) = box12269_14_gram6_run0 := by decide +kernel

private theorem box12269_14_gram6_run : box12269_14_gram4_right.bind (run row12269Orientation.signs 3 0xb38265322130) = box12269_14_gram6_run0 :=
  box12269_14_gram6_run0_eq

private def box12269_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram6_run0 0 0 3 6 (51347244694184) false).map Grid.toRows)
private def box12269_14_gram6_left : Option (Grid 12) := box12269_14_gram6_leftRows.map Grid.ofRows
private theorem box12269_14_gram6_left_eq : splitChild? row12269Orientation.signs box12269_14_gram6_run0 0 0 3 6 (51347244694184) false = box12269_14_gram6_left := by decide +kernel

private def box12269_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram6_run0 0 0 3 6 (51347244694184) true).map Grid.toRows)
private def box12269_14_gram6_right : Option (Grid 12) := box12269_14_gram6_rightRows.map Grid.ofRows
private theorem box12269_14_gram6_right_eq : splitChild? row12269Orientation.signs box12269_14_gram6_run0 0 0 3 6 (51347244694184) true = box12269_14_gram6_right := by decide +kernel

private def box12269_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram6_left.bind (run row12269Orientation.signs 6 0x5120b1838163506361326032))).map Grid.toRows)
private def box12269_14_gram7_run0 : Option (Grid 12) := box12269_14_gram7_run0Rows.map Grid.ofRows
private theorem box12269_14_gram7_run0_eq : (box12269_14_gram6_left.bind (run row12269Orientation.signs 6 0x5120b1838163506361326032)) = box12269_14_gram7_run0 := by decide +kernel

private theorem box12269_14_gram7_run : box12269_14_gram6_left.bind (run row12269Orientation.signs 6 0x5120b1838163506361326032) = box12269_14_gram7_run0 :=
  box12269_14_gram7_run0_eq

private def box12269_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram7_run0 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box12269_14_gram7_left : Option (Grid 12) := box12269_14_gram7_leftRows.map Grid.ofRows
private theorem box12269_14_gram7_left_eq : splitChild? row12269Orientation.signs box12269_14_gram7_run0 0 0 2 3 (76520715428693) false = box12269_14_gram7_left := by decide +kernel

private def box12269_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram7_run0 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box12269_14_gram7_right : Option (Grid 12) := box12269_14_gram7_rightRows.map Grid.ofRows
private theorem box12269_14_gram7_right_eq : splitChild? row12269Orientation.signs box12269_14_gram7_run0 0 0 2 3 (76520715428693) true = box12269_14_gram7_right := by decide +kernel

private def box12269_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram7_left.bind (run row12269Orientation.signs 23 0x31a7a3b6a1b66194a6b3a1b291b2b362b132a32164b9b6a7b386a276b732b632a67192b37263b382b65261322130))).map Grid.toRows)
private def box12269_14_gram8_run0 : Option (Grid 12) := box12269_14_gram8_run0Rows.map Grid.ofRows
private theorem box12269_14_gram8_run0_eq : (box12269_14_gram7_left.bind (run row12269Orientation.signs 23 0x31a7a3b6a1b66194a6b3a1b291b2b362b132a32164b9b6a7b386a276b732b632a67192b37263b382b65261322130)) = box12269_14_gram8_run0 := by decide +kernel

private theorem box12269_14_gram8_run : box12269_14_gram7_left.bind (run row12269Orientation.signs 23 0x31a7a3b6a1b66194a6b3a1b291b2b362b132a32164b9b6a7b386a276b732b632a67192b37263b382b65261322130) = box12269_14_gram8_run0 :=
  box12269_14_gram8_run0_eq

def box12269_14_gram8 : Tree 12 := .close 23 0x31a7a3b6a1b66194a6b3a1b291b2b362b132a32164b9b6a7b386a276b732b632a67192b37263b382b65261322130
private theorem box12269_14_gram8_checked : box12269_14_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram8_run (by decide +kernel)

private def box12269_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram7_right.bind (run row12269Orientation.signs 10 0xb6a792b1b721b132a6717263b382613251322130))).map Grid.toRows)
private def box12269_14_gram9_run0 : Option (Grid 12) := box12269_14_gram9_run0Rows.map Grid.ofRows
private theorem box12269_14_gram9_run0_eq : (box12269_14_gram7_right.bind (run row12269Orientation.signs 10 0xb6a792b1b721b132a6717263b382613251322130)) = box12269_14_gram9_run0 := by decide +kernel

private theorem box12269_14_gram9_run : box12269_14_gram7_right.bind (run row12269Orientation.signs 10 0xb6a792b1b721b132a6717263b382613251322130) = box12269_14_gram9_run0 :=
  box12269_14_gram9_run0_eq

private def box12269_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram9_run0 0 0 3 6 (40062803476447) false).map Grid.toRows)
private def box12269_14_gram9_left : Option (Grid 12) := box12269_14_gram9_leftRows.map Grid.ofRows
private theorem box12269_14_gram9_left_eq : splitChild? row12269Orientation.signs box12269_14_gram9_run0 0 0 3 6 (40062803476447) false = box12269_14_gram9_left := by decide +kernel

private def box12269_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram9_run0 0 0 3 6 (40062803476447) true).map Grid.toRows)
private def box12269_14_gram9_right : Option (Grid 12) := box12269_14_gram9_rightRows.map Grid.ofRows
private theorem box12269_14_gram9_right_eq : splitChild? row12269Orientation.signs box12269_14_gram9_run0 0 0 3 6 (40062803476447) true = box12269_14_gram9_right := by decide +kernel

private def box12269_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram9_left.bind (run row12269Orientation.signs 5 0xa276a671927672636132))).map Grid.toRows)
private def box12269_14_gram10_run0 : Option (Grid 12) := box12269_14_gram10_run0Rows.map Grid.ofRows
private theorem box12269_14_gram10_run0_eq : (box12269_14_gram9_left.bind (run row12269Orientation.signs 5 0xa276a671927672636132)) = box12269_14_gram10_run0 := by decide +kernel

private theorem box12269_14_gram10_run : box12269_14_gram9_left.bind (run row12269Orientation.signs 5 0xa276a671927672636132) = box12269_14_gram10_run0 :=
  box12269_14_gram10_run0_eq

private def box12269_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram10_run0 0 0 2 3 (84477774290357) false).map Grid.toRows)
private def box12269_14_gram10_left : Option (Grid 12) := box12269_14_gram10_leftRows.map Grid.ofRows
private theorem box12269_14_gram10_left_eq : splitChild? row12269Orientation.signs box12269_14_gram10_run0 0 0 2 3 (84477774290357) false = box12269_14_gram10_left := by decide +kernel

private def box12269_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram10_run0 0 0 2 3 (84477774290357) true).map Grid.toRows)
private def box12269_14_gram10_right : Option (Grid 12) := box12269_14_gram10_rightRows.map Grid.ofRows
private theorem box12269_14_gram10_right_eq : splitChild? row12269Orientation.signs box12269_14_gram10_run0 0 0 2 3 (84477774290357) true = box12269_14_gram10_right := by decide +kernel

private def box12269_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram10_left.bind (run row12269Orientation.signs 16 0xa673a3b2b362a321b6a7a276a6b37263a1b2b382b652b15265325132a3212130))).map Grid.toRows)
private def box12269_14_gram11_run0 : Option (Grid 12) := box12269_14_gram11_run0Rows.map Grid.ofRows
private theorem box12269_14_gram11_run0_eq : (box12269_14_gram10_left.bind (run row12269Orientation.signs 16 0xa673a3b2b362a321b6a7a276a6b37263a1b2b382b652b15265325132a3212130)) = box12269_14_gram11_run0 := by decide +kernel

private theorem box12269_14_gram11_run : box12269_14_gram10_left.bind (run row12269Orientation.signs 16 0xa673a3b2b362a321b6a7a276a6b37263a1b2b382b652b15265325132a3212130) = box12269_14_gram11_run0 :=
  box12269_14_gram11_run0_eq

def box12269_14_gram11 : Tree 12 := .close 16 0xa673a3b2b362a321b6a7a276a6b37263a1b2b382b652b15265325132a3212130
private theorem box12269_14_gram11_checked : box12269_14_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram11_run (by decide +kernel)

private def box12269_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram10_right.bind (run row12269Orientation.signs 20 0x6194643040314321429692b14391421064b992769763726393b291b2b182b6528132613260322130))).map Grid.toRows)
private def box12269_14_gram12_run0 : Option (Grid 12) := box12269_14_gram12_run0Rows.map Grid.ofRows
private theorem box12269_14_gram12_run0_eq : (box12269_14_gram10_right.bind (run row12269Orientation.signs 20 0x6194643040314321429692b14391421064b992769763726393b291b2b182b6528132613260322130)) = box12269_14_gram12_run0 := by decide +kernel

private theorem box12269_14_gram12_run : box12269_14_gram10_right.bind (run row12269Orientation.signs 20 0x6194643040314321429692b14391421064b992769763726393b291b2b182b6528132613260322130) = box12269_14_gram12_run0 :=
  box12269_14_gram12_run0_eq

def box12269_14_gram12 : Tree 12 := .close 20 0x6194643040314321429692b14391421064b992769763726393b291b2b182b6528132613260322130
private theorem box12269_14_gram12_checked : box12269_14_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram12_run (by decide +kernel)

def box12269_14_gram10 : Tree 12 := .split 5 0xa276a671927672636132 2 3 (84477774290357) box12269_14_gram11 box12269_14_gram12
private theorem box12269_14_gram10_checked : box12269_14_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram10_run box12269_14_gram10_left_eq box12269_14_gram10_right_eq box12269_14_gram11_checked box12269_14_gram12_checked

private def box12269_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram9_right.bind (run row12269Orientation.signs 32 0x21b992b6b19691a4a9b2a1b2b1a2b98292b1a251a5b8b6a792b6a276a194a673a8b2a3b291b2b1a2b362a941b721a321b6a7a276a194a1b291b2b1a2a671a271a941b721a276a194a1b291b2b132a6717130a276927672637063b362b65261326032))).map Grid.toRows)
private def box12269_14_gram13_run0 : Option (Grid 12) := box12269_14_gram13_run0Rows.map Grid.ofRows
private theorem box12269_14_gram13_run0_eq : (box12269_14_gram9_right.bind (run row12269Orientation.signs 32 0x21b992b6b19691a4a9b2a1b2b1a2b98292b1a251a5b8b6a792b6a276a194a673a8b2a3b291b2b1a2b362a941b721a321b6a7a276a194a1b291b2b1a2a671a271a941b721a276a194a1b291b2b132a6717130a276927672637063b362b65261326032)) = box12269_14_gram13_run0 := by decide +kernel

private def box12269_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram13_run0.bind (run row12269Orientation.signs 17 0x21b992b6b19691a4a9b2a1b2b1a2b98292b1a251a5b8b6a792b6a276a194a673a8b2))).map Grid.toRows)
private def box12269_14_gram13_run32 : Option (Grid 12) := box12269_14_gram13_run32Rows.map Grid.ofRows
private theorem box12269_14_gram13_run32_eq : (box12269_14_gram13_run0.bind (run row12269Orientation.signs 17 0x21b992b6b19691a4a9b2a1b2b1a2b98292b1a251a5b8b6a792b6a276a194a673a8b2)) = box12269_14_gram13_run32 := by decide +kernel

private theorem box12269_14_gram13_run : box12269_14_gram9_right.bind (run row12269Orientation.signs 49 0x21b992b6b19691a4a9b2a1b2b1a2b98292b1a251a5b8b6a792b6a276a194a673a8b2a3b291b2b1a2b362a941b721a321b6a7a276a194a1b291b2b1a2a671a271a941b721a276a194a1b291b2b132a6717130a276927672637063b362b65261326032) = box12269_14_gram13_run32 :=
  run_from_eq row12269Orientation.signs 32 17 0x21b992b6b19691a4a9b2a1b2b1a2b98292b1a251a5b8b6a792b6a276a194a673a8b2a3b291b2b1a2b362a941b721a321b6a7a276a194a1b291b2b1a2a671a271a941b721a276a194a1b291b2b132a6717130a276927672637063b362b65261326032 box12269_14_gram13_run0_eq (box12269_14_gram13_run32_eq)

def box12269_14_gram13 : Tree 12 := .close 49 0x21b992b6b19691a4a9b2a1b2b1a2b98292b1a251a5b8b6a792b6a276a194a673a8b2a3b291b2b1a2b362a941b721a321b6a7a276a194a1b291b2b1a2a671a271a941b721a276a194a1b291b2b132a6717130a276927672637063b362b65261326032
private theorem box12269_14_gram13_checked : box12269_14_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram13_run (by decide +kernel)

def box12269_14_gram9 : Tree 12 := .split 10 0xb6a792b1b721b132a6717263b382613251322130 3 6 (40062803476447) box12269_14_gram10 box12269_14_gram13
private theorem box12269_14_gram9_checked : box12269_14_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram9_run box12269_14_gram9_left_eq box12269_14_gram9_right_eq box12269_14_gram10_checked box12269_14_gram13_checked

def box12269_14_gram7 : Tree 12 := .split 6 0x5120b1838163506361326032 2 3 (76520715428693) box12269_14_gram8 box12269_14_gram9
private theorem box12269_14_gram7_checked : box12269_14_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram7_run box12269_14_gram7_left_eq box12269_14_gram7_right_eq box12269_14_gram8_checked box12269_14_gram9_checked

private def box12269_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram6_right.bind (run row12269Orientation.signs 32 0xa1b2b362b6a7a276a671b721a1b2b132a276b362b6a7a671b721a1b2b132b362b6a7a276a671b721a1b2b132b1205120a276b182b082b052a671726381635063b65261326032))).map Grid.toRows)
private def box12269_14_gram14_run0 : Option (Grid 12) := box12269_14_gram14_run0Rows.map Grid.ofRows
private theorem box12269_14_gram14_run0_eq : (box12269_14_gram6_right.bind (run row12269Orientation.signs 32 0xa1b2b362b6a7a276a671b721a1b2b132a276b362b6a7a671b721a1b2b132b362b6a7a276a671b721a1b2b132b1205120a276b182b082b052a671726381635063b65261326032)) = box12269_14_gram14_run0 := by decide +kernel

private def box12269_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram14_run0.bind (run row12269Orientation.signs 3 0xa1b2b362b6a7))).map Grid.toRows)
private def box12269_14_gram14_run32 : Option (Grid 12) := box12269_14_gram14_run32Rows.map Grid.ofRows
private theorem box12269_14_gram14_run32_eq : (box12269_14_gram14_run0.bind (run row12269Orientation.signs 3 0xa1b2b362b6a7)) = box12269_14_gram14_run32 := by decide +kernel

private theorem box12269_14_gram14_run : box12269_14_gram6_right.bind (run row12269Orientation.signs 35 0xa1b2b362b6a7a276a671b721a1b2b132a276b362b6a7a671b721a1b2b132b362b6a7a276a671b721a1b2b132b1205120a276b182b082b052a671726381635063b65261326032) = box12269_14_gram14_run32 :=
  run_from_eq row12269Orientation.signs 32 3 0xa1b2b362b6a7a276a671b721a1b2b132a276b362b6a7a671b721a1b2b132b362b6a7a276a671b721a1b2b132b1205120a276b182b082b052a671726381635063b65261326032 box12269_14_gram14_run0_eq (box12269_14_gram14_run32_eq)

private def box12269_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram14_run32 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box12269_14_gram14_left : Option (Grid 12) := box12269_14_gram14_leftRows.map Grid.ofRows
private theorem box12269_14_gram14_left_eq : splitChild? row12269Orientation.signs box12269_14_gram14_run32 0 0 2 3 (76520715428693) false = box12269_14_gram14_left := by decide +kernel

private def box12269_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram14_run32 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box12269_14_gram14_right : Option (Grid 12) := box12269_14_gram14_rightRows.map Grid.ofRows
private theorem box12269_14_gram14_right_eq : splitChild? row12269Orientation.signs box12269_14_gram14_run32 0 0 2 3 (76520715428693) true = box12269_14_gram14_right := by decide +kernel

private def box12269_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram14_left.bind (run row12269Orientation.signs 15 0x32a7a3b6a376a276a6b3b6737263b653b38263825382b36286526532a321))).map Grid.toRows)
private def box12269_14_gram15_run0 : Option (Grid 12) := box12269_14_gram15_run0Rows.map Grid.ofRows
private theorem box12269_14_gram15_run0_eq : (box12269_14_gram14_left.bind (run row12269Orientation.signs 15 0x32a7a3b6a376a276a6b3b6737263b653b38263825382b36286526532a321)) = box12269_14_gram15_run0 := by decide +kernel

private theorem box12269_14_gram15_run : box12269_14_gram14_left.bind (run row12269Orientation.signs 15 0x32a7a3b6a376a276a6b3b6737263b653b38263825382b36286526532a321) = box12269_14_gram15_run0 :=
  box12269_14_gram15_run0_eq

def box12269_14_gram15 : Tree 12 := .close 15 0x32a7a3b6a376a276a6b3b6737263b653b38263825382b36286526532a321
private theorem box12269_14_gram15_checked : box12269_14_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram15_run (by decide +kernel)

private def box12269_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram14_right.bind (run row12269Orientation.signs 32 0xa251a241421042baa5b8a276a1b4b483b183a653a8b2a5b2a3b2a1b281b2b362b1325132a2714031b4214321a5b853b8b6a772b642969286a276a1b4b183a8b286b2a1b281b2b362b132713292b172b1a671a271b7214210a3b7b6a7a276a8b5a194a5b2a1b291b2b362b13292b1a671a2714031b721b6a7a276a194b183816386b2a1b291b2b362b162a6714371a271b721b6a792b6a276a194a1b291b2b1327132a671a271b72164b9b6a792b6a2767263a1b2b382b65286526532b13271326132a671b7212130))).map Grid.toRows)
private def box12269_14_gram16_run0 : Option (Grid 12) := box12269_14_gram16_run0Rows.map Grid.ofRows
private theorem box12269_14_gram16_run0_eq : (box12269_14_gram14_right.bind (run row12269Orientation.signs 32 0xa251a241421042baa5b8a276a1b4b483b183a653a8b2a5b2a3b2a1b281b2b362b1325132a2714031b4214321a5b853b8b6a772b642969286a276a1b4b183a8b286b2a1b281b2b362b132713292b172b1a671a271b7214210a3b7b6a7a276a8b5a194a5b2a1b291b2b362b13292b1a671a2714031b721b6a7a276a194b183816386b2a1b291b2b362b162a6714371a271b721b6a792b6a276a194a1b291b2b1327132a671a271b72164b9b6a792b6a2767263a1b2b382b65286526532b13271326132a671b7212130)) = box12269_14_gram16_run0 := by decide +kernel

private def box12269_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram16_run0.bind (run row12269Orientation.signs 32 0xa251a241421042baa5b8a276a1b4b483b183a653a8b2a5b2a3b2a1b281b2b362b1325132a2714031b4214321a5b853b8b6a772b642969286a276a1b4b183a8b286b2a1b281b2b362b132713292b172b1a671a271b7214210a3b7b6a7a276a8b5a194a5b2a1b291b2b362b13292b1a671a2714031b721b6a7a276a194b183816386b2a1b291b2b362))).map Grid.toRows)
private def box12269_14_gram16_run32 : Option (Grid 12) := box12269_14_gram16_run32Rows.map Grid.ofRows
private theorem box12269_14_gram16_run32_eq : (box12269_14_gram16_run0.bind (run row12269Orientation.signs 32 0xa251a241421042baa5b8a276a1b4b483b183a653a8b2a5b2a3b2a1b281b2b362b1325132a2714031b4214321a5b853b8b6a772b642969286a276a1b4b183a8b286b2a1b281b2b362b132713292b172b1a671a271b7214210a3b7b6a7a276a8b5a194a5b2a1b291b2b362b13292b1a671a2714031b721b6a7a276a194b183816386b2a1b291b2b362)) = box12269_14_gram16_run32 := by decide +kernel

private def box12269_14_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram16_run32.bind (run row12269Orientation.signs 32 0xa251a241421042baa5b8a276a1b4b483b183a653a8b2a5b2a3b2a1b281b2b362b1325132a2714031b4214321a5b853b8b6a772b642969286a276a1b4b183a8b286b2a1b281b2b362))).map Grid.toRows)
private def box12269_14_gram16_run64 : Option (Grid 12) := box12269_14_gram16_run64Rows.map Grid.ofRows
private theorem box12269_14_gram16_run64_eq : (box12269_14_gram16_run32.bind (run row12269Orientation.signs 32 0xa251a241421042baa5b8a276a1b4b483b183a653a8b2a5b2a3b2a1b281b2b362b1325132a2714031b4214321a5b853b8b6a772b642969286a276a1b4b183a8b286b2a1b281b2b362)) = box12269_14_gram16_run64 := by decide +kernel

private def box12269_14_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram16_run64.bind (run row12269Orientation.signs 4 0xa251a241421042ba))).map Grid.toRows)
private def box12269_14_gram16_run96 : Option (Grid 12) := box12269_14_gram16_run96Rows.map Grid.ofRows
private theorem box12269_14_gram16_run96_eq : (box12269_14_gram16_run64.bind (run row12269Orientation.signs 4 0xa251a241421042ba)) = box12269_14_gram16_run96 := by decide +kernel

private theorem box12269_14_gram16_run : box12269_14_gram14_right.bind (run row12269Orientation.signs 100 0xa251a241421042baa5b8a276a1b4b483b183a653a8b2a5b2a3b2a1b281b2b362b1325132a2714031b4214321a5b853b8b6a772b642969286a276a1b4b183a8b286b2a1b281b2b362b132713292b172b1a671a271b7214210a3b7b6a7a276a8b5a194a5b2a1b291b2b362b13292b1a671a2714031b721b6a7a276a194b183816386b2a1b291b2b362b162a6714371a271b721b6a792b6a276a194a1b291b2b1327132a671a271b72164b9b6a792b6a2767263a1b2b382b65286526532b13271326132a671b7212130) = box12269_14_gram16_run96 :=
  run_from_eq row12269Orientation.signs 32 68 0xa251a241421042baa5b8a276a1b4b483b183a653a8b2a5b2a3b2a1b281b2b362b1325132a2714031b4214321a5b853b8b6a772b642969286a276a1b4b183a8b286b2a1b281b2b362b132713292b172b1a671a271b7214210a3b7b6a7a276a8b5a194a5b2a1b291b2b362b13292b1a671a2714031b721b6a7a276a194b183816386b2a1b291b2b362b162a6714371a271b721b6a792b6a276a194a1b291b2b1327132a671a271b72164b9b6a792b6a2767263a1b2b382b65286526532b13271326132a671b7212130 box12269_14_gram16_run0_eq (run_from_eq row12269Orientation.signs 32 36 0xa251a241421042baa5b8a276a1b4b483b183a653a8b2a5b2a3b2a1b281b2b362b1325132a2714031b4214321a5b853b8b6a772b642969286a276a1b4b183a8b286b2a1b281b2b362b132713292b172b1a671a271b7214210a3b7b6a7a276a8b5a194a5b2a1b291b2b362b13292b1a671a2714031b721b6a7a276a194b183816386b2a1b291b2b362 box12269_14_gram16_run32_eq (run_from_eq row12269Orientation.signs 32 4 0xa251a241421042baa5b8a276a1b4b483b183a653a8b2a5b2a3b2a1b281b2b362b1325132a2714031b4214321a5b853b8b6a772b642969286a276a1b4b183a8b286b2a1b281b2b362 box12269_14_gram16_run64_eq (box12269_14_gram16_run96_eq)))

def box12269_14_gram16 : Tree 12 := .close 100 0xa251a241421042baa5b8a276a1b4b483b183a653a8b2a5b2a3b2a1b281b2b362b1325132a2714031b4214321a5b853b8b6a772b642969286a276a1b4b183a8b286b2a1b281b2b362b132713292b172b1a671a271b7214210a3b7b6a7a276a8b5a194a5b2a1b291b2b362b13292b1a671a2714031b721b6a7a276a194b183816386b2a1b291b2b362b162a6714371a271b721b6a792b6a276a194a1b291b2b1327132a671a271b72164b9b6a792b6a2767263a1b2b382b65286526532b13271326132a671b7212130
private theorem box12269_14_gram16_checked : box12269_14_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram16_run (by decide +kernel)

def box12269_14_gram14 : Tree 12 := .split 35 0xa1b2b362b6a7a276a671b721a1b2b132a276b362b6a7a671b721a1b2b132b362b6a7a276a671b721a1b2b132b1205120a276b182b082b052a671726381635063b65261326032 2 3 (76520715428693) box12269_14_gram15 box12269_14_gram16
private theorem box12269_14_gram14_checked : box12269_14_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram14_run box12269_14_gram14_left_eq box12269_14_gram14_right_eq box12269_14_gram15_checked box12269_14_gram16_checked

def box12269_14_gram6 : Tree 12 := .split 3 0xb38265322130 3 6 (51347244694184) box12269_14_gram7 box12269_14_gram14
private theorem box12269_14_gram6_checked : box12269_14_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram6_run box12269_14_gram6_left_eq box12269_14_gram6_right_eq box12269_14_gram7_checked box12269_14_gram14_checked

def box12269_14_gram4 : Tree 12 := .split 1 0x6173 2 3 (60606597705365) box12269_14_gram5 box12269_14_gram6
private theorem box12269_14_gram4_checked : box12269_14_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram4_run box12269_14_gram4_left_eq box12269_14_gram4_right_eq box12269_14_gram5_checked box12269_14_gram6_checked

private def box12269_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram3_right.bind (run row12269Orientation.signs 3 0x613065828632))).map Grid.toRows)
private def box12269_14_gram17_run0 : Option (Grid 12) := box12269_14_gram17_run0Rows.map Grid.ofRows
private theorem box12269_14_gram17_run0_eq : (box12269_14_gram3_right.bind (run row12269Orientation.signs 3 0x613065828632)) = box12269_14_gram17_run0 := by decide +kernel

private theorem box12269_14_gram17_run : box12269_14_gram3_right.bind (run row12269Orientation.signs 3 0x613065828632) = box12269_14_gram17_run0 :=
  box12269_14_gram17_run0_eq

private def box12269_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram17_run0 0 0 2 3 (60606597705365) false).map Grid.toRows)
private def box12269_14_gram17_left : Option (Grid 12) := box12269_14_gram17_leftRows.map Grid.ofRows
private theorem box12269_14_gram17_left_eq : splitChild? row12269Orientation.signs box12269_14_gram17_run0 0 0 2 3 (60606597705365) false = box12269_14_gram17_left := by decide +kernel

private def box12269_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram17_run0 0 0 2 3 (60606597705365) true).map Grid.toRows)
private def box12269_14_gram17_right : Option (Grid 12) := box12269_14_gram17_rightRows.map Grid.ofRows
private theorem box12269_14_gram17_right_eq : splitChild? row12269Orientation.signs box12269_14_gram17_run0 0 0 2 3 (60606597705365) true = box12269_14_gram17_right := by decide +kernel

private def box12269_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram17_left.bind (run row12269Orientation.signs 6 0x63b2b682b382b65286326532))).map Grid.toRows)
private def box12269_14_gram18_run0 : Option (Grid 12) := box12269_14_gram18_run0Rows.map Grid.ofRows
private theorem box12269_14_gram18_run0_eq : (box12269_14_gram17_left.bind (run row12269Orientation.signs 6 0x63b2b682b382b65286326532)) = box12269_14_gram18_run0 := by decide +kernel

private theorem box12269_14_gram18_run : box12269_14_gram17_left.bind (run row12269Orientation.signs 6 0x63b2b682b382b65286326532) = box12269_14_gram18_run0 :=
  box12269_14_gram18_run0_eq

def box12269_14_gram18 : Tree 12 := .close 6 0x63b2b682b382b65286326532
private theorem box12269_14_gram18_checked : box12269_14_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram18_run (by decide +kernel)

private def box12269_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram17_right.bind (run row12269Orientation.signs 9 0xb132b183b3868162b6528652653261322130))).map Grid.toRows)
private def box12269_14_gram19_run0 : Option (Grid 12) := box12269_14_gram19_run0Rows.map Grid.ofRows
private theorem box12269_14_gram19_run0_eq : (box12269_14_gram17_right.bind (run row12269Orientation.signs 9 0xb132b183b3868162b6528652653261322130)) = box12269_14_gram19_run0 := by decide +kernel

private theorem box12269_14_gram19_run : box12269_14_gram17_right.bind (run row12269Orientation.signs 9 0xb132b183b3868162b6528652653261322130) = box12269_14_gram19_run0 :=
  box12269_14_gram19_run0_eq

private def box12269_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram19_run0 0 0 3 6 (96485009565133) false).map Grid.toRows)
private def box12269_14_gram19_left : Option (Grid 12) := box12269_14_gram19_leftRows.map Grid.ofRows
private theorem box12269_14_gram19_left_eq : splitChild? row12269Orientation.signs box12269_14_gram19_run0 0 0 3 6 (96485009565133) false = box12269_14_gram19_left := by decide +kernel

private def box12269_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram19_run0 0 0 3 6 (96485009565133) true).map Grid.toRows)
private def box12269_14_gram19_right : Option (Grid 12) := box12269_14_gram19_rightRows.map Grid.ofRows
private theorem box12269_14_gram19_right_eq : splitChild? row12269Orientation.signs box12269_14_gram19_run0 0 0 3 6 (96485009565133) true = box12269_14_gram19_right := by decide +kernel

private def box12269_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram19_left.bind (run row12269Orientation.signs 14 0xb6a7a6b3b673b632a671b721b321a321a1b2b172a27672636132a671))).map Grid.toRows)
private def box12269_14_gram20_run0 : Option (Grid 12) := box12269_14_gram20_run0Rows.map Grid.ofRows
private theorem box12269_14_gram20_run0_eq : (box12269_14_gram19_left.bind (run row12269Orientation.signs 14 0xb6a7a6b3b673b632a671b721b321a321a1b2b172a27672636132a671)) = box12269_14_gram20_run0 := by decide +kernel

private theorem box12269_14_gram20_run : box12269_14_gram19_left.bind (run row12269Orientation.signs 14 0xb6a7a6b3b673b632a671b721b321a321a1b2b172a27672636132a671) = box12269_14_gram20_run0 :=
  box12269_14_gram20_run0_eq

def box12269_14_gram20 : Tree 12 := .close 14 0xb6a7a6b3b673b632a671b721b321a321a1b2b172a27672636132a671
private theorem box12269_14_gram20_checked : box12269_14_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram20_run (by decide +kernel)

private def box12269_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram19_right.bind (run row12269Orientation.signs 6 0x31b2b372b172b721b3867263))).map Grid.toRows)
private def box12269_14_gram21_run0 : Option (Grid 12) := box12269_14_gram21_run0Rows.map Grid.ofRows
private theorem box12269_14_gram21_run0_eq : (box12269_14_gram19_right.bind (run row12269Orientation.signs 6 0x31b2b372b172b721b3867263)) = box12269_14_gram21_run0 := by decide +kernel

private theorem box12269_14_gram21_run : box12269_14_gram19_right.bind (run row12269Orientation.signs 6 0x31b2b372b172b721b3867263) = box12269_14_gram21_run0 :=
  box12269_14_gram21_run0_eq

def box12269_14_gram21 : Tree 12 := .close 6 0x31b2b372b172b721b3867263
private theorem box12269_14_gram21_checked : box12269_14_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram21_run (by decide +kernel)

def box12269_14_gram19 : Tree 12 := .split 9 0xb132b183b3868162b6528652653261322130 3 6 (96485009565133) box12269_14_gram20 box12269_14_gram21
private theorem box12269_14_gram19_checked : box12269_14_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram19_run box12269_14_gram19_left_eq box12269_14_gram19_right_eq box12269_14_gram20_checked box12269_14_gram21_checked

def box12269_14_gram17 : Tree 12 := .split 3 0x613065828632 2 3 (60606597705365) box12269_14_gram18 box12269_14_gram19
private theorem box12269_14_gram17_checked : box12269_14_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram17_run box12269_14_gram17_left_eq box12269_14_gram17_right_eq box12269_14_gram18_checked box12269_14_gram19_checked

def box12269_14_gram3 : Tree 12 := .split 15 0xa2b5b285658282b5b28582b5b28582b5b28582b5b28582b5b28582b5b285 3 6 (73916127129659) box12269_14_gram4 box12269_14_gram17
private theorem box12269_14_gram3_checked : box12269_14_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram3_run box12269_14_gram3_left_eq box12269_14_gram3_right_eq box12269_14_gram4_checked box12269_14_gram17_checked

private theorem box12269_14_gram22_run : box12269_14_gram2_right.bind (run row12269Orientation.signs 0 0x0) = box12269_14_gram2_right :=
  run_from_zero row12269Orientation.signs 0 box12269_14_gram2_right

private def box12269_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram2_right 0 0 3 6 (73916127129659) false).map Grid.toRows)
private def box12269_14_gram22_left : Option (Grid 12) := box12269_14_gram22_leftRows.map Grid.ofRows
private theorem box12269_14_gram22_left_eq : splitChild? row12269Orientation.signs box12269_14_gram2_right 0 0 3 6 (73916127129659) false = box12269_14_gram22_left := by decide +kernel

private def box12269_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram2_right 0 0 3 6 (73916127129659) true).map Grid.toRows)
private def box12269_14_gram22_right : Option (Grid 12) := box12269_14_gram22_rightRows.map Grid.ofRows
private theorem box12269_14_gram22_right_eq : splitChild? row12269Orientation.signs box12269_14_gram2_right 0 0 3 6 (73916127129659) true = box12269_14_gram22_right := by decide +kernel

private def box12269_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram22_left.bind (run row12269Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12269_14_gram23_run0 : Option (Grid 12) := box12269_14_gram23_run0Rows.map Grid.ofRows
private theorem box12269_14_gram23_run0_eq : (box12269_14_gram22_left.bind (run row12269Orientation.signs 1 0x6173)) = box12269_14_gram23_run0 := by decide +kernel

private theorem box12269_14_gram23_run : box12269_14_gram22_left.bind (run row12269Orientation.signs 1 0x6173) = box12269_14_gram23_run0 :=
  box12269_14_gram23_run0_eq

private def box12269_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram23_run0 0 0 2 3 (60606597705365) false).map Grid.toRows)
private def box12269_14_gram23_left : Option (Grid 12) := box12269_14_gram23_leftRows.map Grid.ofRows
private theorem box12269_14_gram23_left_eq : splitChild? row12269Orientation.signs box12269_14_gram23_run0 0 0 2 3 (60606597705365) false = box12269_14_gram23_left := by decide +kernel

private def box12269_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram23_run0 0 0 2 3 (60606597705365) true).map Grid.toRows)
private def box12269_14_gram23_right : Option (Grid 12) := box12269_14_gram23_rightRows.map Grid.ofRows
private theorem box12269_14_gram23_right_eq : splitChild? row12269Orientation.signs box12269_14_gram23_run0 0 0 2 3 (60606597705365) true = box12269_14_gram23_right := by decide +kernel

private def box12269_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram23_left.bind (run row12269Orientation.signs 4 0x8263638286526532))).map Grid.toRows)
private def box12269_14_gram24_run0 : Option (Grid 12) := box12269_14_gram24_run0Rows.map Grid.ofRows
private theorem box12269_14_gram24_run0_eq : (box12269_14_gram23_left.bind (run row12269Orientation.signs 4 0x8263638286526532)) = box12269_14_gram24_run0 := by decide +kernel

private theorem box12269_14_gram24_run : box12269_14_gram23_left.bind (run row12269Orientation.signs 4 0x8263638286526532) = box12269_14_gram24_run0 :=
  box12269_14_gram24_run0_eq

def box12269_14_gram24 : Tree 12 := .close 4 0x8263638286526532
private theorem box12269_14_gram24_checked : box12269_14_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram24_run (by decide +kernel)

private def box12269_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram23_right.bind (run row12269Orientation.signs 2 0x61322130))).map Grid.toRows)
private def box12269_14_gram25_run0 : Option (Grid 12) := box12269_14_gram25_run0Rows.map Grid.ofRows
private theorem box12269_14_gram25_run0_eq : (box12269_14_gram23_right.bind (run row12269Orientation.signs 2 0x61322130)) = box12269_14_gram25_run0 := by decide +kernel

private theorem box12269_14_gram25_run : box12269_14_gram23_right.bind (run row12269Orientation.signs 2 0x61322130) = box12269_14_gram25_run0 :=
  box12269_14_gram25_run0_eq

private def box12269_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram25_run0 0 0 2 8 (-60606597546664) false).map Grid.toRows)
private def box12269_14_gram25_left : Option (Grid 12) := box12269_14_gram25_leftRows.map Grid.ofRows
private theorem box12269_14_gram25_left_eq : splitChild? row12269Orientation.signs box12269_14_gram25_run0 0 0 2 8 (-60606597546664) false = box12269_14_gram25_left := by decide +kernel

private def box12269_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram25_run0 0 0 2 8 (-60606597546664) true).map Grid.toRows)
private def box12269_14_gram25_right : Option (Grid 12) := box12269_14_gram25_rightRows.map Grid.ofRows
private theorem box12269_14_gram25_right_eq : splitChild? row12269Orientation.signs box12269_14_gram25_run0 0 0 2 8 (-60606597546664) true = box12269_14_gram25_right := by decide +kernel

private def box12269_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram25_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_14_gram26_run0 : Option (Grid 12) := box12269_14_gram26_run0Rows.map Grid.ofRows
private theorem box12269_14_gram26_run0_eq : (box12269_14_gram25_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_14_gram26_run0 := by decide +kernel

private theorem box12269_14_gram26_run : box12269_14_gram25_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_14_gram26_run0 :=
  box12269_14_gram26_run0_eq

private def box12269_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram26_run0 0 0 3 6 (51347244694184) false).map Grid.toRows)
private def box12269_14_gram26_left : Option (Grid 12) := box12269_14_gram26_leftRows.map Grid.ofRows
private theorem box12269_14_gram26_left_eq : splitChild? row12269Orientation.signs box12269_14_gram26_run0 0 0 3 6 (51347244694184) false = box12269_14_gram26_left := by decide +kernel

private def box12269_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram26_run0 0 0 3 6 (51347244694184) true).map Grid.toRows)
private def box12269_14_gram26_right : Option (Grid 12) := box12269_14_gram26_rightRows.map Grid.ofRows
private theorem box12269_14_gram26_right_eq : splitChild? row12269Orientation.signs box12269_14_gram26_run0 0 0 3 6 (51347244694184) true = box12269_14_gram26_right := by decide +kernel

private def box12269_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram26_left.bind (run row12269Orientation.signs 3 0x506365326032))).map Grid.toRows)
private def box12269_14_gram27_run0 : Option (Grid 12) := box12269_14_gram27_run0Rows.map Grid.ofRows
private theorem box12269_14_gram27_run0_eq : (box12269_14_gram26_left.bind (run row12269Orientation.signs 3 0x506365326032)) = box12269_14_gram27_run0 := by decide +kernel

private theorem box12269_14_gram27_run : box12269_14_gram26_left.bind (run row12269Orientation.signs 3 0x506365326032) = box12269_14_gram27_run0 :=
  box12269_14_gram27_run0_eq

private def box12269_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram27_run0 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box12269_14_gram27_left : Option (Grid 12) := box12269_14_gram27_leftRows.map Grid.ofRows
private theorem box12269_14_gram27_left_eq : splitChild? row12269Orientation.signs box12269_14_gram27_run0 0 0 2 3 (76520715428693) false = box12269_14_gram27_left := by decide +kernel

private def box12269_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram27_run0 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box12269_14_gram27_right : Option (Grid 12) := box12269_14_gram27_rightRows.map Grid.ofRows
private theorem box12269_14_gram27_right_eq : splitChild? row12269Orientation.signs box12269_14_gram27_run0 0 0 2 3 (76520715428693) true = box12269_14_gram27_right := by decide +kernel

private def box12269_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram27_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_14_gram28_run0 : Option (Grid 12) := box12269_14_gram28_run0Rows.map Grid.ofRows
private theorem box12269_14_gram28_run0_eq : (box12269_14_gram27_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_14_gram28_run0 := by decide +kernel

private theorem box12269_14_gram28_run : box12269_14_gram27_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_14_gram28_run0 :=
  box12269_14_gram28_run0_eq

def box12269_14_gram28 : Tree 12 := .close 3 0x865286326532
private theorem box12269_14_gram28_checked : box12269_14_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram28_run (by decide +kernel)

private def box12269_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram27_right.bind (run row12269Orientation.signs 10 0xa276a6719276726370638652b052613260322130))).map Grid.toRows)
private def box12269_14_gram29_run0 : Option (Grid 12) := box12269_14_gram29_run0Rows.map Grid.ofRows
private theorem box12269_14_gram29_run0_eq : (box12269_14_gram27_right.bind (run row12269Orientation.signs 10 0xa276a6719276726370638652b052613260322130)) = box12269_14_gram29_run0 := by decide +kernel

private theorem box12269_14_gram29_run : box12269_14_gram27_right.bind (run row12269Orientation.signs 10 0xa276a6719276726370638652b052613260322130) = box12269_14_gram29_run0 :=
  box12269_14_gram29_run0_eq

private def box12269_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram29_run0 0 0 2 8 (-76520715190641) false).map Grid.toRows)
private def box12269_14_gram29_left : Option (Grid 12) := box12269_14_gram29_leftRows.map Grid.ofRows
private theorem box12269_14_gram29_left_eq : splitChild? row12269Orientation.signs box12269_14_gram29_run0 0 0 2 8 (-76520715190641) false = box12269_14_gram29_left := by decide +kernel

private def box12269_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram29_run0 0 0 2 8 (-76520715190641) true).map Grid.toRows)
private def box12269_14_gram29_right : Option (Grid 12) := box12269_14_gram29_rightRows.map Grid.ofRows
private theorem box12269_14_gram29_right_eq : splitChild? row12269Orientation.signs box12269_14_gram29_run0 0 0 2 8 (-76520715190641) true = box12269_14_gram29_right := by decide +kernel

private def box12269_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram29_left.bind (run row12269Orientation.signs 32 0x61bab6a7a1b6a176b1a46194a6b3a1b291b2b1326481b421a321a2b064b9b6a74296b3869286a276a076b6328632a671b72164b98163b653a0b2b382b1826182b6528652653281328130b320b120b2855382b0828032))).map Grid.toRows)
private def box12269_14_gram30_run0 : Option (Grid 12) := box12269_14_gram30_run0Rows.map Grid.ofRows
private theorem box12269_14_gram30_run0_eq : (box12269_14_gram29_left.bind (run row12269Orientation.signs 32 0x61bab6a7a1b6a176b1a46194a6b3a1b291b2b1326481b421a321a2b064b9b6a74296b3869286a276a076b6328632a671b72164b98163b653a0b2b382b1826182b6528652653281328130b320b120b2855382b0828032)) = box12269_14_gram30_run0 := by decide +kernel

private def box12269_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram30_run0.bind (run row12269Orientation.signs 11 0x61bab6a7a1b6a176b1a46194a6b3a1b291b2b1326481))).map Grid.toRows)
private def box12269_14_gram30_run32 : Option (Grid 12) := box12269_14_gram30_run32Rows.map Grid.ofRows
private theorem box12269_14_gram30_run32_eq : (box12269_14_gram30_run0.bind (run row12269Orientation.signs 11 0x61bab6a7a1b6a176b1a46194a6b3a1b291b2b1326481)) = box12269_14_gram30_run32 := by decide +kernel

private theorem box12269_14_gram30_run : box12269_14_gram29_left.bind (run row12269Orientation.signs 43 0x61bab6a7a1b6a176b1a46194a6b3a1b291b2b1326481b421a321a2b064b9b6a74296b3869286a276a076b6328632a671b72164b98163b653a0b2b382b1826182b6528652653281328130b320b120b2855382b0828032) = box12269_14_gram30_run32 :=
  run_from_eq row12269Orientation.signs 32 11 0x61bab6a7a1b6a176b1a46194a6b3a1b291b2b1326481b421a321a2b064b9b6a74296b3869286a276a076b6328632a671b72164b98163b653a0b2b382b1826182b6528652653281328130b320b120b2855382b0828032 box12269_14_gram30_run0_eq (box12269_14_gram30_run32_eq)

def box12269_14_gram30 : Tree 12 := .close 43 0x61bab6a7a1b6a176b1a46194a6b3a1b291b2b1326481b421a321a2b064b9b6a74296b3869286a276a076b6328632a671b72164b98163b653a0b2b382b1826182b6528652653281328130b320b120b2855382b0828032
private theorem box12269_14_gram30_checked : box12269_14_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram30_run (by decide +kernel)

private def box12269_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram29_right.bind (run row12269Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12269_14_gram31_run0 : Option (Grid 12) := box12269_14_gram31_run0Rows.map Grid.ofRows
private theorem box12269_14_gram31_run0_eq : (box12269_14_gram29_right.bind (run row12269Orientation.signs 2 0x86328620)) = box12269_14_gram31_run0 := by decide +kernel

private theorem box12269_14_gram31_run : box12269_14_gram29_right.bind (run row12269Orientation.signs 2 0x86328620) = box12269_14_gram31_run0 :=
  box12269_14_gram31_run0_eq

def box12269_14_gram31 : Tree 12 := .close 2 0x86328620
private theorem box12269_14_gram31_checked : box12269_14_gram31.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram31_run (by decide +kernel)

def box12269_14_gram29 : Tree 12 := .split 10 0xa276a6719276726370638652b052613260322130 2 8 (-76520715190641) box12269_14_gram30 box12269_14_gram31
private theorem box12269_14_gram29_checked : box12269_14_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram29_run box12269_14_gram29_left_eq box12269_14_gram29_right_eq box12269_14_gram30_checked box12269_14_gram31_checked

def box12269_14_gram27 : Tree 12 := .split 3 0x506365326032 2 3 (76520715428693) box12269_14_gram28 box12269_14_gram29
private theorem box12269_14_gram27_checked : box12269_14_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram27_run box12269_14_gram27_left_eq box12269_14_gram27_right_eq box12269_14_gram28_checked box12269_14_gram29_checked

private theorem box12269_14_gram32_run : box12269_14_gram26_right.bind (run row12269Orientation.signs 0 0x0) = box12269_14_gram26_right :=
  run_from_zero row12269Orientation.signs 0 box12269_14_gram26_right

private def box12269_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram26_right 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box12269_14_gram32_left : Option (Grid 12) := box12269_14_gram32_leftRows.map Grid.ofRows
private theorem box12269_14_gram32_left_eq : splitChild? row12269Orientation.signs box12269_14_gram26_right 0 0 2 3 (76520715428693) false = box12269_14_gram32_left := by decide +kernel

private def box12269_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram26_right 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box12269_14_gram32_right : Option (Grid 12) := box12269_14_gram32_rightRows.map Grid.ofRows
private theorem box12269_14_gram32_right_eq : splitChild? row12269Orientation.signs box12269_14_gram26_right 0 0 2 3 (76520715428693) true = box12269_14_gram32_right := by decide +kernel

private def box12269_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram32_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_14_gram33_run0 : Option (Grid 12) := box12269_14_gram33_run0Rows.map Grid.ofRows
private theorem box12269_14_gram33_run0_eq : (box12269_14_gram32_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_14_gram33_run0 := by decide +kernel

private theorem box12269_14_gram33_run : box12269_14_gram32_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_14_gram33_run0 :=
  box12269_14_gram33_run0_eq

def box12269_14_gram33 : Tree 12 := .close 3 0x865286326532
private theorem box12269_14_gram33_checked : box12269_14_gram33.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram33_run (by decide +kernel)

private def box12269_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram32_right.bind (run row12269Orientation.signs 32 0xa1b2b132a271a1b2b362b132a271b6a7a276a1b2b362a671a271b721b6a7a1b2b132a671a271a1b2b362b132b6a7a276b362a671b6a7a1b2a671a271a1b2a271b721a276b182b15271325132a6717263816351628652653261322130))).map Grid.toRows)
private def box12269_14_gram34_run0 : Option (Grid 12) := box12269_14_gram34_run0Rows.map Grid.ofRows
private theorem box12269_14_gram34_run0_eq : (box12269_14_gram32_right.bind (run row12269Orientation.signs 32 0xa1b2b132a271a1b2b362b132a271b6a7a276a1b2b362a671a271b721b6a7a1b2b132a671a271a1b2b362b132b6a7a276b362a671b6a7a1b2a671a271a1b2a271b721a276b182b15271325132a6717263816351628652653261322130)) = box12269_14_gram34_run0 := by decide +kernel

private def box12269_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram34_run0.bind (run row12269Orientation.signs 14 0xa1b2b132a271a1b2b362b132a271b6a7a276a1b2b362a671a271b721))).map Grid.toRows)
private def box12269_14_gram34_run32 : Option (Grid 12) := box12269_14_gram34_run32Rows.map Grid.ofRows
private theorem box12269_14_gram34_run32_eq : (box12269_14_gram34_run0.bind (run row12269Orientation.signs 14 0xa1b2b132a271a1b2b362b132a271b6a7a276a1b2b362a671a271b721)) = box12269_14_gram34_run32 := by decide +kernel

private theorem box12269_14_gram34_run : box12269_14_gram32_right.bind (run row12269Orientation.signs 46 0xa1b2b132a271a1b2b362b132a271b6a7a276a1b2b362a671a271b721b6a7a1b2b132a671a271a1b2b362b132b6a7a276b362a671b6a7a1b2a671a271a1b2a271b721a276b182b15271325132a6717263816351628652653261322130) = box12269_14_gram34_run32 :=
  run_from_eq row12269Orientation.signs 32 14 0xa1b2b132a271a1b2b362b132a271b6a7a276a1b2b362a671a271b721b6a7a1b2b132a671a271a1b2b362b132b6a7a276b362a671b6a7a1b2a671a271a1b2a271b721a276b182b15271325132a6717263816351628652653261322130 box12269_14_gram34_run0_eq (box12269_14_gram34_run32_eq)

private def box12269_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram34_run32 0 0 2 8 (-76520715190641) false).map Grid.toRows)
private def box12269_14_gram34_left : Option (Grid 12) := box12269_14_gram34_leftRows.map Grid.ofRows
private theorem box12269_14_gram34_left_eq : splitChild? row12269Orientation.signs box12269_14_gram34_run32 0 0 2 8 (-76520715190641) false = box12269_14_gram34_left := by decide +kernel

private def box12269_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram34_run32 0 0 2 8 (-76520715190641) true).map Grid.toRows)
private def box12269_14_gram34_right : Option (Grid 12) := box12269_14_gram34_rightRows.map Grid.ofRows
private theorem box12269_14_gram34_right_eq : splitChild? row12269Orientation.signs box12269_14_gram34_run32 0 0 2 8 (-76520715190641) true = box12269_14_gram34_right := by decide +kernel

private def box12269_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram34_left.bind (run row12269Orientation.signs 8 0xb382b362b6a7b385b2855382a671b721))).map Grid.toRows)
private def box12269_14_gram35_run0 : Option (Grid 12) := box12269_14_gram35_run0Rows.map Grid.ofRows
private theorem box12269_14_gram35_run0_eq : (box12269_14_gram34_left.bind (run row12269Orientation.signs 8 0xb382b362b6a7b385b2855382a671b721)) = box12269_14_gram35_run0 := by decide +kernel

private theorem box12269_14_gram35_run : box12269_14_gram34_left.bind (run row12269Orientation.signs 8 0xb382b362b6a7b385b2855382a671b721) = box12269_14_gram35_run0 :=
  box12269_14_gram35_run0_eq

def box12269_14_gram35 : Tree 12 := .close 8 0xb382b362b6a7b385b2855382a671b721
private theorem box12269_14_gram35_checked : box12269_14_gram35.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram35_run (by decide +kernel)

private def box12269_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram34_right.bind (run row12269Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12269_14_gram36_run0 : Option (Grid 12) := box12269_14_gram36_run0Rows.map Grid.ofRows
private theorem box12269_14_gram36_run0_eq : (box12269_14_gram34_right.bind (run row12269Orientation.signs 1 0x8632)) = box12269_14_gram36_run0 := by decide +kernel

private theorem box12269_14_gram36_run : box12269_14_gram34_right.bind (run row12269Orientation.signs 1 0x8632) = box12269_14_gram36_run0 :=
  box12269_14_gram36_run0_eq

def box12269_14_gram36 : Tree 12 := .close 1 0x8632
private theorem box12269_14_gram36_checked : box12269_14_gram36.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram36_run (by decide +kernel)

def box12269_14_gram34 : Tree 12 := .split 46 0xa1b2b132a271a1b2b362b132a271b6a7a276a1b2b362a671a271b721b6a7a1b2b132a671a271a1b2b362b132b6a7a276b362a671b6a7a1b2a671a271a1b2a271b721a276b182b15271325132a6717263816351628652653261322130 2 8 (-76520715190641) box12269_14_gram35 box12269_14_gram36
private theorem box12269_14_gram34_checked : box12269_14_gram34.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram34_run box12269_14_gram34_left_eq box12269_14_gram34_right_eq box12269_14_gram35_checked box12269_14_gram36_checked

def box12269_14_gram32 : Tree 12 := .split 0 0x0 2 3 (76520715428693) box12269_14_gram33 box12269_14_gram34
private theorem box12269_14_gram32_checked : box12269_14_gram32.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram32_run box12269_14_gram32_left_eq box12269_14_gram32_right_eq box12269_14_gram33_checked box12269_14_gram34_checked

def box12269_14_gram26 : Tree 12 := .split 1 0xb285 3 6 (51347244694184) box12269_14_gram27 box12269_14_gram32
private theorem box12269_14_gram26_checked : box12269_14_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram26_run box12269_14_gram26_left_eq box12269_14_gram26_right_eq box12269_14_gram27_checked box12269_14_gram32_checked

private def box12269_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram25_right.bind (run row12269Orientation.signs 5 0x86318621618386328132))).map Grid.toRows)
private def box12269_14_gram37_run0 : Option (Grid 12) := box12269_14_gram37_run0Rows.map Grid.ofRows
private theorem box12269_14_gram37_run0_eq : (box12269_14_gram25_right.bind (run row12269Orientation.signs 5 0x86318621618386328132)) = box12269_14_gram37_run0 := by decide +kernel

private theorem box12269_14_gram37_run : box12269_14_gram25_right.bind (run row12269Orientation.signs 5 0x86318621618386328132) = box12269_14_gram37_run0 :=
  box12269_14_gram37_run0_eq

def box12269_14_gram37 : Tree 12 := .close 5 0x86318621618386328132
private theorem box12269_14_gram37_checked : box12269_14_gram37.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram37_run (by decide +kernel)

def box12269_14_gram25 : Tree 12 := .split 2 0x61322130 2 8 (-60606597546664) box12269_14_gram26 box12269_14_gram37
private theorem box12269_14_gram25_checked : box12269_14_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram25_run box12269_14_gram25_left_eq box12269_14_gram25_right_eq box12269_14_gram26_checked box12269_14_gram37_checked

def box12269_14_gram23 : Tree 12 := .split 1 0x6173 2 3 (60606597705365) box12269_14_gram24 box12269_14_gram25
private theorem box12269_14_gram23_checked : box12269_14_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram23_run box12269_14_gram23_left_eq box12269_14_gram23_right_eq box12269_14_gram24_checked box12269_14_gram25_checked

private def box12269_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram22_right.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_14_gram38_run0 : Option (Grid 12) := box12269_14_gram38_run0Rows.map Grid.ofRows
private theorem box12269_14_gram38_run0_eq : (box12269_14_gram22_right.bind (run row12269Orientation.signs 1 0x6130)) = box12269_14_gram38_run0 := by decide +kernel

private theorem box12269_14_gram38_run : box12269_14_gram22_right.bind (run row12269Orientation.signs 1 0x6130) = box12269_14_gram38_run0 :=
  box12269_14_gram38_run0_eq

private def box12269_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram38_run0 0 0 2 3 (60606597705365) false).map Grid.toRows)
private def box12269_14_gram38_left : Option (Grid 12) := box12269_14_gram38_leftRows.map Grid.ofRows
private theorem box12269_14_gram38_left_eq : splitChild? row12269Orientation.signs box12269_14_gram38_run0 0 0 2 3 (60606597705365) false = box12269_14_gram38_left := by decide +kernel

private def box12269_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram38_run0 0 0 2 3 (60606597705365) true).map Grid.toRows)
private def box12269_14_gram38_right : Option (Grid 12) := box12269_14_gram38_rightRows.map Grid.ofRows
private theorem box12269_14_gram38_right_eq : splitChild? row12269Orientation.signs box12269_14_gram38_run0 0 0 2 3 (60606597705365) true = box12269_14_gram38_right := by decide +kernel

private def box12269_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram38_left.bind (run row12269Orientation.signs 3 0x726360322130))).map Grid.toRows)
private def box12269_14_gram39_run0 : Option (Grid 12) := box12269_14_gram39_run0Rows.map Grid.ofRows
private theorem box12269_14_gram39_run0_eq : (box12269_14_gram38_left.bind (run row12269Orientation.signs 3 0x726360322130)) = box12269_14_gram39_run0 := by decide +kernel

private theorem box12269_14_gram39_run : box12269_14_gram38_left.bind (run row12269Orientation.signs 3 0x726360322130) = box12269_14_gram39_run0 :=
  box12269_14_gram39_run0_eq

private def box12269_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram39_run0 0 0 2 8 (-60606597546664) false).map Grid.toRows)
private def box12269_14_gram39_left : Option (Grid 12) := box12269_14_gram39_leftRows.map Grid.ofRows
private theorem box12269_14_gram39_left_eq : splitChild? row12269Orientation.signs box12269_14_gram39_run0 0 0 2 8 (-60606597546664) false = box12269_14_gram39_left := by decide +kernel

private def box12269_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram39_run0 0 0 2 8 (-60606597546664) true).map Grid.toRows)
private def box12269_14_gram39_right : Option (Grid 12) := box12269_14_gram39_rightRows.map Grid.ofRows
private theorem box12269_14_gram39_right_eq : splitChild? row12269Orientation.signs box12269_14_gram39_run0 0 0 2 8 (-60606597546664) true = box12269_14_gram39_right := by decide +kernel

private def box12269_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram39_left.bind (run row12269Orientation.signs 7 0x32b6b683b382b652b28565828632))).map Grid.toRows)
private def box12269_14_gram40_run0 : Option (Grid 12) := box12269_14_gram40_run0Rows.map Grid.ofRows
private theorem box12269_14_gram40_run0_eq : (box12269_14_gram39_left.bind (run row12269Orientation.signs 7 0x32b6b683b382b652b28565828632)) = box12269_14_gram40_run0 := by decide +kernel

private theorem box12269_14_gram40_run : box12269_14_gram39_left.bind (run row12269Orientation.signs 7 0x32b6b683b382b652b28565828632) = box12269_14_gram40_run0 :=
  box12269_14_gram40_run0_eq

def box12269_14_gram40 : Tree 12 := .close 7 0x32b6b683b382b652b28565828632
private theorem box12269_14_gram40_checked : box12269_14_gram40.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram40_run (by decide +kernel)

private def box12269_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram39_right.bind (run row12269Orientation.signs 5 0x31202183817287628620))).map Grid.toRows)
private def box12269_14_gram41_run0 : Option (Grid 12) := box12269_14_gram41_run0Rows.map Grid.ofRows
private theorem box12269_14_gram41_run0_eq : (box12269_14_gram39_right.bind (run row12269Orientation.signs 5 0x31202183817287628620)) = box12269_14_gram41_run0 := by decide +kernel

private theorem box12269_14_gram41_run : box12269_14_gram39_right.bind (run row12269Orientation.signs 5 0x31202183817287628620) = box12269_14_gram41_run0 :=
  box12269_14_gram41_run0_eq

def box12269_14_gram41 : Tree 12 := .close 5 0x31202183817287628620
private theorem box12269_14_gram41_checked : box12269_14_gram41.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram41_run (by decide +kernel)

def box12269_14_gram39 : Tree 12 := .split 3 0x726360322130 2 8 (-60606597546664) box12269_14_gram40 box12269_14_gram41
private theorem box12269_14_gram39_checked : box12269_14_gram39.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram39_run box12269_14_gram39_left_eq box12269_14_gram39_right_eq box12269_14_gram40_checked box12269_14_gram41_checked

private def box12269_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram38_right.bind (run row12269Orientation.signs 3 0x613260322130))).map Grid.toRows)
private def box12269_14_gram42_run0 : Option (Grid 12) := box12269_14_gram42_run0Rows.map Grid.ofRows
private theorem box12269_14_gram42_run0_eq : (box12269_14_gram38_right.bind (run row12269Orientation.signs 3 0x613260322130)) = box12269_14_gram42_run0 := by decide +kernel

private theorem box12269_14_gram42_run : box12269_14_gram38_right.bind (run row12269Orientation.signs 3 0x613260322130) = box12269_14_gram42_run0 :=
  box12269_14_gram42_run0_eq

private def box12269_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram42_run0 0 0 2 8 (-60606597546664) false).map Grid.toRows)
private def box12269_14_gram42_left : Option (Grid 12) := box12269_14_gram42_leftRows.map Grid.ofRows
private theorem box12269_14_gram42_left_eq : splitChild? row12269Orientation.signs box12269_14_gram42_run0 0 0 2 8 (-60606597546664) false = box12269_14_gram42_left := by decide +kernel

private def box12269_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram42_run0 0 0 2 8 (-60606597546664) true).map Grid.toRows)
private def box12269_14_gram42_right : Option (Grid 12) := box12269_14_gram42_rightRows.map Grid.ofRows
private theorem box12269_14_gram42_right_eq : splitChild? row12269Orientation.signs box12269_14_gram42_run0 0 0 2 8 (-60606597546664) true = box12269_14_gram42_right := by decide +kernel

private def box12269_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram42_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_14_gram43_run0 : Option (Grid 12) := box12269_14_gram43_run0Rows.map Grid.ofRows
private theorem box12269_14_gram43_run0_eq : (box12269_14_gram42_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_14_gram43_run0 := by decide +kernel

private theorem box12269_14_gram43_run : box12269_14_gram42_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_14_gram43_run0 :=
  box12269_14_gram43_run0_eq

private def box12269_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram43_run0 0 0 3 6 (96485009565133) false).map Grid.toRows)
private def box12269_14_gram43_left : Option (Grid 12) := box12269_14_gram43_leftRows.map Grid.ofRows
private theorem box12269_14_gram43_left_eq : splitChild? row12269Orientation.signs box12269_14_gram43_run0 0 0 3 6 (96485009565133) false = box12269_14_gram43_left := by decide +kernel

private def box12269_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram43_run0 0 0 3 6 (96485009565133) true).map Grid.toRows)
private def box12269_14_gram43_right : Option (Grid 12) := box12269_14_gram43_rightRows.map Grid.ofRows
private theorem box12269_14_gram43_right_eq : splitChild? row12269Orientation.signs box12269_14_gram43_run0 0 0 3 6 (96485009565133) true = box12269_14_gram43_right := by decide +kernel

private theorem box12269_14_gram44_run : box12269_14_gram43_left.bind (run row12269Orientation.signs 0 0x0) = box12269_14_gram43_left :=
  run_from_zero row12269Orientation.signs 0 box12269_14_gram43_left

private def box12269_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram43_left 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box12269_14_gram44_left : Option (Grid 12) := box12269_14_gram44_leftRows.map Grid.ofRows
private theorem box12269_14_gram44_left_eq : splitChild? row12269Orientation.signs box12269_14_gram43_left 0 0 2 3 (76520715428693) false = box12269_14_gram44_left := by decide +kernel

private def box12269_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram43_left 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box12269_14_gram44_right : Option (Grid 12) := box12269_14_gram44_rightRows.map Grid.ofRows
private theorem box12269_14_gram44_right_eq : splitChild? row12269Orientation.signs box12269_14_gram43_left 0 0 2 3 (76520715428693) true = box12269_14_gram44_right := by decide +kernel

private def box12269_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram44_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_14_gram45_run0 : Option (Grid 12) := box12269_14_gram45_run0Rows.map Grid.ofRows
private theorem box12269_14_gram45_run0_eq : (box12269_14_gram44_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_14_gram45_run0 := by decide +kernel

private theorem box12269_14_gram45_run : box12269_14_gram44_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_14_gram45_run0 :=
  box12269_14_gram45_run0_eq

def box12269_14_gram45 : Tree 12 := .close 3 0x865286326532
private theorem box12269_14_gram45_checked : box12269_14_gram45.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram45_run (by decide +kernel)

private def box12269_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram44_right.bind (run row12269Orientation.signs 7 0x2183816286526532658286322130))).map Grid.toRows)
private def box12269_14_gram46_run0 : Option (Grid 12) := box12269_14_gram46_run0Rows.map Grid.ofRows
private theorem box12269_14_gram46_run0_eq : (box12269_14_gram44_right.bind (run row12269Orientation.signs 7 0x2183816286526532658286322130)) = box12269_14_gram46_run0 := by decide +kernel

private theorem box12269_14_gram46_run : box12269_14_gram44_right.bind (run row12269Orientation.signs 7 0x2183816286526532658286322130) = box12269_14_gram46_run0 :=
  box12269_14_gram46_run0_eq

def box12269_14_gram46 : Tree 12 := .close 7 0x2183816286526532658286322130
private theorem box12269_14_gram46_checked : box12269_14_gram46.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram46_run (by decide +kernel)

def box12269_14_gram44 : Tree 12 := .split 0 0x0 2 3 (76520715428693) box12269_14_gram45 box12269_14_gram46
private theorem box12269_14_gram44_checked : box12269_14_gram44.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram44_run box12269_14_gram44_left_eq box12269_14_gram44_right_eq box12269_14_gram45_checked box12269_14_gram46_checked

private def box12269_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram43_right.bind (run row12269Orientation.signs 19 0x31828132813032b8b386b68580628652653265b2b632b682b652658286738721726381636032))).map Grid.toRows)
private def box12269_14_gram47_run0 : Option (Grid 12) := box12269_14_gram47_run0Rows.map Grid.ofRows
private theorem box12269_14_gram47_run0_eq : (box12269_14_gram43_right.bind (run row12269Orientation.signs 19 0x31828132813032b8b386b68580628652653265b2b632b682b652658286738721726381636032)) = box12269_14_gram47_run0 := by decide +kernel

private theorem box12269_14_gram47_run : box12269_14_gram43_right.bind (run row12269Orientation.signs 19 0x31828132813032b8b386b68580628652653265b2b632b682b652658286738721726381636032) = box12269_14_gram47_run0 :=
  box12269_14_gram47_run0_eq

def box12269_14_gram47 : Tree 12 := .close 19 0x31828132813032b8b386b68580628652653265b2b632b682b652658286738721726381636032
private theorem box12269_14_gram47_checked : box12269_14_gram47.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram47_run (by decide +kernel)

def box12269_14_gram43 : Tree 12 := .split 1 0xb285 3 6 (96485009565133) box12269_14_gram44 box12269_14_gram47
private theorem box12269_14_gram43_checked : box12269_14_gram43.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram43_run box12269_14_gram43_left_eq box12269_14_gram43_right_eq box12269_14_gram44_checked box12269_14_gram47_checked

private def box12269_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram42_right.bind (run row12269Orientation.signs 6 0x108381636182806286328132))).map Grid.toRows)
private def box12269_14_gram48_run0 : Option (Grid 12) := box12269_14_gram48_run0Rows.map Grid.ofRows
private theorem box12269_14_gram48_run0_eq : (box12269_14_gram42_right.bind (run row12269Orientation.signs 6 0x108381636182806286328132)) = box12269_14_gram48_run0 := by decide +kernel

private theorem box12269_14_gram48_run : box12269_14_gram42_right.bind (run row12269Orientation.signs 6 0x108381636182806286328132) = box12269_14_gram48_run0 :=
  box12269_14_gram48_run0_eq

def box12269_14_gram48 : Tree 12 := .close 6 0x108381636182806286328132
private theorem box12269_14_gram48_checked : box12269_14_gram48.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram48_run (by decide +kernel)

def box12269_14_gram42 : Tree 12 := .split 3 0x613260322130 2 8 (-60606597546664) box12269_14_gram43 box12269_14_gram48
private theorem box12269_14_gram42_checked : box12269_14_gram42.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram42_run box12269_14_gram42_left_eq box12269_14_gram42_right_eq box12269_14_gram43_checked box12269_14_gram48_checked

def box12269_14_gram38 : Tree 12 := .split 1 0x6130 2 3 (60606597705365) box12269_14_gram39 box12269_14_gram42
private theorem box12269_14_gram38_checked : box12269_14_gram38.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram38_run box12269_14_gram38_left_eq box12269_14_gram38_right_eq box12269_14_gram39_checked box12269_14_gram42_checked

def box12269_14_gram22 : Tree 12 := .split 0 0x0 3 6 (73916127129659) box12269_14_gram23 box12269_14_gram38
private theorem box12269_14_gram22_checked : box12269_14_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram22_run box12269_14_gram22_left_eq box12269_14_gram22_right_eq box12269_14_gram23_checked box12269_14_gram38_checked

def box12269_14_gram2 : Tree 12 := .split 0 0x0 2 8 (-92434832834618) box12269_14_gram3 box12269_14_gram22
theorem box12269_14_gram2_checked : box12269_14_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram2_run box12269_14_gram2_left_eq box12269_14_gram2_right_eq box12269_14_gram3_checked box12269_14_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
