module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12269_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12269_6_start : Option (Grid 12) := box12269_6_startRows.map Grid.ofRows
private theorem box12269_6_start_eq : (some (angleStart row12269Pattern row12269Cuts (206004498580110, 206373934487043))) = box12269_6_start := by decide +kernel

private def box12269_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_start.bind (run row12269Orientation.signs 2 0x40313210))).map Grid.toRows)
private def box12269_6_gram0_run0 : Option (Grid 12) := box12269_6_gram0_run0Rows.map Grid.ofRows
private theorem box12269_6_gram0_run0_eq : (box12269_6_start.bind (run row12269Orientation.signs 2 0x40313210)) = box12269_6_gram0_run0 := by decide +kernel

private theorem box12269_6_gram0_run : box12269_6_start.bind (run row12269Orientation.signs 2 0x40313210) = box12269_6_gram0_run0 :=
  box12269_6_gram0_run0_eq

private def box12269_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram0_run0 0 0 3 6 (113219021286510) false).map Grid.toRows)
private def box12269_6_gram0_left : Option (Grid 12) := box12269_6_gram0_leftRows.map Grid.ofRows
private theorem box12269_6_gram0_left_eq : splitChild? row12269Orientation.signs box12269_6_gram0_run0 0 0 3 6 (113219021286510) false = box12269_6_gram0_left := by decide +kernel

private def box12269_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram0_run0 0 0 3 6 (113219021286510) true).map Grid.toRows)
private def box12269_6_gram0_right : Option (Grid 12) := box12269_6_gram0_rightRows.map Grid.ofRows
private theorem box12269_6_gram0_right_eq : splitChild? row12269Orientation.signs box12269_6_gram0_run0 0 0 3 6 (113219021286510) true = box12269_6_gram0_right := by decide +kernel

private theorem box12269_6_gram1_run : box12269_6_gram0_left.bind (run row12269Orientation.signs 0 0x0) = box12269_6_gram0_left :=
  run_from_zero row12269Orientation.signs 0 box12269_6_gram0_left

private def box12269_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram0_left 0 0 2 8 (-85889272239705) false).map Grid.toRows)
private def box12269_6_gram1_left : Option (Grid 12) := box12269_6_gram1_leftRows.map Grid.ofRows
private theorem box12269_6_gram1_left_eq : splitChild? row12269Orientation.signs box12269_6_gram0_left 0 0 2 8 (-85889272239705) false = box12269_6_gram1_left := by decide +kernel

private def box12269_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram0_left 0 0 2 8 (-85889272239705) true).map Grid.toRows)
private def box12269_6_gram1_right : Option (Grid 12) := box12269_6_gram1_rightRows.map Grid.ofRows
private theorem box12269_6_gram1_right_eq : splitChild? row12269Orientation.signs box12269_6_gram0_left 0 0 2 8 (-85889272239705) true = box12269_6_gram1_right := by decide +kernel

private def box12269_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram1_left.bind (run row12269Orientation.signs 12 0xb285b65232b882b5b28582b5b285658282b5b28582b5b285))).map Grid.toRows)
private def box12269_6_gram2_run0 : Option (Grid 12) := box12269_6_gram2_run0Rows.map Grid.ofRows
private theorem box12269_6_gram2_run0_eq : (box12269_6_gram1_left.bind (run row12269Orientation.signs 12 0xb285b65232b882b5b28582b5b285658282b5b28582b5b285)) = box12269_6_gram2_run0 := by decide +kernel

private theorem box12269_6_gram2_run : box12269_6_gram1_left.bind (run row12269Orientation.signs 12 0xb285b65232b882b5b28582b5b285658282b5b28582b5b285) = box12269_6_gram2_run0 :=
  box12269_6_gram2_run0_eq

private def box12269_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram2_run0 0 0 2 3 (80131995089992) false).map Grid.toRows)
private def box12269_6_gram2_left : Option (Grid 12) := box12269_6_gram2_leftRows.map Grid.ofRows
private theorem box12269_6_gram2_left_eq : splitChild? row12269Orientation.signs box12269_6_gram2_run0 0 0 2 3 (80131995089992) false = box12269_6_gram2_left := by decide +kernel

private def box12269_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram2_run0 0 0 2 3 (80131995089992) true).map Grid.toRows)
private def box12269_6_gram2_right : Option (Grid 12) := box12269_6_gram2_rightRows.map Grid.ofRows
private theorem box12269_6_gram2_right_eq : splitChild? row12269Orientation.signs box12269_6_gram2_run0 0 0 2 3 (80131995089992) true = box12269_6_gram2_right := by decide +kernel

private def box12269_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram2_left.bind (run row12269Orientation.signs 6 0xb183b386b632b083b3822130))).map Grid.toRows)
private def box12269_6_gram3_run0 : Option (Grid 12) := box12269_6_gram3_run0Rows.map Grid.ofRows
private theorem box12269_6_gram3_run0_eq : (box12269_6_gram2_left.bind (run row12269Orientation.signs 6 0xb183b386b632b083b3822130)) = box12269_6_gram3_run0 := by decide +kernel

private theorem box12269_6_gram3_run : box12269_6_gram2_left.bind (run row12269Orientation.signs 6 0xb183b386b632b083b3822130) = box12269_6_gram3_run0 :=
  box12269_6_gram3_run0_eq

private def box12269_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram3_run0 0 0 3 6 (66641564686244) false).map Grid.toRows)
private def box12269_6_gram3_left : Option (Grid 12) := box12269_6_gram3_leftRows.map Grid.ofRows
private theorem box12269_6_gram3_left_eq : splitChild? row12269Orientation.signs box12269_6_gram3_run0 0 0 3 6 (66641564686244) false = box12269_6_gram3_left := by decide +kernel

private def box12269_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram3_run0 0 0 3 6 (66641564686244) true).map Grid.toRows)
private def box12269_6_gram3_right : Option (Grid 12) := box12269_6_gram3_rightRows.map Grid.ofRows
private theorem box12269_6_gram3_right_eq : splitChild? row12269Orientation.signs box12269_6_gram3_run0 0 0 3 6 (66641564686244) true = box12269_6_gram3_right := by decide +kernel

private def box12269_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram3_left.bind (run row12269Orientation.signs 6 0x6130603286b281b2b632b132))).map Grid.toRows)
private def box12269_6_gram4_run0 : Option (Grid 12) := box12269_6_gram4_run0Rows.map Grid.ofRows
private theorem box12269_6_gram4_run0_eq : (box12269_6_gram3_left.bind (run row12269Orientation.signs 6 0x6130603286b281b2b632b132)) = box12269_6_gram4_run0 := by decide +kernel

private theorem box12269_6_gram4_run : box12269_6_gram3_left.bind (run row12269Orientation.signs 6 0x6130603286b281b2b632b132) = box12269_6_gram4_run0 :=
  box12269_6_gram4_run0_eq

private def box12269_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram4_run0 0 0 2 3 (50100035786542) false).map Grid.toRows)
private def box12269_6_gram4_left : Option (Grid 12) := box12269_6_gram4_leftRows.map Grid.ofRows
private theorem box12269_6_gram4_left_eq : splitChild? row12269Orientation.signs box12269_6_gram4_run0 0 0 2 3 (50100035786542) false = box12269_6_gram4_left := by decide +kernel

private def box12269_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram4_run0 0 0 2 3 (50100035786542) true).map Grid.toRows)
private def box12269_6_gram4_right : Option (Grid 12) := box12269_6_gram4_rightRows.map Grid.ofRows
private theorem box12269_6_gram4_right_eq : splitChild? row12269Orientation.signs box12269_6_gram4_run0 0 0 2 3 (50100035786542) true = box12269_6_gram4_right := by decide +kernel

private def box12269_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram4_left.bind (run row12269Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12269_6_gram5_run0 : Option (Grid 12) := box12269_6_gram5_run0Rows.map Grid.ofRows
private theorem box12269_6_gram5_run0_eq : (box12269_6_gram4_left.bind (run row12269Orientation.signs 1 0x8632)) = box12269_6_gram5_run0 := by decide +kernel

private theorem box12269_6_gram5_run : box12269_6_gram4_left.bind (run row12269Orientation.signs 1 0x8632) = box12269_6_gram5_run0 :=
  box12269_6_gram5_run0_eq

def box12269_6_gram5 : Tree 12 := .close 1 0x8632
private theorem box12269_6_gram5_checked : box12269_6_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box12269_6_gram5_run (by decide +kernel)

private def box12269_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram4_right.bind (run row12269Orientation.signs 25 0xa3b2b382b362a2b0a3b7b6a7a276a0767263b0826082b7326032a6717296b386928680637063638261826082863281322130))).map Grid.toRows)
private def box12269_6_gram6_run0 : Option (Grid 12) := box12269_6_gram6_run0Rows.map Grid.ofRows
private theorem box12269_6_gram6_run0_eq : (box12269_6_gram4_right.bind (run row12269Orientation.signs 25 0xa3b2b382b362a2b0a3b7b6a7a276a0767263b0826082b7326032a6717296b386928680637063638261826082863281322130)) = box12269_6_gram6_run0 := by decide +kernel

private theorem box12269_6_gram6_run : box12269_6_gram4_right.bind (run row12269Orientation.signs 25 0xa3b2b382b362a2b0a3b7b6a7a276a0767263b0826082b7326032a6717296b386928680637063638261826082863281322130) = box12269_6_gram6_run0 :=
  box12269_6_gram6_run0_eq

def box12269_6_gram6 : Tree 12 := .close 25 0xa3b2b382b362a2b0a3b7b6a7a276a0767263b0826082b7326032a6717296b386928680637063638261826082863281322130
private theorem box12269_6_gram6_checked : box12269_6_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram6_run (by decide +kernel)

def box12269_6_gram4 : Tree 12 := .split 6 0x6130603286b281b2b632b132 2 3 (50100035786542) box12269_6_gram5 box12269_6_gram6
private theorem box12269_6_gram4_checked : box12269_6_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram4_run box12269_6_gram4_left_eq box12269_6_gram4_right_eq box12269_6_gram5_checked box12269_6_gram6_checked

private def box12269_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram3_right.bind (run row12269Orientation.signs 7 0x863263b832b8b38686b2b6328632))).map Grid.toRows)
private def box12269_6_gram7_run0 : Option (Grid 12) := box12269_6_gram7_run0Rows.map Grid.ofRows
private theorem box12269_6_gram7_run0_eq : (box12269_6_gram3_right.bind (run row12269Orientation.signs 7 0x863263b832b8b38686b2b6328632)) = box12269_6_gram7_run0 := by decide +kernel

private theorem box12269_6_gram7_run : box12269_6_gram3_right.bind (run row12269Orientation.signs 7 0x863263b832b8b38686b2b6328632) = box12269_6_gram7_run0 :=
  box12269_6_gram7_run0_eq

def box12269_6_gram7 : Tree 12 := .close 7 0x863263b832b8b38686b2b6328632
private theorem box12269_6_gram7_checked : box12269_6_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram7_run (by decide +kernel)

def box12269_6_gram3 : Tree 12 := .split 6 0xb183b386b632b083b3822130 3 6 (66641564686244) box12269_6_gram4 box12269_6_gram7
private theorem box12269_6_gram3_checked : box12269_6_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram3_run box12269_6_gram3_left_eq box12269_6_gram3_right_eq box12269_6_gram4_checked box12269_6_gram7_checked

private def box12269_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram2_right.bind (run row12269Orientation.signs 26 0xb65272b142103210a19491b2b182653281322130b1203210b082b02121303210b182b132613021303210b183b382813260322130))).map Grid.toRows)
private def box12269_6_gram8_run0 : Option (Grid 12) := box12269_6_gram8_run0Rows.map Grid.ofRows
private theorem box12269_6_gram8_run0_eq : (box12269_6_gram2_right.bind (run row12269Orientation.signs 26 0xb65272b142103210a19491b2b182653281322130b1203210b082b02121303210b182b132613021303210b183b382813260322130)) = box12269_6_gram8_run0 := by decide +kernel

private theorem box12269_6_gram8_run : box12269_6_gram2_right.bind (run row12269Orientation.signs 26 0xb65272b142103210a19491b2b182653281322130b1203210b082b02121303210b182b132613021303210b183b382813260322130) = box12269_6_gram8_run0 :=
  box12269_6_gram8_run0_eq

private def box12269_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram8_run0 0 0 3 6 (66641564686244) false).map Grid.toRows)
private def box12269_6_gram8_left : Option (Grid 12) := box12269_6_gram8_leftRows.map Grid.ofRows
private theorem box12269_6_gram8_left_eq : splitChild? row12269Orientation.signs box12269_6_gram8_run0 0 0 3 6 (66641564686244) false = box12269_6_gram8_left := by decide +kernel

private def box12269_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram8_run0 0 0 3 6 (66641564686244) true).map Grid.toRows)
private def box12269_6_gram8_right : Option (Grid 12) := box12269_6_gram8_rightRows.map Grid.ofRows
private theorem box12269_6_gram8_right_eq : splitChild? row12269Orientation.signs box12269_6_gram8_run0 0 0 3 6 (66641564686244) true = box12269_6_gram8_right := by decide +kernel

private def box12269_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram8_left.bind (run row12269Orientation.signs 4 0xb6a7a671b7216132))).map Grid.toRows)
private def box12269_6_gram9_run0 : Option (Grid 12) := box12269_6_gram9_run0Rows.map Grid.ofRows
private theorem box12269_6_gram9_run0_eq : (box12269_6_gram8_left.bind (run row12269Orientation.signs 4 0xb6a7a671b7216132)) = box12269_6_gram9_run0 := by decide +kernel

private theorem box12269_6_gram9_run : box12269_6_gram8_left.bind (run row12269Orientation.signs 4 0xb6a7a671b7216132) = box12269_6_gram9_run0 :=
  box12269_6_gram9_run0_eq

private def box12269_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram9_run0 0 0 3 6 (43352836386111) false).map Grid.toRows)
private def box12269_6_gram9_left : Option (Grid 12) := box12269_6_gram9_leftRows.map Grid.ofRows
private theorem box12269_6_gram9_left_eq : splitChild? row12269Orientation.signs box12269_6_gram9_run0 0 0 3 6 (43352836386111) false = box12269_6_gram9_left := by decide +kernel

private def box12269_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram9_run0 0 0 3 6 (43352836386111) true).map Grid.toRows)
private def box12269_6_gram9_right : Option (Grid 12) := box12269_6_gram9_rightRows.map Grid.ofRows
private theorem box12269_6_gram9_right_eq : splitChild? row12269Orientation.signs box12269_6_gram9_run0 0 0 3 6 (43352836386111) true = box12269_6_gram9_right := by decide +kernel

private def box12269_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram9_left.bind (run row12269Orientation.signs 32 0x91a4a1b291b2b192b98292b192b6a27691b2b982b13292b1b6a792b6b762b362b132a671b6a7a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a1b2b762b362b6a7a276a671b721927672636132))).map Grid.toRows)
private def box12269_6_gram10_run0 : Option (Grid 12) := box12269_6_gram10_run0Rows.map Grid.ofRows
private theorem box12269_6_gram10_run0_eq : (box12269_6_gram9_left.bind (run row12269Orientation.signs 32 0x91a4a1b291b2b192b98292b192b6a27691b2b982b13292b1b6a792b6b762b362b132a671b6a7a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a1b2b762b362b6a7a276a671b721927672636132)) = box12269_6_gram10_run0 := by decide +kernel

private def box12269_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram10_run0.bind (run row12269Orientation.signs 17 0x91a4a1b291b2b192b98292b192b6a27691b2b982b13292b1b6a792b6b762b362b132))).map Grid.toRows)
private def box12269_6_gram10_run32 : Option (Grid 12) := box12269_6_gram10_run32Rows.map Grid.ofRows
private theorem box12269_6_gram10_run32_eq : (box12269_6_gram10_run0.bind (run row12269Orientation.signs 17 0x91a4a1b291b2b192b98292b192b6a27691b2b982b13292b1b6a792b6b762b362b132)) = box12269_6_gram10_run32 := by decide +kernel

private theorem box12269_6_gram10_run : box12269_6_gram9_left.bind (run row12269Orientation.signs 49 0x91a4a1b291b2b192b98292b192b6a27691b2b982b13292b1b6a792b6b762b362b132a671b6a7a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a1b2b762b362b6a7a276a671b721927672636132) = box12269_6_gram10_run32 :=
  run_from_eq row12269Orientation.signs 32 17 0x91a4a1b291b2b192b98292b192b6a27691b2b982b13292b1b6a792b6b762b362b132a671b6a7a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a1b2b762b362b6a7a276a671b721927672636132 box12269_6_gram10_run0_eq (box12269_6_gram10_run32_eq)

def box12269_6_gram10 : Tree 12 := .close 49 0x91a4a1b291b2b192b98292b192b6a27691b2b982b13292b1b6a792b6b762b362b132a671b6a7a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a1b2b762b362b6a7a276a671b721927672636132
private theorem box12269_6_gram10_checked : box12269_6_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box12269_6_gram10_run (by decide +kernel)

private def box12269_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram9_right.bind (run row12269Orientation.signs 32 0xb1a4b183816386b2a1b261b2b1a2b382b362a271b42142bab6a7a276a194a1b291b2b1a2a671a271b721a276a194a1b291b2b1327132a671a271a2767263b3626132))).map Grid.toRows)
private def box12269_6_gram11_run0 : Option (Grid 12) := box12269_6_gram11_run0Rows.map Grid.ofRows
private theorem box12269_6_gram11_run0_eq : (box12269_6_gram9_right.bind (run row12269Orientation.signs 32 0xb1a4b183816386b2a1b261b2b1a2b382b362a271b42142bab6a7a276a194a1b291b2b1a2a671a271b721a276a194a1b291b2b1327132a671a271a2767263b3626132)) = box12269_6_gram11_run0 := by decide +kernel

private def box12269_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram11_run0.bind (run row12269Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12269_6_gram11_run32 : Option (Grid 12) := box12269_6_gram11_run32Rows.map Grid.ofRows
private theorem box12269_6_gram11_run32_eq : (box12269_6_gram11_run0.bind (run row12269Orientation.signs 1 0xb1a4)) = box12269_6_gram11_run32 := by decide +kernel

private theorem box12269_6_gram11_run : box12269_6_gram9_right.bind (run row12269Orientation.signs 33 0xb1a4b183816386b2a1b261b2b1a2b382b362a271b42142bab6a7a276a194a1b291b2b1a2a671a271b721a276a194a1b291b2b1327132a671a271a2767263b3626132) = box12269_6_gram11_run32 :=
  run_from_eq row12269Orientation.signs 32 1 0xb1a4b183816386b2a1b261b2b1a2b382b362a271b42142bab6a7a276a194a1b291b2b1a2a671a271b721a276a194a1b291b2b1327132a671a271a2767263b3626132 box12269_6_gram11_run0_eq (box12269_6_gram11_run32_eq)

def box12269_6_gram11 : Tree 12 := .close 33 0xb1a4b183816386b2a1b261b2b1a2b382b362a271b42142bab6a7a276a194a1b291b2b1a2a671a271b721a276a194a1b291b2b1327132a671a271a2767263b3626132
private theorem box12269_6_gram11_checked : box12269_6_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram11_run (by decide +kernel)

def box12269_6_gram9 : Tree 12 := .split 4 0xb6a7a671b7216132 3 6 (43352836386111) box12269_6_gram10 box12269_6_gram11
private theorem box12269_6_gram9_checked : box12269_6_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram9_run box12269_6_gram9_left_eq box12269_6_gram9_right_eq box12269_6_gram10_checked box12269_6_gram11_checked

private def box12269_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram8_right.bind (run row12269Orientation.signs 13 0xb273b763726363b2b362b632b321b6a7b172a671b72172636132))).map Grid.toRows)
private def box12269_6_gram12_run0 : Option (Grid 12) := box12269_6_gram12_run0Rows.map Grid.ofRows
private theorem box12269_6_gram12_run0_eq : (box12269_6_gram8_right.bind (run row12269Orientation.signs 13 0xb273b763726363b2b362b632b321b6a7b172a671b72172636132)) = box12269_6_gram12_run0 := by decide +kernel

private theorem box12269_6_gram12_run : box12269_6_gram8_right.bind (run row12269Orientation.signs 13 0xb273b763726363b2b362b632b321b6a7b172a671b72172636132) = box12269_6_gram12_run0 :=
  box12269_6_gram12_run0_eq

def box12269_6_gram12 : Tree 12 := .close 13 0xb273b763726363b2b362b632b321b6a7b172a671b72172636132
private theorem box12269_6_gram12_checked : box12269_6_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram12_run (by decide +kernel)

def box12269_6_gram8 : Tree 12 := .split 26 0xb65272b142103210a19491b2b182653281322130b1203210b082b02121303210b182b132613021303210b183b382813260322130 3 6 (66641564686244) box12269_6_gram9 box12269_6_gram12
private theorem box12269_6_gram8_checked : box12269_6_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box12269_6_gram8_run box12269_6_gram8_left_eq box12269_6_gram8_right_eq box12269_6_gram9_checked box12269_6_gram12_checked

def box12269_6_gram2 : Tree 12 := .split 12 0xb285b65232b882b5b28582b5b285658282b5b28582b5b285 2 3 (80131995089992) box12269_6_gram3 box12269_6_gram8
private theorem box12269_6_gram2_checked : box12269_6_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram2_run box12269_6_gram2_left_eq box12269_6_gram2_right_eq box12269_6_gram3_checked box12269_6_gram8_checked

private def box12269_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram1_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_6_gram13_run0 : Option (Grid 12) := box12269_6_gram13_run0Rows.map Grid.ofRows
private theorem box12269_6_gram13_run0_eq : (box12269_6_gram1_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_6_gram13_run0 := by decide +kernel

private theorem box12269_6_gram13_run : box12269_6_gram1_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_6_gram13_run0 :=
  box12269_6_gram13_run0_eq

private def box12269_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram13_run0 0 0 2 3 (85889271598495) false).map Grid.toRows)
private def box12269_6_gram13_left : Option (Grid 12) := box12269_6_gram13_leftRows.map Grid.ofRows
private theorem box12269_6_gram13_left_eq : splitChild? row12269Orientation.signs box12269_6_gram13_run0 0 0 2 3 (85889271598495) false = box12269_6_gram13_left := by decide +kernel

private def box12269_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram13_run0 0 0 2 3 (85889271598495) true).map Grid.toRows)
private def box12269_6_gram13_right : Option (Grid 12) := box12269_6_gram13_rightRows.map Grid.ofRows
private theorem box12269_6_gram13_right_eq : splitChild? row12269Orientation.signs box12269_6_gram13_run0 0 0 2 3 (85889271598495) true = box12269_6_gram13_right := by decide +kernel

private theorem box12269_6_gram14_run : box12269_6_gram13_left.bind (run row12269Orientation.signs 0 0x0) = box12269_6_gram13_left :=
  run_from_zero row12269Orientation.signs 0 box12269_6_gram13_left

private def box12269_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram13_left 0 0 3 6 (66641564686244) false).map Grid.toRows)
private def box12269_6_gram14_left : Option (Grid 12) := box12269_6_gram14_leftRows.map Grid.ofRows
private theorem box12269_6_gram14_left_eq : splitChild? row12269Orientation.signs box12269_6_gram13_left 0 0 3 6 (66641564686244) false = box12269_6_gram14_left := by decide +kernel

private def box12269_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram13_left 0 0 3 6 (66641564686244) true).map Grid.toRows)
private def box12269_6_gram14_right : Option (Grid 12) := box12269_6_gram14_rightRows.map Grid.ofRows
private theorem box12269_6_gram14_right_eq : splitChild? row12269Orientation.signs box12269_6_gram13_left 0 0 3 6 (66641564686244) true = box12269_6_gram14_right := by decide +kernel

private def box12269_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram14_left.bind (run row12269Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12269_6_gram15_run0 : Option (Grid 12) := box12269_6_gram15_run0Rows.map Grid.ofRows
private theorem box12269_6_gram15_run0_eq : (box12269_6_gram14_left.bind (run row12269Orientation.signs 1 0x6173)) = box12269_6_gram15_run0 := by decide +kernel

private theorem box12269_6_gram15_run : box12269_6_gram14_left.bind (run row12269Orientation.signs 1 0x6173) = box12269_6_gram15_run0 :=
  box12269_6_gram15_run0_eq

private def box12269_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram15_run0 0 0 2 8 (-52976690162842) false).map Grid.toRows)
private def box12269_6_gram15_left : Option (Grid 12) := box12269_6_gram15_leftRows.map Grid.ofRows
private theorem box12269_6_gram15_left_eq : splitChild? row12269Orientation.signs box12269_6_gram15_run0 0 0 2 8 (-52976690162842) false = box12269_6_gram15_left := by decide +kernel

private def box12269_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram15_run0 0 0 2 8 (-52976690162842) true).map Grid.toRows)
private def box12269_6_gram15_right : Option (Grid 12) := box12269_6_gram15_rightRows.map Grid.ofRows
private theorem box12269_6_gram15_right_eq : splitChild? row12269Orientation.signs box12269_6_gram15_run0 0 0 2 8 (-52976690162842) true = box12269_6_gram15_right := by decide +kernel

private def box12269_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram15_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_6_gram16_run0 : Option (Grid 12) := box12269_6_gram16_run0Rows.map Grid.ofRows
private theorem box12269_6_gram16_run0_eq : (box12269_6_gram15_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_6_gram16_run0 := by decide +kernel

private theorem box12269_6_gram16_run : box12269_6_gram15_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_6_gram16_run0 :=
  box12269_6_gram16_run0_eq

private def box12269_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram16_run0 0 0 2 3 (52976689842236) false).map Grid.toRows)
private def box12269_6_gram16_left : Option (Grid 12) := box12269_6_gram16_leftRows.map Grid.ofRows
private theorem box12269_6_gram16_left_eq : splitChild? row12269Orientation.signs box12269_6_gram16_run0 0 0 2 3 (52976689842236) false = box12269_6_gram16_left := by decide +kernel

private def box12269_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram16_run0 0 0 2 3 (52976689842236) true).map Grid.toRows)
private def box12269_6_gram16_right : Option (Grid 12) := box12269_6_gram16_rightRows.map Grid.ofRows
private theorem box12269_6_gram16_right_eq : splitChild? row12269Orientation.signs box12269_6_gram16_run0 0 0 2 3 (52976689842236) true = box12269_6_gram16_right := by decide +kernel

private def box12269_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram16_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_6_gram17_run0 : Option (Grid 12) := box12269_6_gram17_run0Rows.map Grid.ofRows
private theorem box12269_6_gram17_run0_eq : (box12269_6_gram16_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_6_gram17_run0 := by decide +kernel

private theorem box12269_6_gram17_run : box12269_6_gram16_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_6_gram17_run0 :=
  box12269_6_gram17_run0_eq

def box12269_6_gram17 : Tree 12 := .close 3 0x865286326532
private theorem box12269_6_gram17_checked : box12269_6_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box12269_6_gram17_run (by decide +kernel)

private def box12269_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram16_right.bind (run row12269Orientation.signs 32 0x604343b2b482b3824081843184214321213043a7a3b6429692863286a3769276b285b68397638263726381638063b65363826182608286526532a67164b953b8b386b6324210b3826182b65286526532813260322130))).map Grid.toRows)
private def box12269_6_gram18_run0 : Option (Grid 12) := box12269_6_gram18_run0Rows.map Grid.ofRows
private theorem box12269_6_gram18_run0_eq : (box12269_6_gram16_right.bind (run row12269Orientation.signs 32 0x604343b2b482b3824081843184214321213043a7a3b6429692863286a3769276b285b68397638263726381638063b65363826182608286526532a67164b953b8b386b6324210b3826182b65286526532813260322130)) = box12269_6_gram18_run0 := by decide +kernel

private def box12269_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram18_run0.bind (run row12269Orientation.signs 11 0x604343b2b482b3824081843184214321213043a7a3b6))).map Grid.toRows)
private def box12269_6_gram18_run32 : Option (Grid 12) := box12269_6_gram18_run32Rows.map Grid.ofRows
private theorem box12269_6_gram18_run32_eq : (box12269_6_gram18_run0.bind (run row12269Orientation.signs 11 0x604343b2b482b3824081843184214321213043a7a3b6)) = box12269_6_gram18_run32 := by decide +kernel

private theorem box12269_6_gram18_run : box12269_6_gram16_right.bind (run row12269Orientation.signs 43 0x604343b2b482b3824081843184214321213043a7a3b6429692863286a3769276b285b68397638263726381638063b65363826182608286526532a67164b953b8b386b6324210b3826182b65286526532813260322130) = box12269_6_gram18_run32 :=
  run_from_eq row12269Orientation.signs 32 11 0x604343b2b482b3824081843184214321213043a7a3b6429692863286a3769276b285b68397638263726381638063b65363826182608286526532a67164b953b8b386b6324210b3826182b65286526532813260322130 box12269_6_gram18_run0_eq (box12269_6_gram18_run32_eq)

def box12269_6_gram18 : Tree 12 := .close 43 0x604343b2b482b3824081843184214321213043a7a3b6429692863286a3769276b285b68397638263726381638063b65363826182608286526532a67164b953b8b386b6324210b3826182b65286526532813260322130
private theorem box12269_6_gram18_checked : box12269_6_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram18_run (by decide +kernel)

def box12269_6_gram16 : Tree 12 := .split 1 0xb285 2 3 (52976689842236) box12269_6_gram17 box12269_6_gram18
private theorem box12269_6_gram16_checked : box12269_6_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram16_run box12269_6_gram16_left_eq box12269_6_gram16_right_eq box12269_6_gram17_checked box12269_6_gram18_checked

private def box12269_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram15_right.bind (run row12269Orientation.signs 3 0x635265828632))).map Grid.toRows)
private def box12269_6_gram19_run0 : Option (Grid 12) := box12269_6_gram19_run0Rows.map Grid.ofRows
private theorem box12269_6_gram19_run0_eq : (box12269_6_gram15_right.bind (run row12269Orientation.signs 3 0x635265828632)) = box12269_6_gram19_run0 := by decide +kernel

private theorem box12269_6_gram19_run : box12269_6_gram15_right.bind (run row12269Orientation.signs 3 0x635265828632) = box12269_6_gram19_run0 :=
  box12269_6_gram19_run0_eq

def box12269_6_gram19 : Tree 12 := .close 3 0x635265828632
private theorem box12269_6_gram19_checked : box12269_6_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram19_run (by decide +kernel)

def box12269_6_gram15 : Tree 12 := .split 1 0x6173 2 8 (-52976690162842) box12269_6_gram16 box12269_6_gram19
private theorem box12269_6_gram15_checked : box12269_6_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram15_run box12269_6_gram15_left_eq box12269_6_gram15_right_eq box12269_6_gram16_checked box12269_6_gram19_checked

private def box12269_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram14_right.bind (run row12269Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12269_6_gram20_run0 : Option (Grid 12) := box12269_6_gram20_run0Rows.map Grid.ofRows
private theorem box12269_6_gram20_run0_eq : (box12269_6_gram14_right.bind (run row12269Orientation.signs 2 0x61306032)) = box12269_6_gram20_run0 := by decide +kernel

private theorem box12269_6_gram20_run : box12269_6_gram14_right.bind (run row12269Orientation.signs 2 0x61306032) = box12269_6_gram20_run0 :=
  box12269_6_gram20_run0_eq

private def box12269_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram20_run0 0 0 2 8 (-52976690162842) false).map Grid.toRows)
private def box12269_6_gram20_left : Option (Grid 12) := box12269_6_gram20_leftRows.map Grid.ofRows
private theorem box12269_6_gram20_left_eq : splitChild? row12269Orientation.signs box12269_6_gram20_run0 0 0 2 8 (-52976690162842) false = box12269_6_gram20_left := by decide +kernel

private def box12269_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram20_run0 0 0 2 8 (-52976690162842) true).map Grid.toRows)
private def box12269_6_gram20_right : Option (Grid 12) := box12269_6_gram20_rightRows.map Grid.ofRows
private theorem box12269_6_gram20_right_eq : splitChild? row12269Orientation.signs box12269_6_gram20_run0 0 0 2 8 (-52976690162842) true = box12269_6_gram20_right := by decide +kernel

private def box12269_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram20_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_6_gram21_run0 : Option (Grid 12) := box12269_6_gram21_run0Rows.map Grid.ofRows
private theorem box12269_6_gram21_run0_eq : (box12269_6_gram20_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_6_gram21_run0 := by decide +kernel

private theorem box12269_6_gram21_run : box12269_6_gram20_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_6_gram21_run0 :=
  box12269_6_gram21_run0_eq

private def box12269_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram21_run0 0 0 2 3 (52976689842236) false).map Grid.toRows)
private def box12269_6_gram21_left : Option (Grid 12) := box12269_6_gram21_leftRows.map Grid.ofRows
private theorem box12269_6_gram21_left_eq : splitChild? row12269Orientation.signs box12269_6_gram21_run0 0 0 2 3 (52976689842236) false = box12269_6_gram21_left := by decide +kernel

private def box12269_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram21_run0 0 0 2 3 (52976689842236) true).map Grid.toRows)
private def box12269_6_gram21_right : Option (Grid 12) := box12269_6_gram21_rightRows.map Grid.ofRows
private theorem box12269_6_gram21_right_eq : splitChild? row12269Orientation.signs box12269_6_gram21_run0 0 0 2 3 (52976689842236) true = box12269_6_gram21_right := by decide +kernel

private def box12269_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram21_left.bind (run row12269Orientation.signs 5 0x829692b3b38293628632))).map Grid.toRows)
private def box12269_6_gram22_run0 : Option (Grid 12) := box12269_6_gram22_run0Rows.map Grid.ofRows
private theorem box12269_6_gram22_run0_eq : (box12269_6_gram21_left.bind (run row12269Orientation.signs 5 0x829692b3b38293628632)) = box12269_6_gram22_run0 := by decide +kernel

private theorem box12269_6_gram22_run : box12269_6_gram21_left.bind (run row12269Orientation.signs 5 0x829692b3b38293628632) = box12269_6_gram22_run0 :=
  box12269_6_gram22_run0_eq

def box12269_6_gram22 : Tree 12 := .close 5 0x829692b3b38293628632
private theorem box12269_6_gram22_checked : box12269_6_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box12269_6_gram22_run (by decide +kernel)

private def box12269_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram21_right.bind (run row12269Orientation.signs 8 0x86216183816361828632813261322130))).map Grid.toRows)
private def box12269_6_gram23_run0 : Option (Grid 12) := box12269_6_gram23_run0Rows.map Grid.ofRows
private theorem box12269_6_gram23_run0_eq : (box12269_6_gram21_right.bind (run row12269Orientation.signs 8 0x86216183816361828632813261322130)) = box12269_6_gram23_run0 := by decide +kernel

private theorem box12269_6_gram23_run : box12269_6_gram21_right.bind (run row12269Orientation.signs 8 0x86216183816361828632813261322130) = box12269_6_gram23_run0 :=
  box12269_6_gram23_run0_eq

def box12269_6_gram23 : Tree 12 := .close 8 0x86216183816361828632813261322130
private theorem box12269_6_gram23_checked : box12269_6_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram23_run (by decide +kernel)

def box12269_6_gram21 : Tree 12 := .split 1 0xb285 2 3 (52976689842236) box12269_6_gram22 box12269_6_gram23
private theorem box12269_6_gram21_checked : box12269_6_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram21_run box12269_6_gram21_left_eq box12269_6_gram21_right_eq box12269_6_gram22_checked box12269_6_gram23_checked

private def box12269_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram20_right.bind (run row12269Orientation.signs 10 0x8172813221303265726363526532658287628620))).map Grid.toRows)
private def box12269_6_gram24_run0 : Option (Grid 12) := box12269_6_gram24_run0Rows.map Grid.ofRows
private theorem box12269_6_gram24_run0_eq : (box12269_6_gram20_right.bind (run row12269Orientation.signs 10 0x8172813221303265726363526532658287628620)) = box12269_6_gram24_run0 := by decide +kernel

private theorem box12269_6_gram24_run : box12269_6_gram20_right.bind (run row12269Orientation.signs 10 0x8172813221303265726363526532658287628620) = box12269_6_gram24_run0 :=
  box12269_6_gram24_run0_eq

def box12269_6_gram24 : Tree 12 := .close 10 0x8172813221303265726363526532658287628620
private theorem box12269_6_gram24_checked : box12269_6_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram24_run (by decide +kernel)

def box12269_6_gram20 : Tree 12 := .split 2 0x61306032 2 8 (-52976690162842) box12269_6_gram21 box12269_6_gram24
private theorem box12269_6_gram20_checked : box12269_6_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box12269_6_gram20_run box12269_6_gram20_left_eq box12269_6_gram20_right_eq box12269_6_gram21_checked box12269_6_gram24_checked

def box12269_6_gram14 : Tree 12 := .split 0 0x0 3 6 (66641564686244) box12269_6_gram15 box12269_6_gram20
private theorem box12269_6_gram14_checked : box12269_6_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram14_run box12269_6_gram14_left_eq box12269_6_gram14_right_eq box12269_6_gram15_checked box12269_6_gram20_checked

private def box12269_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram13_right.bind (run row12269Orientation.signs 12 0x321081322130421032102130321061302130321060322130))).map Grid.toRows)
private def box12269_6_gram25_run0 : Option (Grid 12) := box12269_6_gram25_run0Rows.map Grid.ofRows
private theorem box12269_6_gram25_run0_eq : (box12269_6_gram13_right.bind (run row12269Orientation.signs 12 0x321081322130421032102130321061302130321060322130)) = box12269_6_gram25_run0 := by decide +kernel

private theorem box12269_6_gram25_run : box12269_6_gram13_right.bind (run row12269Orientation.signs 12 0x321081322130421032102130321061302130321060322130) = box12269_6_gram25_run0 :=
  box12269_6_gram25_run0_eq

private def box12269_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram25_run0 0 0 3 6 (66641564686244) false).map Grid.toRows)
private def box12269_6_gram25_left : Option (Grid 12) := box12269_6_gram25_leftRows.map Grid.ofRows
private theorem box12269_6_gram25_left_eq : splitChild? row12269Orientation.signs box12269_6_gram25_run0 0 0 3 6 (66641564686244) false = box12269_6_gram25_left := by decide +kernel

private def box12269_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram25_run0 0 0 3 6 (66641564686244) true).map Grid.toRows)
private def box12269_6_gram25_right : Option (Grid 12) := box12269_6_gram25_rightRows.map Grid.ofRows
private theorem box12269_6_gram25_right_eq : splitChild? row12269Orientation.signs box12269_6_gram25_run0 0 0 3 6 (66641564686244) true = box12269_6_gram25_right := by decide +kernel

private def box12269_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram25_left.bind (run row12269Orientation.signs 2 0xb1836532))).map Grid.toRows)
private def box12269_6_gram26_run0 : Option (Grid 12) := box12269_6_gram26_run0Rows.map Grid.ofRows
private theorem box12269_6_gram26_run0_eq : (box12269_6_gram25_left.bind (run row12269Orientation.signs 2 0xb1836532)) = box12269_6_gram26_run0 := by decide +kernel

private theorem box12269_6_gram26_run : box12269_6_gram25_left.bind (run row12269Orientation.signs 2 0xb1836532) = box12269_6_gram26_run0 :=
  box12269_6_gram26_run0_eq

private def box12269_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram26_run0 0 0 2 8 (-52976690162842) false).map Grid.toRows)
private def box12269_6_gram26_left : Option (Grid 12) := box12269_6_gram26_leftRows.map Grid.ofRows
private theorem box12269_6_gram26_left_eq : splitChild? row12269Orientation.signs box12269_6_gram26_run0 0 0 2 8 (-52976690162842) false = box12269_6_gram26_left := by decide +kernel

private def box12269_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram26_run0 0 0 2 8 (-52976690162842) true).map Grid.toRows)
private def box12269_6_gram26_right : Option (Grid 12) := box12269_6_gram26_rightRows.map Grid.ofRows
private theorem box12269_6_gram26_right_eq : splitChild? row12269Orientation.signs box12269_6_gram26_run0 0 0 2 8 (-52976690162842) true = box12269_6_gram26_right := by decide +kernel

private def box12269_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram26_left.bind (run row12269Orientation.signs 18 0x61828621619491b26182b732b13264b9b38686b2b632b721b382b321b685b285b1828132))).map Grid.toRows)
private def box12269_6_gram27_run0 : Option (Grid 12) := box12269_6_gram27_run0Rows.map Grid.ofRows
private theorem box12269_6_gram27_run0_eq : (box12269_6_gram26_left.bind (run row12269Orientation.signs 18 0x61828621619491b26182b732b13264b9b38686b2b632b721b382b321b685b285b1828132)) = box12269_6_gram27_run0 := by decide +kernel

private theorem box12269_6_gram27_run : box12269_6_gram26_left.bind (run row12269Orientation.signs 18 0x61828621619491b26182b732b13264b9b38686b2b632b721b382b321b685b285b1828132) = box12269_6_gram27_run0 :=
  box12269_6_gram27_run0_eq

private def box12269_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram27_run0 0 0 3 6 (43352836386111) false).map Grid.toRows)
private def box12269_6_gram27_left : Option (Grid 12) := box12269_6_gram27_leftRows.map Grid.ofRows
private theorem box12269_6_gram27_left_eq : splitChild? row12269Orientation.signs box12269_6_gram27_run0 0 0 3 6 (43352836386111) false = box12269_6_gram27_left := by decide +kernel

private def box12269_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram27_run0 0 0 3 6 (43352836386111) true).map Grid.toRows)
private def box12269_6_gram27_right : Option (Grid 12) := box12269_6_gram27_rightRows.map Grid.ofRows
private theorem box12269_6_gram27_right_eq : splitChild? row12269Orientation.signs box12269_6_gram27_run0 0 0 3 6 (43352836386111) true = box12269_6_gram27_right := by decide +kernel

private def box12269_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram27_left.bind (run row12269Orientation.signs 11 0x842142ba84b9a276a671b42142969286927672638632))).map Grid.toRows)
private def box12269_6_gram28_run0 : Option (Grid 12) := box12269_6_gram28_run0Rows.map Grid.ofRows
private theorem box12269_6_gram28_run0_eq : (box12269_6_gram27_left.bind (run row12269Orientation.signs 11 0x842142ba84b9a276a671b42142969286927672638632)) = box12269_6_gram28_run0 := by decide +kernel

private theorem box12269_6_gram28_run : box12269_6_gram27_left.bind (run row12269Orientation.signs 11 0x842142ba84b9a276a671b42142969286927672638632) = box12269_6_gram28_run0 :=
  box12269_6_gram28_run0_eq

def box12269_6_gram28 : Tree 12 := .close 11 0x842142ba84b9a276a671b42142969286927672638632
private theorem box12269_6_gram28_checked : box12269_6_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box12269_6_gram28_run (by decide +kernel)

private def box12269_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram27_right.bind (run row12269Orientation.signs 22 0x31a7a3b6b386b685a6b3a1b26582638286326532b13271328621a32153b8b6a7b386a27661837263b632a671))).map Grid.toRows)
private def box12269_6_gram29_run0 : Option (Grid 12) := box12269_6_gram29_run0Rows.map Grid.ofRows
private theorem box12269_6_gram29_run0_eq : (box12269_6_gram27_right.bind (run row12269Orientation.signs 22 0x31a7a3b6b386b685a6b3a1b26582638286326532b13271328621a32153b8b6a7b386a27661837263b632a671)) = box12269_6_gram29_run0 := by decide +kernel

private theorem box12269_6_gram29_run : box12269_6_gram27_right.bind (run row12269Orientation.signs 22 0x31a7a3b6b386b685a6b3a1b26582638286326532b13271328621a32153b8b6a7b386a27661837263b632a671) = box12269_6_gram29_run0 :=
  box12269_6_gram29_run0_eq

def box12269_6_gram29 : Tree 12 := .close 22 0x31a7a3b6b386b685a6b3a1b26582638286326532b13271328621a32153b8b6a7b386a27661837263b632a671
private theorem box12269_6_gram29_checked : box12269_6_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram29_run (by decide +kernel)

def box12269_6_gram27 : Tree 12 := .split 18 0x61828621619491b26182b732b13264b9b38686b2b632b721b382b321b685b285b1828132 3 6 (43352836386111) box12269_6_gram28 box12269_6_gram29
private theorem box12269_6_gram27_checked : box12269_6_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram27_run box12269_6_gram27_left_eq box12269_6_gram27_right_eq box12269_6_gram28_checked box12269_6_gram29_checked

private def box12269_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram26_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_6_gram30_run0 : Option (Grid 12) := box12269_6_gram30_run0Rows.map Grid.ofRows
private theorem box12269_6_gram30_run0_eq : (box12269_6_gram26_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_6_gram30_run0 := by decide +kernel

private theorem box12269_6_gram30_run : box12269_6_gram26_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_6_gram30_run0 :=
  box12269_6_gram30_run0_eq

def box12269_6_gram30 : Tree 12 := .close 2 0x86528632
private theorem box12269_6_gram30_checked : box12269_6_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram30_run (by decide +kernel)

def box12269_6_gram26 : Tree 12 := .split 2 0xb1836532 2 8 (-52976690162842) box12269_6_gram27 box12269_6_gram30
private theorem box12269_6_gram26_checked : box12269_6_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram26_run box12269_6_gram26_left_eq box12269_6_gram26_right_eq box12269_6_gram27_checked box12269_6_gram30_checked

private def box12269_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram25_right.bind (run row12269Orientation.signs 7 0x8162863281328261863161836132))).map Grid.toRows)
private def box12269_6_gram31_run0 : Option (Grid 12) := box12269_6_gram31_run0Rows.map Grid.ofRows
private theorem box12269_6_gram31_run0_eq : (box12269_6_gram25_right.bind (run row12269Orientation.signs 7 0x8162863281328261863161836132)) = box12269_6_gram31_run0 := by decide +kernel

private theorem box12269_6_gram31_run : box12269_6_gram25_right.bind (run row12269Orientation.signs 7 0x8162863281328261863161836132) = box12269_6_gram31_run0 :=
  box12269_6_gram31_run0_eq

def box12269_6_gram31 : Tree 12 := .close 7 0x8162863281328261863161836132
private theorem box12269_6_gram31_checked : box12269_6_gram31.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram31_run (by decide +kernel)

def box12269_6_gram25 : Tree 12 := .split 12 0x321081322130421032102130321061302130321060322130 3 6 (66641564686244) box12269_6_gram26 box12269_6_gram31
private theorem box12269_6_gram25_checked : box12269_6_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box12269_6_gram25_run box12269_6_gram25_left_eq box12269_6_gram25_right_eq box12269_6_gram26_checked box12269_6_gram31_checked

def box12269_6_gram13 : Tree 12 := .split 1 0xb285 2 3 (85889271598495) box12269_6_gram14 box12269_6_gram25
private theorem box12269_6_gram13_checked : box12269_6_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_6_gram13_run box12269_6_gram13_left_eq box12269_6_gram13_right_eq box12269_6_gram14_checked box12269_6_gram25_checked

def box12269_6_gram1 : Tree 12 := .split 0 0x0 2 8 (-85889272239705) box12269_6_gram2 box12269_6_gram13
private theorem box12269_6_gram1_checked : box12269_6_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram1_run box12269_6_gram1_left_eq box12269_6_gram1_right_eq box12269_6_gram2_checked box12269_6_gram13_checked

private def box12269_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_6_gram32_run0 : Option (Grid 12) := box12269_6_gram32_run0Rows.map Grid.ofRows
private theorem box12269_6_gram32_run0_eq : (box12269_6_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_6_gram32_run0 := by decide +kernel

private theorem box12269_6_gram32_run : box12269_6_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_6_gram32_run0 :=
  box12269_6_gram32_run0_eq

private def box12269_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram32_run0 0 0 2 8 (-85889272239705) false).map Grid.toRows)
private def box12269_6_gram32_left : Option (Grid 12) := box12269_6_gram32_leftRows.map Grid.ofRows
private theorem box12269_6_gram32_left_eq : splitChild? row12269Orientation.signs box12269_6_gram32_run0 0 0 2 8 (-85889272239705) false = box12269_6_gram32_left := by decide +kernel

private def box12269_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram32_run0 0 0 2 8 (-85889272239705) true).map Grid.toRows)
private def box12269_6_gram32_right : Option (Grid 12) := box12269_6_gram32_rightRows.map Grid.ofRows
private theorem box12269_6_gram32_right_eq : splitChild? row12269Orientation.signs box12269_6_gram32_run0 0 0 2 8 (-85889272239705) true = box12269_6_gram32_right := by decide +kernel

private def box12269_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram32_left.bind (run row12269Orientation.signs 8 0x82b5b285b65282b5b285658282b5b285))).map Grid.toRows)
private def box12269_6_gram33_run0 : Option (Grid 12) := box12269_6_gram33_run0Rows.map Grid.ofRows
private theorem box12269_6_gram33_run0_eq : (box12269_6_gram32_left.bind (run row12269Orientation.signs 8 0x82b5b285b65282b5b285658282b5b285)) = box12269_6_gram33_run0 := by decide +kernel

private theorem box12269_6_gram33_run : box12269_6_gram32_left.bind (run row12269Orientation.signs 8 0x82b5b285b65282b5b285658282b5b285) = box12269_6_gram33_run0 :=
  box12269_6_gram33_run0_eq

private def box12269_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram33_run0 0 0 2 3 (80131995089992) false).map Grid.toRows)
private def box12269_6_gram33_left : Option (Grid 12) := box12269_6_gram33_leftRows.map Grid.ofRows
private theorem box12269_6_gram33_left_eq : splitChild? row12269Orientation.signs box12269_6_gram33_run0 0 0 2 3 (80131995089992) false = box12269_6_gram33_left := by decide +kernel

private def box12269_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram33_run0 0 0 2 3 (80131995089992) true).map Grid.toRows)
private def box12269_6_gram33_right : Option (Grid 12) := box12269_6_gram33_rightRows.map Grid.ofRows
private theorem box12269_6_gram33_right_eq : splitChild? row12269Orientation.signs box12269_6_gram33_run0 0 0 2 3 (80131995089992) true = box12269_6_gram33_right := by decide +kernel

private def box12269_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram33_left.bind (run row12269Orientation.signs 11 0x906393b263b2b63263b832b8b386b683b682b3828632))).map Grid.toRows)
private def box12269_6_gram34_run0 : Option (Grid 12) := box12269_6_gram34_run0Rows.map Grid.ofRows
private theorem box12269_6_gram34_run0_eq : (box12269_6_gram33_left.bind (run row12269Orientation.signs 11 0x906393b263b2b63263b832b8b386b683b682b3828632)) = box12269_6_gram34_run0 := by decide +kernel

private theorem box12269_6_gram34_run : box12269_6_gram33_left.bind (run row12269Orientation.signs 11 0x906393b263b2b63263b832b8b386b683b682b3828632) = box12269_6_gram34_run0 :=
  box12269_6_gram34_run0_eq

def box12269_6_gram34 : Tree 12 := .close 11 0x906393b263b2b63263b832b8b386b683b682b3828632
private theorem box12269_6_gram34_checked : box12269_6_gram34.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box12269_6_gram34_run (by decide +kernel)

private def box12269_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram33_right.bind (run row12269Orientation.signs 14 0x327672b13210b182816286326132213061203210b183b38281322130))).map Grid.toRows)
private def box12269_6_gram35_run0 : Option (Grid 12) := box12269_6_gram35_run0Rows.map Grid.ofRows
private theorem box12269_6_gram35_run0_eq : (box12269_6_gram33_right.bind (run row12269Orientation.signs 14 0x327672b13210b182816286326132213061203210b183b38281322130)) = box12269_6_gram35_run0 := by decide +kernel

private theorem box12269_6_gram35_run : box12269_6_gram33_right.bind (run row12269Orientation.signs 14 0x327672b13210b182816286326132213061203210b183b38281322130) = box12269_6_gram35_run0 :=
  box12269_6_gram35_run0_eq

def box12269_6_gram35 : Tree 12 := .close 14 0x327672b13210b182816286326132213061203210b183b38281322130
private theorem box12269_6_gram35_checked : box12269_6_gram35.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram35_run (by decide +kernel)

def box12269_6_gram33 : Tree 12 := .split 8 0x82b5b285b65282b5b285658282b5b285 2 3 (80131995089992) box12269_6_gram34 box12269_6_gram35
private theorem box12269_6_gram33_checked : box12269_6_gram33.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram33_run box12269_6_gram33_left_eq box12269_6_gram33_right_eq box12269_6_gram34_checked box12269_6_gram35_checked

private theorem box12269_6_gram36_run : box12269_6_gram32_right.bind (run row12269Orientation.signs 0 0x0) = box12269_6_gram32_right :=
  run_from_zero row12269Orientation.signs 0 box12269_6_gram32_right

private def box12269_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram32_right 0 0 2 3 (85889271598495) false).map Grid.toRows)
private def box12269_6_gram36_left : Option (Grid 12) := box12269_6_gram36_leftRows.map Grid.ofRows
private theorem box12269_6_gram36_left_eq : splitChild? row12269Orientation.signs box12269_6_gram32_right 0 0 2 3 (85889271598495) false = box12269_6_gram36_left := by decide +kernel

private def box12269_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram32_right 0 0 2 3 (85889271598495) true).map Grid.toRows)
private def box12269_6_gram36_right : Option (Grid 12) := box12269_6_gram36_rightRows.map Grid.ofRows
private theorem box12269_6_gram36_right_eq : splitChild? row12269Orientation.signs box12269_6_gram32_right 0 0 2 3 (85889271598495) true = box12269_6_gram36_right := by decide +kernel

private def box12269_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram36_left.bind (run row12269Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12269_6_gram37_run0 : Option (Grid 12) := box12269_6_gram37_run0Rows.map Grid.ofRows
private theorem box12269_6_gram37_run0_eq : (box12269_6_gram36_left.bind (run row12269Orientation.signs 1 0x6032)) = box12269_6_gram37_run0 := by decide +kernel

private theorem box12269_6_gram37_run : box12269_6_gram36_left.bind (run row12269Orientation.signs 1 0x6032) = box12269_6_gram37_run0 :=
  box12269_6_gram37_run0_eq

private def box12269_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram37_run0 0 0 3 6 (159796477886776) false).map Grid.toRows)
private def box12269_6_gram37_left : Option (Grid 12) := box12269_6_gram37_leftRows.map Grid.ofRows
private theorem box12269_6_gram37_left_eq : splitChild? row12269Orientation.signs box12269_6_gram37_run0 0 0 3 6 (159796477886776) false = box12269_6_gram37_left := by decide +kernel

private def box12269_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram37_run0 0 0 3 6 (159796477886776) true).map Grid.toRows)
private def box12269_6_gram37_right : Option (Grid 12) := box12269_6_gram37_rightRows.map Grid.ofRows
private theorem box12269_6_gram37_right_eq : splitChild? row12269Orientation.signs box12269_6_gram37_run0 0 0 3 6 (159796477886776) true = box12269_6_gram37_right := by decide +kernel

private def box12269_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram37_left.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_6_gram38_run0 : Option (Grid 12) := box12269_6_gram38_run0Rows.map Grid.ofRows
private theorem box12269_6_gram38_run0_eq : (box12269_6_gram37_left.bind (run row12269Orientation.signs 1 0x6130)) = box12269_6_gram38_run0 := by decide +kernel

private theorem box12269_6_gram38_run : box12269_6_gram37_left.bind (run row12269Orientation.signs 1 0x6130) = box12269_6_gram38_run0 :=
  box12269_6_gram38_run0_eq

private def box12269_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram38_run0 0 0 2 8 (-52976690162842) false).map Grid.toRows)
private def box12269_6_gram38_left : Option (Grid 12) := box12269_6_gram38_leftRows.map Grid.ofRows
private theorem box12269_6_gram38_left_eq : splitChild? row12269Orientation.signs box12269_6_gram38_run0 0 0 2 8 (-52976690162842) false = box12269_6_gram38_left := by decide +kernel

private def box12269_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram38_run0 0 0 2 8 (-52976690162842) true).map Grid.toRows)
private def box12269_6_gram38_right : Option (Grid 12) := box12269_6_gram38_rightRows.map Grid.ofRows
private theorem box12269_6_gram38_right_eq : splitChild? row12269Orientation.signs box12269_6_gram38_run0 0 0 2 8 (-52976690162842) true = box12269_6_gram38_right := by decide +kernel

private def box12269_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram38_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_6_gram39_run0 : Option (Grid 12) := box12269_6_gram39_run0Rows.map Grid.ofRows
private theorem box12269_6_gram39_run0_eq : (box12269_6_gram38_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_6_gram39_run0 := by decide +kernel

private theorem box12269_6_gram39_run : box12269_6_gram38_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_6_gram39_run0 :=
  box12269_6_gram39_run0_eq

private def box12269_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram39_run0 0 0 2 3 (52976689842236) false).map Grid.toRows)
private def box12269_6_gram39_left : Option (Grid 12) := box12269_6_gram39_leftRows.map Grid.ofRows
private theorem box12269_6_gram39_left_eq : splitChild? row12269Orientation.signs box12269_6_gram39_run0 0 0 2 3 (52976689842236) false = box12269_6_gram39_left := by decide +kernel

private def box12269_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_6_gram39_run0 0 0 2 3 (52976689842236) true).map Grid.toRows)
private def box12269_6_gram39_right : Option (Grid 12) := box12269_6_gram39_rightRows.map Grid.ofRows
private theorem box12269_6_gram39_right_eq : splitChild? row12269Orientation.signs box12269_6_gram39_run0 0 0 2 3 (52976689842236) true = box12269_6_gram39_right := by decide +kernel

private def box12269_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram39_left.bind (run row12269Orientation.signs 3 0x906393b2b382))).map Grid.toRows)
private def box12269_6_gram40_run0 : Option (Grid 12) := box12269_6_gram40_run0Rows.map Grid.ofRows
private theorem box12269_6_gram40_run0_eq : (box12269_6_gram39_left.bind (run row12269Orientation.signs 3 0x906393b2b382)) = box12269_6_gram40_run0 := by decide +kernel

private theorem box12269_6_gram40_run : box12269_6_gram39_left.bind (run row12269Orientation.signs 3 0x906393b2b382) = box12269_6_gram40_run0 :=
  box12269_6_gram40_run0_eq

def box12269_6_gram40 : Tree 12 := .close 3 0x906393b2b382
private theorem box12269_6_gram40_checked : box12269_6_gram40.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box12269_6_gram40_run (by decide +kernel)

private def box12269_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram39_right.bind (run row12269Orientation.signs 5 0x81628632813261322130))).map Grid.toRows)
private def box12269_6_gram41_run0 : Option (Grid 12) := box12269_6_gram41_run0Rows.map Grid.ofRows
private theorem box12269_6_gram41_run0_eq : (box12269_6_gram39_right.bind (run row12269Orientation.signs 5 0x81628632813261322130)) = box12269_6_gram41_run0 := by decide +kernel

private theorem box12269_6_gram41_run : box12269_6_gram39_right.bind (run row12269Orientation.signs 5 0x81628632813261322130) = box12269_6_gram41_run0 :=
  box12269_6_gram41_run0_eq

def box12269_6_gram41 : Tree 12 := .close 5 0x81628632813261322130
private theorem box12269_6_gram41_checked : box12269_6_gram41.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram41_run (by decide +kernel)

def box12269_6_gram39 : Tree 12 := .split 1 0xb285 2 3 (52976689842236) box12269_6_gram40 box12269_6_gram41
private theorem box12269_6_gram39_checked : box12269_6_gram39.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram39_run box12269_6_gram39_left_eq box12269_6_gram39_right_eq box12269_6_gram40_checked box12269_6_gram41_checked

private def box12269_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram38_right.bind (run row12269Orientation.signs 2 0x80638620))).map Grid.toRows)
private def box12269_6_gram42_run0 : Option (Grid 12) := box12269_6_gram42_run0Rows.map Grid.ofRows
private theorem box12269_6_gram42_run0_eq : (box12269_6_gram38_right.bind (run row12269Orientation.signs 2 0x80638620)) = box12269_6_gram42_run0 := by decide +kernel

private theorem box12269_6_gram42_run : box12269_6_gram38_right.bind (run row12269Orientation.signs 2 0x80638620) = box12269_6_gram42_run0 :=
  box12269_6_gram42_run0_eq

def box12269_6_gram42 : Tree 12 := .close 2 0x80638620
private theorem box12269_6_gram42_checked : box12269_6_gram42.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram42_run (by decide +kernel)

def box12269_6_gram38 : Tree 12 := .split 1 0x6130 2 8 (-52976690162842) box12269_6_gram39 box12269_6_gram42
private theorem box12269_6_gram38_checked : box12269_6_gram38.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram38_run box12269_6_gram38_left_eq box12269_6_gram38_right_eq box12269_6_gram39_checked box12269_6_gram42_checked

private def box12269_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram37_right.bind (run row12269Orientation.signs 6 0x863086206082806286326032))).map Grid.toRows)
private def box12269_6_gram43_run0 : Option (Grid 12) := box12269_6_gram43_run0Rows.map Grid.ofRows
private theorem box12269_6_gram43_run0_eq : (box12269_6_gram37_right.bind (run row12269Orientation.signs 6 0x863086206082806286326032)) = box12269_6_gram43_run0 := by decide +kernel

private theorem box12269_6_gram43_run : box12269_6_gram37_right.bind (run row12269Orientation.signs 6 0x863086206082806286326032) = box12269_6_gram43_run0 :=
  box12269_6_gram43_run0_eq

def box12269_6_gram43 : Tree 12 := .close 6 0x863086206082806286326032
private theorem box12269_6_gram43_checked : box12269_6_gram43.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram43_run (by decide +kernel)

def box12269_6_gram37 : Tree 12 := .split 1 0x6032 3 6 (159796477886776) box12269_6_gram38 box12269_6_gram43
private theorem box12269_6_gram37_checked : box12269_6_gram37.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box12269_6_gram37_run box12269_6_gram37_left_eq box12269_6_gram37_right_eq box12269_6_gram38_checked box12269_6_gram43_checked

private def box12269_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_6_gram36_right.bind (run row12269Orientation.signs 15 0x816286328132613282313210816286326132213061203210213032102130))).map Grid.toRows)
private def box12269_6_gram44_run0 : Option (Grid 12) := box12269_6_gram44_run0Rows.map Grid.ofRows
private theorem box12269_6_gram44_run0_eq : (box12269_6_gram36_right.bind (run row12269Orientation.signs 15 0x816286328132613282313210816286326132213061203210213032102130)) = box12269_6_gram44_run0 := by decide +kernel

private theorem box12269_6_gram44_run : box12269_6_gram36_right.bind (run row12269Orientation.signs 15 0x816286328132613282313210816286326132213061203210213032102130) = box12269_6_gram44_run0 :=
  box12269_6_gram44_run0_eq

def box12269_6_gram44 : Tree 12 := .close 15 0x816286328132613282313210816286326132213061203210213032102130
private theorem box12269_6_gram44_checked : box12269_6_gram44.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box12269_6_gram44_run (by decide +kernel)

def box12269_6_gram36 : Tree 12 := .split 0 0x0 2 3 (85889271598495) box12269_6_gram37 box12269_6_gram44
private theorem box12269_6_gram36_checked : box12269_6_gram36.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box12269_6_gram36_run box12269_6_gram36_left_eq box12269_6_gram36_right_eq box12269_6_gram37_checked box12269_6_gram44_checked

def box12269_6_gram32 : Tree 12 := .split 1 0x8673 2 8 (-85889272239705) box12269_6_gram33 box12269_6_gram36
private theorem box12269_6_gram32_checked : box12269_6_gram32.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_6_gram32_run box12269_6_gram32_left_eq box12269_6_gram32_right_eq box12269_6_gram33_checked box12269_6_gram36_checked

def box12269_6_gram0 : Tree 12 := .split 2 0x40313210 3 6 (113219021286510) box12269_6_gram1 box12269_6_gram32
private theorem box12269_6_gram0_checked : box12269_6_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_6_start = true :=
  Tree.checkToFrom_split_eq box12269_6_gram0_run box12269_6_gram0_left_eq box12269_6_gram0_right_eq box12269_6_gram1_checked box12269_6_gram32_checked

def box12269_6 : CoherenceTree 12 := .box box12269_6_gram0

theorem box12269_6_checked : box12269_6.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12269_6_gram0)
    box12269_6_start_eq box12269_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
