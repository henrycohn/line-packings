module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11714 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11714_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11714Pattern row11714Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11714_1_start : Option (Grid 12) := box11714_1_startRows.map Grid.ofRows
private theorem box11714_1_start_eq : (some (angleStart row11714Pattern row11714Cuts (204157319045446, 204526754952379))) = box11714_1_start := by decide +kernel

private def box11714_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_start.bind (run row11714Orientation.signs 18 0x2130321087ba75ba75a885b7ba87a3872130321087ba75a885b7ba8787a3a083b173a392))).map Grid.toRows)
private def box11714_1_gram0_run0 : Option (Grid 12) := box11714_1_gram0_run0Rows.map Grid.ofRows
private theorem box11714_1_gram0_run0_eq : (box11714_1_start.bind (run row11714Orientation.signs 18 0x2130321087ba75ba75a885b7ba87a3872130321087ba75a885b7ba8787a3a083b173a392)) = box11714_1_gram0_run0 := by decide +kernel

private theorem box11714_1_gram0_run : box11714_1_start.bind (run row11714Orientation.signs 18 0x2130321087ba75ba75a885b7ba87a3872130321087ba75a885b7ba8787a3a083b173a392) = box11714_1_gram0_run0 :=
  box11714_1_gram0_run0_eq

private def box11714_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram0_run0 0 0 5 6 (109603744591009) false).map Grid.toRows)
private def box11714_1_gram0_left : Option (Grid 12) := box11714_1_gram0_leftRows.map Grid.ofRows
private theorem box11714_1_gram0_left_eq : splitChild? row11714Orientation.signs box11714_1_gram0_run0 0 0 5 6 (109603744591009) false = box11714_1_gram0_left := by decide +kernel

private def box11714_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram0_run0 0 0 5 6 (109603744591009) true).map Grid.toRows)
private def box11714_1_gram0_right : Option (Grid 12) := box11714_1_gram0_rightRows.map Grid.ofRows
private theorem box11714_1_gram0_right_eq : splitChild? row11714Orientation.signs box11714_1_gram0_run0 0 0 5 6 (109603744591009) true = box11714_1_gram0_right := by decide +kernel

private def box11714_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram0_left.bind (run row11714Orientation.signs 4 0xa4b5ba8742b6b265))).map Grid.toRows)
private def box11714_1_gram1_run0 : Option (Grid 12) := box11714_1_gram1_run0Rows.map Grid.ofRows
private theorem box11714_1_gram1_run0_eq : (box11714_1_gram0_left.bind (run row11714Orientation.signs 4 0xa4b5ba8742b6b265)) = box11714_1_gram1_run0 := by decide +kernel

private theorem box11714_1_gram1_run : box11714_1_gram0_left.bind (run row11714Orientation.signs 4 0xa4b5ba8742b6b265) = box11714_1_gram1_run0 :=
  box11714_1_gram1_run0_eq

private def box11714_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram1_run0 0 0 5 9 (109603744591009) false).map Grid.toRows)
private def box11714_1_gram1_left : Option (Grid 12) := box11714_1_gram1_leftRows.map Grid.ofRows
private theorem box11714_1_gram1_left_eq : splitChild? row11714Orientation.signs box11714_1_gram1_run0 0 0 5 9 (109603744591009) false = box11714_1_gram1_left := by decide +kernel

private def box11714_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram1_run0 0 0 5 9 (109603744591009) true).map Grid.toRows)
private def box11714_1_gram1_right : Option (Grid 12) := box11714_1_gram1_rightRows.map Grid.ofRows
private theorem box11714_1_gram1_right_eq : splitChild? row11714Orientation.signs box11714_1_gram1_run0 0 0 5 9 (109603744591009) true = box11714_1_gram1_right := by decide +kernel

private theorem box11714_1_gram2_run : box11714_1_gram1_left.bind (run row11714Orientation.signs 0 0x0) = box11714_1_gram1_left :=
  run_from_zero row11714Orientation.signs 0 box11714_1_gram1_left

private def box11714_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram1_left 0 0 5 6 (62142239410324) false).map Grid.toRows)
private def box11714_1_gram2_left : Option (Grid 12) := box11714_1_gram2_leftRows.map Grid.ofRows
private theorem box11714_1_gram2_left_eq : splitChild? row11714Orientation.signs box11714_1_gram1_left 0 0 5 6 (62142239410324) false = box11714_1_gram2_left := by decide +kernel

private def box11714_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram1_left 0 0 5 6 (62142239410324) true).map Grid.toRows)
private def box11714_1_gram2_right : Option (Grid 12) := box11714_1_gram2_rightRows.map Grid.ofRows
private theorem box11714_1_gram2_right_eq : splitChild? row11714Orientation.signs box11714_1_gram1_left 0 0 5 6 (62142239410324) true = box11714_1_gram2_right := by decide +kernel

private def box11714_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram2_left.bind (run row11714Orientation.signs 30 0xb78387b0b340432070b4b06260525042324140314021214021304320b265426565b23241403121304320b265426565b232414031432042b6b2654031))).map Grid.toRows)
private def box11714_1_gram3_run0 : Option (Grid 12) := box11714_1_gram3_run0Rows.map Grid.ofRows
private theorem box11714_1_gram3_run0_eq : (box11714_1_gram2_left.bind (run row11714Orientation.signs 30 0xb78387b0b340432070b4b06260525042324140314021214021304320b265426565b23241403121304320b265426565b232414031432042b6b2654031)) = box11714_1_gram3_run0 := by decide +kernel

private theorem box11714_1_gram3_run : box11714_1_gram2_left.bind (run row11714Orientation.signs 30 0xb78387b0b340432070b4b06260525042324140314021214021304320b265426565b23241403121304320b265426565b232414031432042b6b2654031) = box11714_1_gram3_run0 :=
  box11714_1_gram3_run0_eq

def box11714_1_gram3 : Tree 12 := .close 30 0xb78387b0b340432070b4b06260525042324140314021214021304320b265426565b23241403121304320b265426565b232414031432042b6b2654031
private theorem box11714_1_gram3_checked : box11714_1_gram3.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box11714_1_gram3_run (by decide +kernel)

private def box11714_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram2_right.bind (run row11714Orientation.signs 5 0x4031432042b6b2654031))).map Grid.toRows)
private def box11714_1_gram4_run0 : Option (Grid 12) := box11714_1_gram4_run0Rows.map Grid.ofRows
private theorem box11714_1_gram4_run0_eq : (box11714_1_gram2_right.bind (run row11714Orientation.signs 5 0x4031432042b6b2654031)) = box11714_1_gram4_run0 := by decide +kernel

private theorem box11714_1_gram4_run : box11714_1_gram2_right.bind (run row11714Orientation.signs 5 0x4031432042b6b2654031) = box11714_1_gram4_run0 :=
  box11714_1_gram4_run0_eq

private def box11714_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram4_run0 0 0 5 9 (62142239410324) false).map Grid.toRows)
private def box11714_1_gram4_left : Option (Grid 12) := box11714_1_gram4_leftRows.map Grid.ofRows
private theorem box11714_1_gram4_left_eq : splitChild? row11714Orientation.signs box11714_1_gram4_run0 0 0 5 9 (62142239410324) false = box11714_1_gram4_left := by decide +kernel

private def box11714_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram4_run0 0 0 5 9 (62142239410324) true).map Grid.toRows)
private def box11714_1_gram4_right : Option (Grid 12) := box11714_1_gram4_rightRows.map Grid.ofRows
private theorem box11714_1_gram4_right_eq : splitChild? row11714Orientation.signs box11714_1_gram4_run0 0 0 5 9 (62142239410324) true = box11714_1_gram4_right := by decide +kernel

private def box11714_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram4_left.bind (run row11714Orientation.signs 32 0xa87387a1a32121402130a19481a291525142a13232414031214021304320429595a4324140312130432082b68695a495429595a4a154324140312130432042a9a495324140314320))).map Grid.toRows)
private def box11714_1_gram5_run0 : Option (Grid 12) := box11714_1_gram5_run0Rows.map Grid.ofRows
private theorem box11714_1_gram5_run0_eq : (box11714_1_gram4_left.bind (run row11714Orientation.signs 32 0xa87387a1a32121402130a19481a291525142a13232414031214021304320429595a4324140312130432082b68695a495429595a4a154324140312130432042a9a495324140314320)) = box11714_1_gram5_run0 := by decide +kernel

private def box11714_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram5_run0.bind (run row11714Orientation.signs 4 0xa87387a1a3212140))).map Grid.toRows)
private def box11714_1_gram5_run32 : Option (Grid 12) := box11714_1_gram5_run32Rows.map Grid.ofRows
private theorem box11714_1_gram5_run32_eq : (box11714_1_gram5_run0.bind (run row11714Orientation.signs 4 0xa87387a1a3212140)) = box11714_1_gram5_run32 := by decide +kernel

private theorem box11714_1_gram5_run : box11714_1_gram4_left.bind (run row11714Orientation.signs 36 0xa87387a1a32121402130a19481a291525142a13232414031214021304320429595a4324140312130432082b68695a495429595a4a154324140312130432042a9a495324140314320) = box11714_1_gram5_run32 :=
  run_from_eq row11714Orientation.signs 32 4 0xa87387a1a32121402130a19481a291525142a13232414031214021304320429595a4324140312130432082b68695a495429595a4a154324140312130432042a9a495324140314320 box11714_1_gram5_run0_eq (box11714_1_gram5_run32_eq)

def box11714_1_gram5 : Tree 12 := .close 36 0xa87387a1a32121402130a19481a291525142a13232414031214021304320429595a4324140312130432082b68695a495429595a4a154324140312130432042a9a495324140314320
private theorem box11714_1_gram5_checked : box11714_1_gram5.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box11714_1_gram5_run (by decide +kernel)

private def box11714_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram4_right.bind (run row11714Orientation.signs 24 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031a4954320))).map Grid.toRows)
private def box11714_1_gram6_run0 : Option (Grid 12) := box11714_1_gram6_run0Rows.map Grid.ofRows
private theorem box11714_1_gram6_run0_eq : (box11714_1_gram4_right.bind (run row11714Orientation.signs 24 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031a4954320)) = box11714_1_gram6_run0 := by decide +kernel

private theorem box11714_1_gram6_run : box11714_1_gram4_right.bind (run row11714Orientation.signs 24 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031a4954320) = box11714_1_gram6_run0 :=
  box11714_1_gram6_run0_eq

private def box11714_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram6_run0 0 0 5 6 (85872992000666) false).map Grid.toRows)
private def box11714_1_gram6_left : Option (Grid 12) := box11714_1_gram6_leftRows.map Grid.ofRows
private theorem box11714_1_gram6_left_eq : splitChild? row11714Orientation.signs box11714_1_gram6_run0 0 0 5 6 (85872992000666) false = box11714_1_gram6_left := by decide +kernel

private def box11714_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram6_run0 0 0 5 6 (85872992000666) true).map Grid.toRows)
private def box11714_1_gram6_right : Option (Grid 12) := box11714_1_gram6_rightRows.map Grid.ofRows
private theorem box11714_1_gram6_right_eq : splitChild? row11714Orientation.signs box11714_1_gram6_run0 0 0 5 6 (85872992000666) true = box11714_1_gram6_right := by decide +kernel

private def box11714_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram6_left.bind (run row11714Orientation.signs 32 0xa87387a1a3212130321021a882b6869581a2a132324182302130a194913232412140213043209365539493643241403121304320324140312130432042653241403121304320))).map Grid.toRows)
private def box11714_1_gram7_run0 : Option (Grid 12) := box11714_1_gram7_run0Rows.map Grid.ofRows
private theorem box11714_1_gram7_run0_eq : (box11714_1_gram6_left.bind (run row11714Orientation.signs 32 0xa87387a1a3212130321021a882b6869581a2a132324182302130a194913232412140213043209365539493643241403121304320324140312130432042653241403121304320)) = box11714_1_gram7_run0 := by decide +kernel

private def box11714_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram7_run0.bind (run row11714Orientation.signs 3 0xa87387a1a321))).map Grid.toRows)
private def box11714_1_gram7_run32 : Option (Grid 12) := box11714_1_gram7_run32Rows.map Grid.ofRows
private theorem box11714_1_gram7_run32_eq : (box11714_1_gram7_run0.bind (run row11714Orientation.signs 3 0xa87387a1a321)) = box11714_1_gram7_run32 := by decide +kernel

private theorem box11714_1_gram7_run : box11714_1_gram6_left.bind (run row11714Orientation.signs 35 0xa87387a1a3212130321021a882b6869581a2a132324182302130a194913232412140213043209365539493643241403121304320324140312130432042653241403121304320) = box11714_1_gram7_run32 :=
  run_from_eq row11714Orientation.signs 32 3 0xa87387a1a3212130321021a882b6869581a2a132324182302130a194913232412140213043209365539493643241403121304320324140312130432042653241403121304320 box11714_1_gram7_run0_eq (box11714_1_gram7_run32_eq)

def box11714_1_gram7 : Tree 12 := .close 35 0xa87387a1a3212130321021a882b6869581a2a132324182302130a194913232412140213043209365539493643241403121304320324140312130432042653241403121304320
private theorem box11714_1_gram7_checked : box11714_1_gram7.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box11714_1_gram7_run (by decide +kernel)

private def box11714_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram6_right.bind (run row11714Orientation.signs 31 0x82312130321081b7b1832183b3a281a2324121304320a120b174b173a173b3a2a082324140312130432074a9a38782b6879686959765b265426532412130))).map Grid.toRows)
private def box11714_1_gram8_run0 : Option (Grid 12) := box11714_1_gram8_run0Rows.map Grid.ofRows
private theorem box11714_1_gram8_run0_eq : (box11714_1_gram6_right.bind (run row11714Orientation.signs 31 0x82312130321081b7b1832183b3a281a2324121304320a120b174b173a173b3a2a082324140312130432074a9a38782b6879686959765b265426532412130)) = box11714_1_gram8_run0 := by decide +kernel

private theorem box11714_1_gram8_run : box11714_1_gram6_right.bind (run row11714Orientation.signs 31 0x82312130321081b7b1832183b3a281a2324121304320a120b174b173a173b3a2a082324140312130432074a9a38782b6879686959765b265426532412130) = box11714_1_gram8_run0 :=
  box11714_1_gram8_run0_eq

def box11714_1_gram8 : Tree 12 := .close 31 0x82312130321081b7b1832183b3a281a2324121304320a120b174b173a173b3a2a082324140312130432074a9a38782b6879686959765b265426532412130
private theorem box11714_1_gram8_checked : box11714_1_gram8.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box11714_1_gram8_run (by decide +kernel)

def box11714_1_gram6 : Tree 12 := .split 24 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031a4954320 5 6 (85872992000666) box11714_1_gram7 box11714_1_gram8
private theorem box11714_1_gram6_checked : box11714_1_gram6.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box11714_1_gram6_run box11714_1_gram6_left_eq box11714_1_gram6_right_eq box11714_1_gram7_checked box11714_1_gram8_checked

def box11714_1_gram4 : Tree 12 := .split 5 0x4031432042b6b2654031 5 9 (62142239410324) box11714_1_gram5 box11714_1_gram6
private theorem box11714_1_gram4_checked : box11714_1_gram4.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11714_1_gram4_run box11714_1_gram4_left_eq box11714_1_gram4_right_eq box11714_1_gram5_checked box11714_1_gram6_checked

def box11714_1_gram2 : Tree 12 := .split 0 0x0 5 6 (62142239410324) box11714_1_gram3 box11714_1_gram4
private theorem box11714_1_gram2_checked : box11714_1_gram2.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11714_1_gram2_run box11714_1_gram2_left_eq box11714_1_gram2_right_eq box11714_1_gram3_checked box11714_1_gram4_checked

private def box11714_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram1_right.bind (run row11714Orientation.signs 9 0x82958592958297b893b682b68695b9524031))).map Grid.toRows)
private def box11714_1_gram9_run0 : Option (Grid 12) := box11714_1_gram9_run0Rows.map Grid.ofRows
private theorem box11714_1_gram9_run0_eq : (box11714_1_gram1_right.bind (run row11714Orientation.signs 9 0x82958592958297b893b682b68695b9524031)) = box11714_1_gram9_run0 := by decide +kernel

private theorem box11714_1_gram9_run : box11714_1_gram1_right.bind (run row11714Orientation.signs 9 0x82958592958297b893b682b68695b9524031) = box11714_1_gram9_run0 :=
  box11714_1_gram9_run0_eq

private def box11714_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram9_run0 0 0 5 6 (62142239410324) false).map Grid.toRows)
private def box11714_1_gram9_left : Option (Grid 12) := box11714_1_gram9_leftRows.map Grid.ofRows
private theorem box11714_1_gram9_left_eq : splitChild? row11714Orientation.signs box11714_1_gram9_run0 0 0 5 6 (62142239410324) false = box11714_1_gram9_left := by decide +kernel

private def box11714_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram9_run0 0 0 5 6 (62142239410324) true).map Grid.toRows)
private def box11714_1_gram9_right : Option (Grid 12) := box11714_1_gram9_rightRows.map Grid.ofRows
private theorem box11714_1_gram9_right_eq : splitChild? row11714Orientation.signs box11714_1_gram9_run0 0 0 5 6 (62142239410324) true = box11714_1_gram9_right := by decide +kernel

private def box11714_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram9_left.bind (run row11714Orientation.signs 32 0xb197b187b1749154b183b1738173b392938232412130432074a997b8b987b387518782b687968695b9659765746593654265539465b232414031432042b6b26540314320))).map Grid.toRows)
private def box11714_1_gram10_run0 : Option (Grid 12) := box11714_1_gram10_run0Rows.map Grid.ofRows
private theorem box11714_1_gram10_run0_eq : (box11714_1_gram9_left.bind (run row11714Orientation.signs 32 0xb197b187b1749154b183b1738173b392938232412130432074a997b8b987b387518782b687968695b9659765746593654265539465b232414031432042b6b26540314320)) = box11714_1_gram10_run0 := by decide +kernel

private def box11714_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram10_run0.bind (run row11714Orientation.signs 2 0xb197b187))).map Grid.toRows)
private def box11714_1_gram10_run32 : Option (Grid 12) := box11714_1_gram10_run32Rows.map Grid.ofRows
private theorem box11714_1_gram10_run32_eq : (box11714_1_gram10_run0.bind (run row11714Orientation.signs 2 0xb197b187)) = box11714_1_gram10_run32 := by decide +kernel

private theorem box11714_1_gram10_run : box11714_1_gram9_left.bind (run row11714Orientation.signs 34 0xb197b187b1749154b183b1738173b392938232412130432074a997b8b987b387518782b687968695b9659765746593654265539465b232414031432042b6b26540314320) = box11714_1_gram10_run32 :=
  run_from_eq row11714Orientation.signs 32 2 0xb197b187b1749154b183b1738173b392938232412130432074a997b8b987b387518782b687968695b9659765746593654265539465b232414031432042b6b26540314320 box11714_1_gram10_run0_eq (box11714_1_gram10_run32_eq)

def box11714_1_gram10 : Tree 12 := .close 34 0xb197b187b1749154b183b1738173b392938232412130432074a997b8b987b387518782b687968695b9659765746593654265539465b232414031432042b6b26540314320
private theorem box11714_1_gram10_checked : box11714_1_gram10.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box11714_1_gram10_run (by decide +kernel)

private def box11714_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram9_right.bind (run row11714Orientation.signs 12 0xb197b187b194b1749154817374a951878796869597657465))).map Grid.toRows)
private def box11714_1_gram11_run0 : Option (Grid 12) := box11714_1_gram11_run0Rows.map Grid.ofRows
private theorem box11714_1_gram11_run0_eq : (box11714_1_gram9_right.bind (run row11714Orientation.signs 12 0xb197b187b194b1749154817374a951878796869597657465)) = box11714_1_gram11_run0 := by decide +kernel

private theorem box11714_1_gram11_run : box11714_1_gram9_right.bind (run row11714Orientation.signs 12 0xb197b187b194b1749154817374a951878796869597657465) = box11714_1_gram11_run0 :=
  box11714_1_gram11_run0_eq

def box11714_1_gram11 : Tree 12 := .close 12 0xb197b187b194b1749154817374a951878796869597657465
private theorem box11714_1_gram11_checked : box11714_1_gram11.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box11714_1_gram11_run (by decide +kernel)

def box11714_1_gram9 : Tree 12 := .split 9 0x82958592958297b893b682b68695b9524031 5 6 (62142239410324) box11714_1_gram10 box11714_1_gram11
private theorem box11714_1_gram9_checked : box11714_1_gram9.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11714_1_gram9_run box11714_1_gram9_left_eq box11714_1_gram9_right_eq box11714_1_gram10_checked box11714_1_gram11_checked

def box11714_1_gram1 : Tree 12 := .split 4 0xa4b5ba8742b6b265 5 9 (109603744591009) box11714_1_gram2 box11714_1_gram9
private theorem box11714_1_gram1_checked : box11714_1_gram1.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11714_1_gram1_run box11714_1_gram1_left_eq box11714_1_gram1_right_eq box11714_1_gram2_checked box11714_1_gram9_checked

private def box11714_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram0_right.bind (run row11714Orientation.signs 10 0x403143b77465657474a9b2a57465a49597659564))).map Grid.toRows)
private def box11714_1_gram12_run0 : Option (Grid 12) := box11714_1_gram12_run0Rows.map Grid.ofRows
private theorem box11714_1_gram12_run0_eq : (box11714_1_gram0_right.bind (run row11714Orientation.signs 10 0x403143b77465657474a9b2a57465a49597659564)) = box11714_1_gram12_run0 := by decide +kernel

private theorem box11714_1_gram12_run : box11714_1_gram0_right.bind (run row11714Orientation.signs 10 0x403143b77465657474a9b2a57465a49597659564) = box11714_1_gram12_run0 :=
  box11714_1_gram12_run0_eq

private def box11714_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram12_run0 0 0 5 9 (77666886971908) false).map Grid.toRows)
private def box11714_1_gram12_left : Option (Grid 12) := box11714_1_gram12_leftRows.map Grid.ofRows
private theorem box11714_1_gram12_left_eq : splitChild? row11714Orientation.signs box11714_1_gram12_run0 0 0 5 9 (77666886971908) false = box11714_1_gram12_left := by decide +kernel

private def box11714_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_1_gram12_run0 0 0 5 9 (77666886971908) true).map Grid.toRows)
private def box11714_1_gram12_right : Option (Grid 12) := box11714_1_gram12_rightRows.map Grid.ofRows
private theorem box11714_1_gram12_right_eq : splitChild? row11714Orientation.signs box11714_1_gram12_run0 0 0 5 9 (77666886971908) true = box11714_1_gram12_right := by decide +kernel

private def box11714_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram12_left.bind (run row11714Orientation.signs 32 0x85b686b58695856282a1213085b682b6869595a4a194657491a2a1323241214082302130432086a7a19432414031402121304320746591b46574b174a654b173b3a2324140312130432074a942a9b987a495976595a4324140312130432042a9a49595a432414031432042a9a495))).map Grid.toRows)
private def box11714_1_gram13_run0 : Option (Grid 12) := box11714_1_gram13_run0Rows.map Grid.ofRows
private theorem box11714_1_gram13_run0_eq : (box11714_1_gram12_left.bind (run row11714Orientation.signs 32 0x85b686b58695856282a1213085b682b6869595a4a194657491a2a1323241214082302130432086a7a19432414031402121304320746591b46574b174a654b173b3a2324140312130432074a942a9b987a495976595a4324140312130432042a9a49595a432414031432042a9a495)) = box11714_1_gram13_run0 := by decide +kernel

private def box11714_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram13_run0.bind (run row11714Orientation.signs 23 0x85b686b58695856282a1213085b682b6869595a4a194657491a2a1323241214082302130432086a7a19432414031))).map Grid.toRows)
private def box11714_1_gram13_run32 : Option (Grid 12) := box11714_1_gram13_run32Rows.map Grid.ofRows
private theorem box11714_1_gram13_run32_eq : (box11714_1_gram13_run0.bind (run row11714Orientation.signs 23 0x85b686b58695856282a1213085b682b6869595a4a194657491a2a1323241214082302130432086a7a19432414031)) = box11714_1_gram13_run32 := by decide +kernel

private theorem box11714_1_gram13_run : box11714_1_gram12_left.bind (run row11714Orientation.signs 55 0x85b686b58695856282a1213085b682b6869595a4a194657491a2a1323241214082302130432086a7a19432414031402121304320746591b46574b174a654b173b3a2324140312130432074a942a9b987a495976595a4324140312130432042a9a49595a432414031432042a9a495) = box11714_1_gram13_run32 :=
  run_from_eq row11714Orientation.signs 32 23 0x85b686b58695856282a1213085b682b6869595a4a194657491a2a1323241214082302130432086a7a19432414031402121304320746591b46574b174a654b173b3a2324140312130432074a942a9b987a495976595a4324140312130432042a9a49595a432414031432042a9a495 box11714_1_gram13_run0_eq (box11714_1_gram13_run32_eq)

def box11714_1_gram13 : Tree 12 := .close 55 0x85b686b58695856282a1213085b682b6869595a4a194657491a2a1323241214082302130432086a7a19432414031402121304320746591b46574b174a654b173b3a2324140312130432074a942a9b987a495976595a4324140312130432042a9a49595a432414031432042a9a495
private theorem box11714_1_gram13_checked : box11714_1_gram13.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box11714_1_gram13_run (by decide +kernel)

private def box11714_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_1_gram12_right.bind (run row11714Orientation.signs 3 0x968786959765))).map Grid.toRows)
private def box11714_1_gram14_run0 : Option (Grid 12) := box11714_1_gram14_run0Rows.map Grid.ofRows
private theorem box11714_1_gram14_run0_eq : (box11714_1_gram12_right.bind (run row11714Orientation.signs 3 0x968786959765)) = box11714_1_gram14_run0 := by decide +kernel

private theorem box11714_1_gram14_run : box11714_1_gram12_right.bind (run row11714Orientation.signs 3 0x968786959765) = box11714_1_gram14_run0 :=
  box11714_1_gram14_run0_eq

def box11714_1_gram14 : Tree 12 := .close 3 0x968786959765
private theorem box11714_1_gram14_checked : box11714_1_gram14.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box11714_1_gram14_run (by decide +kernel)

def box11714_1_gram12 : Tree 12 := .split 10 0x403143b77465657474a9b2a57465a49597659564 5 9 (77666886971908) box11714_1_gram13 box11714_1_gram14
private theorem box11714_1_gram12_checked : box11714_1_gram12.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11714_1_gram12_run box11714_1_gram12_left_eq box11714_1_gram12_right_eq box11714_1_gram13_checked box11714_1_gram14_checked

def box11714_1_gram0 : Tree 12 := .split 18 0x2130321087ba75ba75a885b7ba87a3872130321087ba75a885b7ba8787a3a083b173a392 5 6 (109603744591009) box11714_1_gram1 box11714_1_gram12
private theorem box11714_1_gram0_checked : box11714_1_gram0.checkToFrom row11714Orientation.signs (fun _ => false) box11714_1_start = true :=
  Tree.checkToFrom_split_eq box11714_1_gram0_run box11714_1_gram0_left_eq box11714_1_gram0_right_eq box11714_1_gram1_checked box11714_1_gram12_checked

def box11714_1 : CoherenceTree 12 := .box box11714_1_gram0

theorem box11714_1_checked : box11714_1.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11714Pattern) (s := row11714Orientation.signs) (cuts := row11714Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11714_1_gram0)
    box11714_1_start_eq box11714_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
