module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12269_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12269_4_start : Option (Grid 12) := box12269_4_startRows.map Grid.ofRows
private theorem box12269_4_start_eq : (some (angleStart row12269Pattern row12269Cuts (205265626766245, 205635062673177))) = box12269_4_start := by decide +kernel

private def box12269_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_start.bind (run row12269Orientation.signs 2 0x40313210))).map Grid.toRows)
private def box12269_4_gram0_run0 : Option (Grid 12) := box12269_4_gram0_run0Rows.map Grid.ofRows
private theorem box12269_4_gram0_run0_eq : (box12269_4_start.bind (run row12269Orientation.signs 2 0x40313210)) = box12269_4_gram0_run0 := by decide +kernel

private theorem box12269_4_gram0_run : box12269_4_start.bind (run row12269Orientation.signs 2 0x40313210) = box12269_4_gram0_run0 :=
  box12269_4_gram0_run0_eq

private def box12269_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram0_run0 0 0 3 6 (111770001300543) false).map Grid.toRows)
private def box12269_4_gram0_left : Option (Grid 12) := box12269_4_gram0_leftRows.map Grid.ofRows
private theorem box12269_4_gram0_left_eq : splitChild? row12269Orientation.signs box12269_4_gram0_run0 0 0 3 6 (111770001300543) false = box12269_4_gram0_left := by decide +kernel

private def box12269_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram0_run0 0 0 3 6 (111770001300543) true).map Grid.toRows)
private def box12269_4_gram0_right : Option (Grid 12) := box12269_4_gram0_rightRows.map Grid.ofRows
private theorem box12269_4_gram0_right_eq : splitChild? row12269Orientation.signs box12269_4_gram0_run0 0 0 3 6 (111770001300543) true = box12269_4_gram0_right := by decide +kernel

private theorem box12269_4_gram1_run : box12269_4_gram0_left.bind (run row12269Orientation.signs 0 0x0) = box12269_4_gram0_left :=
  run_from_zero row12269Orientation.signs 0 box12269_4_gram0_left

private def box12269_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram0_left 0 0 2 8 (-84267444761792) false).map Grid.toRows)
private def box12269_4_gram1_left : Option (Grid 12) := box12269_4_gram1_leftRows.map Grid.ofRows
private theorem box12269_4_gram1_left_eq : splitChild? row12269Orientation.signs box12269_4_gram0_left 0 0 2 8 (-84267444761792) false = box12269_4_gram1_left := by decide +kernel

private def box12269_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram0_left 0 0 2 8 (-84267444761792) true).map Grid.toRows)
private def box12269_4_gram1_right : Option (Grid 12) := box12269_4_gram1_rightRows.map Grid.ofRows
private theorem box12269_4_gram1_right_eq : splitChild? row12269Orientation.signs box12269_4_gram0_left 0 0 2 8 (-84267444761792) true = box12269_4_gram1_right := by decide +kernel

private def box12269_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram1_left.bind (run row12269Orientation.signs 15 0x82b5b2856582b652a2b582b5b28582b5b28582b5b285658282b5b28582b5))).map Grid.toRows)
private def box12269_4_gram2_run0 : Option (Grid 12) := box12269_4_gram2_run0Rows.map Grid.ofRows
private theorem box12269_4_gram2_run0_eq : (box12269_4_gram1_left.bind (run row12269Orientation.signs 15 0x82b5b2856582b652a2b582b5b28582b5b28582b5b285658282b5b28582b5)) = box12269_4_gram2_run0 := by decide +kernel

private theorem box12269_4_gram2_run : box12269_4_gram1_left.bind (run row12269Orientation.signs 15 0x82b5b2856582b652a2b582b5b28582b5b28582b5b285658282b5b28582b5) = box12269_4_gram2_run0 :=
  box12269_4_gram2_run0_eq

private def box12269_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram2_run0 0 0 2 3 (80415805747463) false).map Grid.toRows)
private def box12269_4_gram2_left : Option (Grid 12) := box12269_4_gram2_leftRows.map Grid.ofRows
private theorem box12269_4_gram2_left_eq : splitChild? row12269Orientation.signs box12269_4_gram2_run0 0 0 2 3 (80415805747463) false = box12269_4_gram2_left := by decide +kernel

private def box12269_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram2_run0 0 0 2 3 (80415805747463) true).map Grid.toRows)
private def box12269_4_gram2_right : Option (Grid 12) := box12269_4_gram2_rightRows.map Grid.ofRows
private theorem box12269_4_gram2_right_eq : splitChild? row12269Orientation.signs box12269_4_gram2_run0 0 0 2 3 (80415805747463) true = box12269_4_gram2_right := by decide +kernel

private def box12269_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram2_left.bind (run row12269Orientation.signs 8 0x6082605286b250b2b082b632b083b382))).map Grid.toRows)
private def box12269_4_gram3_run0 : Option (Grid 12) := box12269_4_gram3_run0Rows.map Grid.ofRows
private theorem box12269_4_gram3_run0_eq : (box12269_4_gram2_left.bind (run row12269Orientation.signs 8 0x6082605286b250b2b082b632b083b382)) = box12269_4_gram3_run0 := by decide +kernel

private theorem box12269_4_gram3_run : box12269_4_gram2_left.bind (run row12269Orientation.signs 8 0x6082605286b250b2b082b632b083b382) = box12269_4_gram3_run0 :=
  box12269_4_gram3_run0_eq

private def box12269_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram3_run0 0 0 3 6 (64328940912700) false).map Grid.toRows)
private def box12269_4_gram3_left : Option (Grid 12) := box12269_4_gram3_leftRows.map Grid.ofRows
private theorem box12269_4_gram3_left_eq : splitChild? row12269Orientation.signs box12269_4_gram3_run0 0 0 3 6 (64328940912700) false = box12269_4_gram3_left := by decide +kernel

private def box12269_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram3_run0 0 0 3 6 (64328940912700) true).map Grid.toRows)
private def box12269_4_gram3_right : Option (Grid 12) := box12269_4_gram3_rightRows.map Grid.ofRows
private theorem box12269_4_gram3_right_eq : splitChild? row12269Orientation.signs box12269_4_gram3_run0 0 0 3 6 (64328940912700) true = box12269_4_gram3_right := by decide +kernel

private def box12269_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram3_left.bind (run row12269Orientation.signs 24 0xa273a2637263a3b263b2b382b362a3b7b6a7a2767263b732a67161307296b38692863286638260828632328686b2b632))).map Grid.toRows)
private def box12269_4_gram4_run0 : Option (Grid 12) := box12269_4_gram4_run0Rows.map Grid.ofRows
private theorem box12269_4_gram4_run0_eq : (box12269_4_gram3_left.bind (run row12269Orientation.signs 24 0xa273a2637263a3b263b2b382b362a3b7b6a7a2767263b732a67161307296b38692863286638260828632328686b2b632)) = box12269_4_gram4_run0 := by decide +kernel

private theorem box12269_4_gram4_run : box12269_4_gram3_left.bind (run row12269Orientation.signs 24 0xa273a2637263a3b263b2b382b362a3b7b6a7a2767263b732a67161307296b38692863286638260828632328686b2b632) = box12269_4_gram4_run0 :=
  box12269_4_gram4_run0_eq

def box12269_4_gram4 : Tree 12 := .close 24 0xa273a2637263a3b263b2b382b362a3b7b6a7a2767263b732a67161307296b38692863286638260828632328686b2b632
private theorem box12269_4_gram4_checked : box12269_4_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box12269_4_gram4_run (by decide +kernel)

private def box12269_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram3_right.bind (run row12269Orientation.signs 4 0x63b2b68286323260))).map Grid.toRows)
private def box12269_4_gram5_run0 : Option (Grid 12) := box12269_4_gram5_run0Rows.map Grid.ofRows
private theorem box12269_4_gram5_run0_eq : (box12269_4_gram3_right.bind (run row12269Orientation.signs 4 0x63b2b68286323260)) = box12269_4_gram5_run0 := by decide +kernel

private theorem box12269_4_gram5_run : box12269_4_gram3_right.bind (run row12269Orientation.signs 4 0x63b2b68286323260) = box12269_4_gram5_run0 :=
  box12269_4_gram5_run0_eq

def box12269_4_gram5 : Tree 12 := .close 4 0x63b2b68286323260
private theorem box12269_4_gram5_checked : box12269_4_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box12269_4_gram5_run (by decide +kernel)

def box12269_4_gram3 : Tree 12 := .split 8 0x6082605286b250b2b082b632b083b382 3 6 (64328940912700) box12269_4_gram4 box12269_4_gram5
private theorem box12269_4_gram3_checked : box12269_4_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_4_gram3_run box12269_4_gram3_left_eq box12269_4_gram3_right_eq box12269_4_gram4_checked box12269_4_gram5_checked

private def box12269_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram2_right.bind (run row12269Orientation.signs 32 0x2130b1204210321064b9b6a75382b082b65265328032a671b72121303210213032105382b1828132613221303210b02121303210b1828132613021303210b183b382813260322130))).map Grid.toRows)
private def box12269_4_gram6_run0 : Option (Grid 12) := box12269_4_gram6_run0Rows.map Grid.ofRows
private theorem box12269_4_gram6_run0_eq : (box12269_4_gram2_right.bind (run row12269Orientation.signs 32 0x2130b1204210321064b9b6a75382b082b65265328032a671b72121303210213032105382b1828132613221303210b02121303210b1828132613021303210b183b382813260322130)) = box12269_4_gram6_run0 := by decide +kernel

private def box12269_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram6_run0.bind (run row12269Orientation.signs 4 0x2130b12042103210))).map Grid.toRows)
private def box12269_4_gram6_run32 : Option (Grid 12) := box12269_4_gram6_run32Rows.map Grid.ofRows
private theorem box12269_4_gram6_run32_eq : (box12269_4_gram6_run0.bind (run row12269Orientation.signs 4 0x2130b12042103210)) = box12269_4_gram6_run32 := by decide +kernel

private theorem box12269_4_gram6_run : box12269_4_gram2_right.bind (run row12269Orientation.signs 36 0x2130b1204210321064b9b6a75382b082b65265328032a671b72121303210213032105382b1828132613221303210b02121303210b1828132613021303210b183b382813260322130) = box12269_4_gram6_run32 :=
  run_from_eq row12269Orientation.signs 32 4 0x2130b1204210321064b9b6a75382b082b65265328032a671b72121303210213032105382b1828132613221303210b02121303210b1828132613021303210b183b382813260322130 box12269_4_gram6_run0_eq (box12269_4_gram6_run32_eq)

private def box12269_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram6_run32 0 0 3 6 (64837470614226) false).map Grid.toRows)
private def box12269_4_gram6_left : Option (Grid 12) := box12269_4_gram6_leftRows.map Grid.ofRows
private theorem box12269_4_gram6_left_eq : splitChild? row12269Orientation.signs box12269_4_gram6_run32 0 0 3 6 (64837470614226) false = box12269_4_gram6_left := by decide +kernel

private def box12269_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram6_run32 0 0 3 6 (64837470614226) true).map Grid.toRows)
private def box12269_4_gram6_right : Option (Grid 12) := box12269_4_gram6_rightRows.map Grid.ofRows
private theorem box12269_4_gram6_right_eq : splitChild? row12269Orientation.signs box12269_4_gram6_run32 0 0 3 6 (64837470614226) true = box12269_4_gram6_right := by decide +kernel

private def box12269_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram6_left.bind (run row12269Orientation.signs 18 0xb6a7b762b132b6a7b762b362b6a7b762b6a7b762b6a7b762b6a7a276a671b72172636132))).map Grid.toRows)
private def box12269_4_gram7_run0 : Option (Grid 12) := box12269_4_gram7_run0Rows.map Grid.ofRows
private theorem box12269_4_gram7_run0_eq : (box12269_4_gram6_left.bind (run row12269Orientation.signs 18 0xb6a7b762b132b6a7b762b362b6a7b762b6a7b762b6a7b762b6a7a276a671b72172636132)) = box12269_4_gram7_run0 := by decide +kernel

private theorem box12269_4_gram7_run : box12269_4_gram6_left.bind (run row12269Orientation.signs 18 0xb6a7b762b132b6a7b762b362b6a7b762b6a7b762b6a7b762b6a7a276a671b72172636132) = box12269_4_gram7_run0 :=
  box12269_4_gram7_run0_eq

private def box12269_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram7_run0 0 0 3 6 (41371205271068) false).map Grid.toRows)
private def box12269_4_gram7_left : Option (Grid 12) := box12269_4_gram7_leftRows.map Grid.ofRows
private theorem box12269_4_gram7_left_eq : splitChild? row12269Orientation.signs box12269_4_gram7_run0 0 0 3 6 (41371205271068) false = box12269_4_gram7_left := by decide +kernel

private def box12269_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram7_run0 0 0 3 6 (41371205271068) true).map Grid.toRows)
private def box12269_4_gram7_right : Option (Grid 12) := box12269_4_gram7_rightRows.map Grid.ofRows
private theorem box12269_4_gram7_right_eq : splitChild? row12269Orientation.signs box12269_4_gram7_run0 0 0 3 6 (41371205271068) true = box12269_4_gram7_right := by decide +kernel

private def box12269_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram7_left.bind (run row12269Orientation.signs 32 0xb2a1a271a24142baa276b1a4a194a1b2b132a671a941b4214296a276a194a1b291b2b362a67164b9b6a7a276a1b2a671a271b721b421429692767263613292b1))).map Grid.toRows)
private def box12269_4_gram8_run0 : Option (Grid 12) := box12269_4_gram8_run0Rows.map Grid.ofRows
private theorem box12269_4_gram8_run0_eq : (box12269_4_gram7_left.bind (run row12269Orientation.signs 32 0xb2a1a271a24142baa276b1a4a194a1b2b132a671a941b4214296a276a194a1b291b2b362a67164b9b6a7a276a1b2a671a271b721b421429692767263613292b1)) = box12269_4_gram8_run0 := by decide +kernel

private theorem box12269_4_gram8_run : box12269_4_gram7_left.bind (run row12269Orientation.signs 32 0xb2a1a271a24142baa276b1a4a194a1b2b132a671a941b4214296a276a194a1b291b2b362a67164b9b6a7a276a1b2a671a271b721b421429692767263613292b1) = box12269_4_gram8_run0 :=
  box12269_4_gram8_run0_eq

def box12269_4_gram8 : Tree 12 := .close 32 0xb2a1a271a24142baa276b1a4a194a1b2b132a671a941b4214296a276a194a1b291b2b362a67164b9b6a7a276a1b2a671a271b721b421429692767263613292b1
private theorem box12269_4_gram8_checked : box12269_4_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box12269_4_gram8_run (by decide +kernel)

private def box12269_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram7_right.bind (run row12269Orientation.signs 29 0x6198819691a4a19486b2a1b291b281b261b2b172b132713292b1a271b6a7a276a194b1837263a1b291b2b762b362b162b65286526532613292b1))).map Grid.toRows)
private def box12269_4_gram9_run0 : Option (Grid 12) := box12269_4_gram9_run0Rows.map Grid.ofRows
private theorem box12269_4_gram9_run0_eq : (box12269_4_gram7_right.bind (run row12269Orientation.signs 29 0x6198819691a4a19486b2a1b291b281b261b2b172b132713292b1a271b6a7a276a194b1837263a1b291b2b762b362b162b65286526532613292b1)) = box12269_4_gram9_run0 := by decide +kernel

private theorem box12269_4_gram9_run : box12269_4_gram7_right.bind (run row12269Orientation.signs 29 0x6198819691a4a19486b2a1b291b281b261b2b172b132713292b1a271b6a7a276a194b1837263a1b291b2b762b362b162b65286526532613292b1) = box12269_4_gram9_run0 :=
  box12269_4_gram9_run0_eq

def box12269_4_gram9 : Tree 12 := .close 29 0x6198819691a4a19486b2a1b291b281b261b2b172b132713292b1a271b6a7a276a194b1837263a1b291b2b762b362b162b65286526532613292b1
private theorem box12269_4_gram9_checked : box12269_4_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box12269_4_gram9_run (by decide +kernel)

def box12269_4_gram7 : Tree 12 := .split 18 0xb6a7b762b132b6a7b762b362b6a7b762b6a7b762b6a7b762b6a7a276a671b72172636132 3 6 (41371205271068) box12269_4_gram8 box12269_4_gram9
private theorem box12269_4_gram7_checked : box12269_4_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box12269_4_gram7_run box12269_4_gram7_left_eq box12269_4_gram7_right_eq box12269_4_gram8_checked box12269_4_gram9_checked

private def box12269_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram6_right.bind (run row12269Orientation.signs 18 0xa362a2b1a271a32172b8a194a1b291b2b172b132713292b172b1b7218721a2767263b362))).map Grid.toRows)
private def box12269_4_gram10_run0 : Option (Grid 12) := box12269_4_gram10_run0Rows.map Grid.ofRows
private theorem box12269_4_gram10_run0_eq : (box12269_4_gram6_right.bind (run row12269Orientation.signs 18 0xa362a2b1a271a32172b8a194a1b291b2b172b132713292b172b1b7218721a2767263b362)) = box12269_4_gram10_run0 := by decide +kernel

private theorem box12269_4_gram10_run : box12269_4_gram6_right.bind (run row12269Orientation.signs 18 0xa362a2b1a271a32172b8a194a1b291b2b172b132713292b172b1b7218721a2767263b362) = box12269_4_gram10_run0 :=
  box12269_4_gram10_run0_eq

def box12269_4_gram10 : Tree 12 := .close 18 0xa362a2b1a271a32172b8a194a1b291b2b172b132713292b172b1b7218721a2767263b362
private theorem box12269_4_gram10_checked : box12269_4_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box12269_4_gram10_run (by decide +kernel)

def box12269_4_gram6 : Tree 12 := .split 36 0x2130b1204210321064b9b6a75382b082b65265328032a671b72121303210213032105382b1828132613221303210b02121303210b1828132613021303210b183b382813260322130 3 6 (64837470614226) box12269_4_gram7 box12269_4_gram10
private theorem box12269_4_gram6_checked : box12269_4_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12269_4_gram6_run box12269_4_gram6_left_eq box12269_4_gram6_right_eq box12269_4_gram7_checked box12269_4_gram10_checked

def box12269_4_gram2 : Tree 12 := .split 15 0x82b5b2856582b652a2b582b5b28582b5b28582b5b285658282b5b28582b5 2 3 (80415805747463) box12269_4_gram3 box12269_4_gram6
private theorem box12269_4_gram2_checked : box12269_4_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_4_gram2_run box12269_4_gram2_left_eq box12269_4_gram2_right_eq box12269_4_gram3_checked box12269_4_gram6_checked

private def box12269_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram1_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_4_gram11_run0 : Option (Grid 12) := box12269_4_gram11_run0Rows.map Grid.ofRows
private theorem box12269_4_gram11_run0_eq : (box12269_4_gram1_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_4_gram11_run0 := by decide +kernel

private theorem box12269_4_gram11_run : box12269_4_gram1_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_4_gram11_run0 :=
  box12269_4_gram11_run0_eq

private def box12269_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram11_run0 0 0 2 3 (84267444142883) false).map Grid.toRows)
private def box12269_4_gram11_left : Option (Grid 12) := box12269_4_gram11_leftRows.map Grid.ofRows
private theorem box12269_4_gram11_left_eq : splitChild? row12269Orientation.signs box12269_4_gram11_run0 0 0 2 3 (84267444142883) false = box12269_4_gram11_left := by decide +kernel

private def box12269_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram11_run0 0 0 2 3 (84267444142883) true).map Grid.toRows)
private def box12269_4_gram11_right : Option (Grid 12) := box12269_4_gram11_rightRows.map Grid.ofRows
private theorem box12269_4_gram11_right_eq : splitChild? row12269Orientation.signs box12269_4_gram11_run0 0 0 2 3 (84267444142883) true = box12269_4_gram11_right := by decide +kernel

private def box12269_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram11_left.bind (run row12269Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12269_4_gram12_run0 : Option (Grid 12) := box12269_4_gram12_run0Rows.map Grid.ofRows
private theorem box12269_4_gram12_run0_eq : (box12269_4_gram11_left.bind (run row12269Orientation.signs 1 0x2130)) = box12269_4_gram12_run0 := by decide +kernel

private theorem box12269_4_gram12_run : box12269_4_gram11_left.bind (run row12269Orientation.signs 1 0x2130) = box12269_4_gram12_run0 :=
  box12269_4_gram12_run0_eq

private def box12269_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram12_run0 0 0 3 6 (64837470614226) false).map Grid.toRows)
private def box12269_4_gram12_left : Option (Grid 12) := box12269_4_gram12_leftRows.map Grid.ofRows
private theorem box12269_4_gram12_left_eq : splitChild? row12269Orientation.signs box12269_4_gram12_run0 0 0 3 6 (64837470614226) false = box12269_4_gram12_left := by decide +kernel

private def box12269_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram12_run0 0 0 3 6 (64837470614226) true).map Grid.toRows)
private def box12269_4_gram12_right : Option (Grid 12) := box12269_4_gram12_rightRows.map Grid.ofRows
private theorem box12269_4_gram12_right_eq : splitChild? row12269Orientation.signs box12269_4_gram12_run0 0 0 3 6 (64837470614226) true = box12269_4_gram12_right := by decide +kernel

private def box12269_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram12_left.bind (run row12269Orientation.signs 12 0x608286526532613051203286826350636082865265326032))).map Grid.toRows)
private def box12269_4_gram13_run0 : Option (Grid 12) := box12269_4_gram13_run0Rows.map Grid.ofRows
private theorem box12269_4_gram13_run0_eq : (box12269_4_gram12_left.bind (run row12269Orientation.signs 12 0x608286526532613051203286826350636082865265326032)) = box12269_4_gram13_run0 := by decide +kernel

private theorem box12269_4_gram13_run : box12269_4_gram12_left.bind (run row12269Orientation.signs 12 0x608286526532613051203286826350636082865265326032) = box12269_4_gram13_run0 :=
  box12269_4_gram13_run0_eq

private def box12269_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram13_run0 0 0 2 3 (57040856032058) false).map Grid.toRows)
private def box12269_4_gram13_left : Option (Grid 12) := box12269_4_gram13_leftRows.map Grid.ofRows
private theorem box12269_4_gram13_left_eq : splitChild? row12269Orientation.signs box12269_4_gram13_run0 0 0 2 3 (57040856032058) false = box12269_4_gram13_left := by decide +kernel

private def box12269_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram13_run0 0 0 2 3 (57040856032058) true).map Grid.toRows)
private def box12269_4_gram13_right : Option (Grid 12) := box12269_4_gram13_rightRows.map Grid.ofRows
private theorem box12269_4_gram13_right_eq : splitChild? row12269Orientation.signs box12269_4_gram13_run0 0 0 2 3 (57040856032058) true = box12269_4_gram13_right := by decide +kernel

private def box12269_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram13_left.bind (run row12269Orientation.signs 2 0x86326320))).map Grid.toRows)
private def box12269_4_gram14_run0 : Option (Grid 12) := box12269_4_gram14_run0Rows.map Grid.ofRows
private theorem box12269_4_gram14_run0_eq : (box12269_4_gram13_left.bind (run row12269Orientation.signs 2 0x86326320)) = box12269_4_gram14_run0 := by decide +kernel

private theorem box12269_4_gram14_run : box12269_4_gram13_left.bind (run row12269Orientation.signs 2 0x86326320) = box12269_4_gram14_run0 :=
  box12269_4_gram14_run0_eq

def box12269_4_gram14 : Tree 12 := .close 2 0x86326320
private theorem box12269_4_gram14_checked : box12269_4_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box12269_4_gram14_run (by decide +kernel)

private def box12269_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram13_right.bind (run row12269Orientation.signs 32 0x64326481428184318421432143ba64b9a3b64296a3769276b68392839763826372638163b6536382618286526532a67164b993b853b8b38692b3b653b382b3214210b386b685b2858263b1828652b1526532813251322130))).map Grid.toRows)
private def box12269_4_gram15_run0 : Option (Grid 12) := box12269_4_gram15_run0Rows.map Grid.ofRows
private theorem box12269_4_gram15_run0_eq : (box12269_4_gram13_right.bind (run row12269Orientation.signs 32 0x64326481428184318421432143ba64b9a3b64296a3769276b68392839763826372638163b6536382618286526532a67164b993b853b8b38692b3b653b382b3214210b386b685b2858263b1828652b1526532813251322130)) = box12269_4_gram15_run0 := by decide +kernel

private def box12269_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram15_run0.bind (run row12269Orientation.signs 12 0x64326481428184318421432143ba64b9a3b64296a3769276))).map Grid.toRows)
private def box12269_4_gram15_run32 : Option (Grid 12) := box12269_4_gram15_run32Rows.map Grid.ofRows
private theorem box12269_4_gram15_run32_eq : (box12269_4_gram15_run0.bind (run row12269Orientation.signs 12 0x64326481428184318421432143ba64b9a3b64296a3769276)) = box12269_4_gram15_run32 := by decide +kernel

private theorem box12269_4_gram15_run : box12269_4_gram13_right.bind (run row12269Orientation.signs 44 0x64326481428184318421432143ba64b9a3b64296a3769276b68392839763826372638163b6536382618286526532a67164b993b853b8b38692b3b653b382b3214210b386b685b2858263b1828652b1526532813251322130) = box12269_4_gram15_run32 :=
  run_from_eq row12269Orientation.signs 32 12 0x64326481428184318421432143ba64b9a3b64296a3769276b68392839763826372638163b6536382618286526532a67164b993b853b8b38692b3b653b382b3214210b386b685b2858263b1828652b1526532813251322130 box12269_4_gram15_run0_eq (box12269_4_gram15_run32_eq)

def box12269_4_gram15 : Tree 12 := .close 44 0x64326481428184318421432143ba64b9a3b64296a3769276b68392839763826372638163b6536382618286526532a67164b993b853b8b38692b3b653b382b3214210b386b685b2858263b1828652b1526532813251322130
private theorem box12269_4_gram15_checked : box12269_4_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box12269_4_gram15_run (by decide +kernel)

def box12269_4_gram13 : Tree 12 := .split 12 0x608286526532613051203286826350636082865265326032 2 3 (57040856032058) box12269_4_gram14 box12269_4_gram15
private theorem box12269_4_gram13_checked : box12269_4_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box12269_4_gram13_run box12269_4_gram13_left_eq box12269_4_gram13_right_eq box12269_4_gram14_checked box12269_4_gram15_checked

private def box12269_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram12_right.bind (run row12269Orientation.signs 2 0x72636032))).map Grid.toRows)
private def box12269_4_gram16_run0 : Option (Grid 12) := box12269_4_gram16_run0Rows.map Grid.ofRows
private theorem box12269_4_gram16_run0_eq : (box12269_4_gram12_right.bind (run row12269Orientation.signs 2 0x72636032)) = box12269_4_gram16_run0 := by decide +kernel

private theorem box12269_4_gram16_run : box12269_4_gram12_right.bind (run row12269Orientation.signs 2 0x72636032) = box12269_4_gram16_run0 :=
  box12269_4_gram16_run0_eq

private def box12269_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram16_run0 0 0 2 8 (-51086192344851) false).map Grid.toRows)
private def box12269_4_gram16_left : Option (Grid 12) := box12269_4_gram16_leftRows.map Grid.ofRows
private theorem box12269_4_gram16_left_eq : splitChild? row12269Orientation.signs box12269_4_gram16_run0 0 0 2 8 (-51086192344851) false = box12269_4_gram16_left := by decide +kernel

private def box12269_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram16_run0 0 0 2 8 (-51086192344851) true).map Grid.toRows)
private def box12269_4_gram16_right : Option (Grid 12) := box12269_4_gram16_rightRows.map Grid.ofRows
private theorem box12269_4_gram16_right_eq : splitChild? row12269Orientation.signs box12269_4_gram16_run0 0 0 2 8 (-51086192344851) true = box12269_4_gram16_right := by decide +kernel

private def box12269_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram16_left.bind (run row12269Orientation.signs 15 0x8632862063b832b8b38686b36052b632b62050b2b082b083b382b2856582))).map Grid.toRows)
private def box12269_4_gram17_run0 : Option (Grid 12) := box12269_4_gram17_run0Rows.map Grid.ofRows
private theorem box12269_4_gram17_run0_eq : (box12269_4_gram16_left.bind (run row12269Orientation.signs 15 0x8632862063b832b8b38686b36052b632b62050b2b082b083b382b2856582)) = box12269_4_gram17_run0 := by decide +kernel

private theorem box12269_4_gram17_run : box12269_4_gram16_left.bind (run row12269Orientation.signs 15 0x8632862063b832b8b38686b36052b632b62050b2b082b083b382b2856582) = box12269_4_gram17_run0 :=
  box12269_4_gram17_run0_eq

def box12269_4_gram17 : Tree 12 := .close 15 0x8632862063b832b8b38686b36052b632b62050b2b082b083b382b2856582
private theorem box12269_4_gram17_checked : box12269_4_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box12269_4_gram17_run (by decide +kernel)

private def box12269_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram16_right.bind (run row12269Orientation.signs 9 0x321032652183817287326532658287628620))).map Grid.toRows)
private def box12269_4_gram18_run0 : Option (Grid 12) := box12269_4_gram18_run0Rows.map Grid.ofRows
private theorem box12269_4_gram18_run0_eq : (box12269_4_gram16_right.bind (run row12269Orientation.signs 9 0x321032652183817287326532658287628620)) = box12269_4_gram18_run0 := by decide +kernel

private theorem box12269_4_gram18_run : box12269_4_gram16_right.bind (run row12269Orientation.signs 9 0x321032652183817287326532658287628620) = box12269_4_gram18_run0 :=
  box12269_4_gram18_run0_eq

def box12269_4_gram18 : Tree 12 := .close 9 0x321032652183817287326532658287628620
private theorem box12269_4_gram18_checked : box12269_4_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box12269_4_gram18_run (by decide +kernel)

def box12269_4_gram16 : Tree 12 := .split 2 0x72636032 2 8 (-51086192344851) box12269_4_gram17 box12269_4_gram18
private theorem box12269_4_gram16_checked : box12269_4_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box12269_4_gram16_run box12269_4_gram16_left_eq box12269_4_gram16_right_eq box12269_4_gram17_checked box12269_4_gram18_checked

def box12269_4_gram12 : Tree 12 := .split 1 0x2130 3 6 (64837470614226) box12269_4_gram13 box12269_4_gram16
private theorem box12269_4_gram12_checked : box12269_4_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box12269_4_gram12_run box12269_4_gram12_left_eq box12269_4_gram12_right_eq box12269_4_gram13_checked box12269_4_gram16_checked

private def box12269_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram11_right.bind (run row12269Orientation.signs 15 0x3210872121303210b1838132613260322130321021306120321060322130))).map Grid.toRows)
private def box12269_4_gram19_run0 : Option (Grid 12) := box12269_4_gram19_run0Rows.map Grid.ofRows
private theorem box12269_4_gram19_run0_eq : (box12269_4_gram11_right.bind (run row12269Orientation.signs 15 0x3210872121303210b1838132613260322130321021306120321060322130)) = box12269_4_gram19_run0 := by decide +kernel

private theorem box12269_4_gram19_run : box12269_4_gram11_right.bind (run row12269Orientation.signs 15 0x3210872121303210b1838132613260322130321021306120321060322130) = box12269_4_gram19_run0 :=
  box12269_4_gram19_run0_eq

private def box12269_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram19_run0 0 0 3 6 (64837470614226) false).map Grid.toRows)
private def box12269_4_gram19_left : Option (Grid 12) := box12269_4_gram19_leftRows.map Grid.ofRows
private theorem box12269_4_gram19_left_eq : splitChild? row12269Orientation.signs box12269_4_gram19_run0 0 0 3 6 (64837470614226) false = box12269_4_gram19_left := by decide +kernel

private def box12269_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram19_run0 0 0 3 6 (64837470614226) true).map Grid.toRows)
private def box12269_4_gram19_right : Option (Grid 12) := box12269_4_gram19_rightRows.map Grid.ofRows
private theorem box12269_4_gram19_right_eq : splitChild? row12269Orientation.signs box12269_4_gram19_run0 0 0 3 6 (64837470614226) true = box12269_4_gram19_right := by decide +kernel

private def box12269_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram19_left.bind (run row12269Orientation.signs 3 0x726386526532))).map Grid.toRows)
private def box12269_4_gram20_run0 : Option (Grid 12) := box12269_4_gram20_run0Rows.map Grid.ofRows
private theorem box12269_4_gram20_run0_eq : (box12269_4_gram19_left.bind (run row12269Orientation.signs 3 0x726386526532)) = box12269_4_gram20_run0 := by decide +kernel

private theorem box12269_4_gram20_run : box12269_4_gram19_left.bind (run row12269Orientation.signs 3 0x726386526532) = box12269_4_gram20_run0 :=
  box12269_4_gram20_run0_eq

private def box12269_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram20_run0 0 0 2 8 (-51086192344851) false).map Grid.toRows)
private def box12269_4_gram20_left : Option (Grid 12) := box12269_4_gram20_leftRows.map Grid.ofRows
private theorem box12269_4_gram20_left_eq : splitChild? row12269Orientation.signs box12269_4_gram20_run0 0 0 2 8 (-51086192344851) false = box12269_4_gram20_left := by decide +kernel

private def box12269_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram20_run0 0 0 2 8 (-51086192344851) true).map Grid.toRows)
private def box12269_4_gram20_right : Option (Grid 12) := box12269_4_gram20_rightRows.map Grid.ofRows
private theorem box12269_4_gram20_right_eq : splitChild? row12269Orientation.signs box12269_4_gram20_run0 0 0 2 8 (-51086192344851) true = box12269_4_gram20_right := by decide +kernel

private def box12269_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram20_left.bind (run row12269Orientation.signs 32 0xb3a7a3b6a6b3b362a3b7b6a7b762a671b6a7726363826182b7628632a6718621b6a7619491b26182b73264b9b38686b2b632b382a671b321b685b285b18261828132))).map Grid.toRows)
private def box12269_4_gram21_run0 : Option (Grid 12) := box12269_4_gram21_run0Rows.map Grid.ofRows
private theorem box12269_4_gram21_run0_eq : (box12269_4_gram20_left.bind (run row12269Orientation.signs 32 0xb3a7a3b6a6b3b362a3b7b6a7b762a671b6a7726363826182b7628632a6718621b6a7619491b26182b73264b9b38686b2b632b382a671b321b685b285b18261828132)) = box12269_4_gram21_run0 := by decide +kernel

private def box12269_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram21_run0.bind (run row12269Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12269_4_gram21_run32 : Option (Grid 12) := box12269_4_gram21_run32Rows.map Grid.ofRows
private theorem box12269_4_gram21_run32_eq : (box12269_4_gram21_run0.bind (run row12269Orientation.signs 1 0xb3a7)) = box12269_4_gram21_run32 := by decide +kernel

private theorem box12269_4_gram21_run : box12269_4_gram20_left.bind (run row12269Orientation.signs 33 0xb3a7a3b6a6b3b362a3b7b6a7b762a671b6a7726363826182b7628632a6718621b6a7619491b26182b73264b9b38686b2b632b382a671b321b685b285b18261828132) = box12269_4_gram21_run32 :=
  run_from_eq row12269Orientation.signs 32 1 0xb3a7a3b6a6b3b362a3b7b6a7b762a671b6a7726363826182b7628632a6718621b6a7619491b26182b73264b9b38686b2b632b382a671b321b685b285b18261828132 box12269_4_gram21_run0_eq (box12269_4_gram21_run32_eq)

def box12269_4_gram21 : Tree 12 := .close 33 0xb3a7a3b6a6b3b362a3b7b6a7b762a671b6a7726363826182b7628632a6718621b6a7619491b26182b73264b9b38686b2b632b382a671b321b685b285b18261828132
private theorem box12269_4_gram21_checked : box12269_4_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box12269_4_gram21_run (by decide +kernel)

private def box12269_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram20_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_4_gram22_run0 : Option (Grid 12) := box12269_4_gram22_run0Rows.map Grid.ofRows
private theorem box12269_4_gram22_run0_eq : (box12269_4_gram20_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_4_gram22_run0 := by decide +kernel

private theorem box12269_4_gram22_run : box12269_4_gram20_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_4_gram22_run0 :=
  box12269_4_gram22_run0_eq

def box12269_4_gram22 : Tree 12 := .close 2 0x86528632
private theorem box12269_4_gram22_checked : box12269_4_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box12269_4_gram22_run (by decide +kernel)

def box12269_4_gram20 : Tree 12 := .split 3 0x726386526532 2 8 (-51086192344851) box12269_4_gram21 box12269_4_gram22
private theorem box12269_4_gram20_checked : box12269_4_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box12269_4_gram20_run box12269_4_gram20_left_eq box12269_4_gram20_right_eq box12269_4_gram21_checked box12269_4_gram22_checked

private def box12269_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram19_right.bind (run row12269Orientation.signs 9 0x862161838273726381628632613286316130))).map Grid.toRows)
private def box12269_4_gram23_run0 : Option (Grid 12) := box12269_4_gram23_run0Rows.map Grid.ofRows
private theorem box12269_4_gram23_run0_eq : (box12269_4_gram19_right.bind (run row12269Orientation.signs 9 0x862161838273726381628632613286316130)) = box12269_4_gram23_run0 := by decide +kernel

private theorem box12269_4_gram23_run : box12269_4_gram19_right.bind (run row12269Orientation.signs 9 0x862161838273726381628632613286316130) = box12269_4_gram23_run0 :=
  box12269_4_gram23_run0_eq

def box12269_4_gram23 : Tree 12 := .close 9 0x862161838273726381628632613286316130
private theorem box12269_4_gram23_checked : box12269_4_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box12269_4_gram23_run (by decide +kernel)

def box12269_4_gram19 : Tree 12 := .split 15 0x3210872121303210b1838132613260322130321021306120321060322130 3 6 (64837470614226) box12269_4_gram20 box12269_4_gram23
private theorem box12269_4_gram19_checked : box12269_4_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box12269_4_gram19_run box12269_4_gram19_left_eq box12269_4_gram19_right_eq box12269_4_gram20_checked box12269_4_gram23_checked

def box12269_4_gram11 : Tree 12 := .split 1 0xb285 2 3 (84267444142883) box12269_4_gram12 box12269_4_gram19
private theorem box12269_4_gram11_checked : box12269_4_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_4_gram11_run box12269_4_gram11_left_eq box12269_4_gram11_right_eq box12269_4_gram12_checked box12269_4_gram19_checked

def box12269_4_gram1 : Tree 12 := .split 0 0x0 2 8 (-84267444761792) box12269_4_gram2 box12269_4_gram11
private theorem box12269_4_gram1_checked : box12269_4_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_4_gram1_run box12269_4_gram1_left_eq box12269_4_gram1_right_eq box12269_4_gram2_checked box12269_4_gram11_checked

private def box12269_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_4_gram24_run0 : Option (Grid 12) := box12269_4_gram24_run0Rows.map Grid.ofRows
private theorem box12269_4_gram24_run0_eq : (box12269_4_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_4_gram24_run0 := by decide +kernel

private theorem box12269_4_gram24_run : box12269_4_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_4_gram24_run0 :=
  box12269_4_gram24_run0_eq

private def box12269_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram24_run0 0 0 2 8 (-84267444761792) false).map Grid.toRows)
private def box12269_4_gram24_left : Option (Grid 12) := box12269_4_gram24_leftRows.map Grid.ofRows
private theorem box12269_4_gram24_left_eq : splitChild? row12269Orientation.signs box12269_4_gram24_run0 0 0 2 8 (-84267444761792) false = box12269_4_gram24_left := by decide +kernel

private def box12269_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram24_run0 0 0 2 8 (-84267444761792) true).map Grid.toRows)
private def box12269_4_gram24_right : Option (Grid 12) := box12269_4_gram24_rightRows.map Grid.ofRows
private theorem box12269_4_gram24_right_eq : splitChild? row12269Orientation.signs box12269_4_gram24_run0 0 0 2 8 (-84267444761792) true = box12269_4_gram24_right := by decide +kernel

private def box12269_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram24_left.bind (run row12269Orientation.signs 8 0x82b5b285b65282b5b285658282b5b285))).map Grid.toRows)
private def box12269_4_gram25_run0 : Option (Grid 12) := box12269_4_gram25_run0Rows.map Grid.ofRows
private theorem box12269_4_gram25_run0_eq : (box12269_4_gram24_left.bind (run row12269Orientation.signs 8 0x82b5b285b65282b5b285658282b5b285)) = box12269_4_gram25_run0 := by decide +kernel

private theorem box12269_4_gram25_run : box12269_4_gram24_left.bind (run row12269Orientation.signs 8 0x82b5b285b65282b5b285658282b5b285) = box12269_4_gram25_run0 :=
  box12269_4_gram25_run0_eq

private def box12269_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram25_run0 0 0 2 3 (80415805747463) false).map Grid.toRows)
private def box12269_4_gram25_left : Option (Grid 12) := box12269_4_gram25_leftRows.map Grid.ofRows
private theorem box12269_4_gram25_left_eq : splitChild? row12269Orientation.signs box12269_4_gram25_run0 0 0 2 3 (80415805747463) false = box12269_4_gram25_left := by decide +kernel

private def box12269_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram25_run0 0 0 2 3 (80415805747463) true).map Grid.toRows)
private def box12269_4_gram25_right : Option (Grid 12) := box12269_4_gram25_rightRows.map Grid.ofRows
private theorem box12269_4_gram25_right_eq : splitChild? row12269Orientation.signs box12269_4_gram25_run0 0 0 2 3 (80415805747463) true = box12269_4_gram25_right := by decide +kernel

private def box12269_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram25_left.bind (run row12269Orientation.signs 14 0x906393b263b2b63263b83298b38692b3b68393b2b682b38293628632))).map Grid.toRows)
private def box12269_4_gram26_run0 : Option (Grid 12) := box12269_4_gram26_run0Rows.map Grid.ofRows
private theorem box12269_4_gram26_run0_eq : (box12269_4_gram25_left.bind (run row12269Orientation.signs 14 0x906393b263b2b63263b83298b38692b3b68393b2b682b38293628632)) = box12269_4_gram26_run0 := by decide +kernel

private theorem box12269_4_gram26_run : box12269_4_gram25_left.bind (run row12269Orientation.signs 14 0x906393b263b2b63263b83298b38692b3b68393b2b682b38293628632) = box12269_4_gram26_run0 :=
  box12269_4_gram26_run0_eq

def box12269_4_gram26 : Tree 12 := .close 14 0x906393b263b2b63263b83298b38692b3b68393b2b682b38293628632
private theorem box12269_4_gram26_checked : box12269_4_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box12269_4_gram26_run (by decide +kernel)

private def box12269_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram25_right.bind (run row12269Orientation.signs 13 0x327672b1b182816286326132213061203210b183b38281322130))).map Grid.toRows)
private def box12269_4_gram27_run0 : Option (Grid 12) := box12269_4_gram27_run0Rows.map Grid.ofRows
private theorem box12269_4_gram27_run0_eq : (box12269_4_gram25_right.bind (run row12269Orientation.signs 13 0x327672b1b182816286326132213061203210b183b38281322130)) = box12269_4_gram27_run0 := by decide +kernel

private theorem box12269_4_gram27_run : box12269_4_gram25_right.bind (run row12269Orientation.signs 13 0x327672b1b182816286326132213061203210b183b38281322130) = box12269_4_gram27_run0 :=
  box12269_4_gram27_run0_eq

def box12269_4_gram27 : Tree 12 := .close 13 0x327672b1b182816286326132213061203210b183b38281322130
private theorem box12269_4_gram27_checked : box12269_4_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box12269_4_gram27_run (by decide +kernel)

def box12269_4_gram25 : Tree 12 := .split 8 0x82b5b285b65282b5b285658282b5b285 2 3 (80415805747463) box12269_4_gram26 box12269_4_gram27
private theorem box12269_4_gram25_checked : box12269_4_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box12269_4_gram25_run box12269_4_gram25_left_eq box12269_4_gram25_right_eq box12269_4_gram26_checked box12269_4_gram27_checked

private theorem box12269_4_gram28_run : box12269_4_gram24_right.bind (run row12269Orientation.signs 0 0x0) = box12269_4_gram24_right :=
  run_from_zero row12269Orientation.signs 0 box12269_4_gram24_right

private def box12269_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram24_right 0 0 2 3 (84267444142883) false).map Grid.toRows)
private def box12269_4_gram28_left : Option (Grid 12) := box12269_4_gram28_leftRows.map Grid.ofRows
private theorem box12269_4_gram28_left_eq : splitChild? row12269Orientation.signs box12269_4_gram24_right 0 0 2 3 (84267444142883) false = box12269_4_gram28_left := by decide +kernel

private def box12269_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram24_right 0 0 2 3 (84267444142883) true).map Grid.toRows)
private def box12269_4_gram28_right : Option (Grid 12) := box12269_4_gram28_rightRows.map Grid.ofRows
private theorem box12269_4_gram28_right_eq : splitChild? row12269Orientation.signs box12269_4_gram24_right 0 0 2 3 (84267444142883) true = box12269_4_gram28_right := by decide +kernel

private def box12269_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram28_left.bind (run row12269Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12269_4_gram29_run0 : Option (Grid 12) := box12269_4_gram29_run0Rows.map Grid.ofRows
private theorem box12269_4_gram29_run0_eq : (box12269_4_gram28_left.bind (run row12269Orientation.signs 1 0x6032)) = box12269_4_gram29_run0 := by decide +kernel

private theorem box12269_4_gram29_run : box12269_4_gram28_left.bind (run row12269Orientation.signs 1 0x6032) = box12269_4_gram29_run0 :=
  box12269_4_gram29_run0_eq

private def box12269_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram29_run0 0 0 3 6 (158702531986860) false).map Grid.toRows)
private def box12269_4_gram29_left : Option (Grid 12) := box12269_4_gram29_leftRows.map Grid.ofRows
private theorem box12269_4_gram29_left_eq : splitChild? row12269Orientation.signs box12269_4_gram29_run0 0 0 3 6 (158702531986860) false = box12269_4_gram29_left := by decide +kernel

private def box12269_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram29_run0 0 0 3 6 (158702531986860) true).map Grid.toRows)
private def box12269_4_gram29_right : Option (Grid 12) := box12269_4_gram29_rightRows.map Grid.ofRows
private theorem box12269_4_gram29_right_eq : splitChild? row12269Orientation.signs box12269_4_gram29_run0 0 0 3 6 (158702531986860) true = box12269_4_gram29_right := by decide +kernel

private theorem box12269_4_gram30_run : box12269_4_gram29_left.bind (run row12269Orientation.signs 0 0x0) = box12269_4_gram29_left :=
  run_from_zero row12269Orientation.signs 0 box12269_4_gram29_left

private def box12269_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram29_left 0 0 2 8 (-51086192344851) false).map Grid.toRows)
private def box12269_4_gram30_left : Option (Grid 12) := box12269_4_gram30_leftRows.map Grid.ofRows
private theorem box12269_4_gram30_left_eq : splitChild? row12269Orientation.signs box12269_4_gram29_left 0 0 2 8 (-51086192344851) false = box12269_4_gram30_left := by decide +kernel

private def box12269_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_4_gram29_left 0 0 2 8 (-51086192344851) true).map Grid.toRows)
private def box12269_4_gram30_right : Option (Grid 12) := box12269_4_gram30_rightRows.map Grid.ofRows
private theorem box12269_4_gram30_right_eq : splitChild? row12269Orientation.signs box12269_4_gram29_left 0 0 2 8 (-51086192344851) true = box12269_4_gram30_right := by decide +kernel

private def box12269_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram30_left.bind (run row12269Orientation.signs 9 0x906393b232b6b683b382b652b28565828632))).map Grid.toRows)
private def box12269_4_gram31_run0 : Option (Grid 12) := box12269_4_gram31_run0Rows.map Grid.ofRows
private theorem box12269_4_gram31_run0_eq : (box12269_4_gram30_left.bind (run row12269Orientation.signs 9 0x906393b232b6b683b382b652b28565828632)) = box12269_4_gram31_run0 := by decide +kernel

private theorem box12269_4_gram31_run : box12269_4_gram30_left.bind (run row12269Orientation.signs 9 0x906393b232b6b683b382b652b28565828632) = box12269_4_gram31_run0 :=
  box12269_4_gram31_run0_eq

def box12269_4_gram31 : Tree 12 := .close 9 0x906393b232b6b683b382b652b28565828632
private theorem box12269_4_gram31_checked : box12269_4_gram31.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box12269_4_gram31_run (by decide +kernel)

private def box12269_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram30_right.bind (run row12269Orientation.signs 2 0x80638620))).map Grid.toRows)
private def box12269_4_gram32_run0 : Option (Grid 12) := box12269_4_gram32_run0Rows.map Grid.ofRows
private theorem box12269_4_gram32_run0_eq : (box12269_4_gram30_right.bind (run row12269Orientation.signs 2 0x80638620)) = box12269_4_gram32_run0 := by decide +kernel

private theorem box12269_4_gram32_run : box12269_4_gram30_right.bind (run row12269Orientation.signs 2 0x80638620) = box12269_4_gram32_run0 :=
  box12269_4_gram32_run0_eq

def box12269_4_gram32 : Tree 12 := .close 2 0x80638620
private theorem box12269_4_gram32_checked : box12269_4_gram32.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box12269_4_gram32_run (by decide +kernel)

def box12269_4_gram30 : Tree 12 := .split 0 0x0 2 8 (-51086192344851) box12269_4_gram31 box12269_4_gram32
private theorem box12269_4_gram30_checked : box12269_4_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box12269_4_gram30_run box12269_4_gram30_left_eq box12269_4_gram30_right_eq box12269_4_gram31_checked box12269_4_gram32_checked

private def box12269_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram29_right.bind (run row12269Orientation.signs 6 0x863086206082806286326032))).map Grid.toRows)
private def box12269_4_gram33_run0 : Option (Grid 12) := box12269_4_gram33_run0Rows.map Grid.ofRows
private theorem box12269_4_gram33_run0_eq : (box12269_4_gram29_right.bind (run row12269Orientation.signs 6 0x863086206082806286326032)) = box12269_4_gram33_run0 := by decide +kernel

private theorem box12269_4_gram33_run : box12269_4_gram29_right.bind (run row12269Orientation.signs 6 0x863086206082806286326032) = box12269_4_gram33_run0 :=
  box12269_4_gram33_run0_eq

def box12269_4_gram33 : Tree 12 := .close 6 0x863086206082806286326032
private theorem box12269_4_gram33_checked : box12269_4_gram33.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box12269_4_gram33_run (by decide +kernel)

def box12269_4_gram29 : Tree 12 := .split 1 0x6032 3 6 (158702531986860) box12269_4_gram30 box12269_4_gram33
private theorem box12269_4_gram29_checked : box12269_4_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box12269_4_gram29_run box12269_4_gram29_left_eq box12269_4_gram29_right_eq box12269_4_gram30_checked box12269_4_gram33_checked

private def box12269_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_4_gram28_right.bind (run row12269Orientation.signs 14 0x82618631823161838162863281326132213061203210213032102130))).map Grid.toRows)
private def box12269_4_gram34_run0 : Option (Grid 12) := box12269_4_gram34_run0Rows.map Grid.ofRows
private theorem box12269_4_gram34_run0_eq : (box12269_4_gram28_right.bind (run row12269Orientation.signs 14 0x82618631823161838162863281326132213061203210213032102130)) = box12269_4_gram34_run0 := by decide +kernel

private theorem box12269_4_gram34_run : box12269_4_gram28_right.bind (run row12269Orientation.signs 14 0x82618631823161838162863281326132213061203210213032102130) = box12269_4_gram34_run0 :=
  box12269_4_gram34_run0_eq

def box12269_4_gram34 : Tree 12 := .close 14 0x82618631823161838162863281326132213061203210213032102130
private theorem box12269_4_gram34_checked : box12269_4_gram34.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box12269_4_gram34_run (by decide +kernel)

def box12269_4_gram28 : Tree 12 := .split 0 0x0 2 3 (84267444142883) box12269_4_gram29 box12269_4_gram34
private theorem box12269_4_gram28_checked : box12269_4_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box12269_4_gram28_run box12269_4_gram28_left_eq box12269_4_gram28_right_eq box12269_4_gram29_checked box12269_4_gram34_checked

def box12269_4_gram24 : Tree 12 := .split 1 0x8673 2 8 (-84267444761792) box12269_4_gram25 box12269_4_gram28
private theorem box12269_4_gram24_checked : box12269_4_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_4_gram24_run box12269_4_gram24_left_eq box12269_4_gram24_right_eq box12269_4_gram25_checked box12269_4_gram28_checked

def box12269_4_gram0 : Tree 12 := .split 2 0x40313210 3 6 (111770001300543) box12269_4_gram1 box12269_4_gram24
private theorem box12269_4_gram0_checked : box12269_4_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_4_start = true :=
  Tree.checkToFrom_split_eq box12269_4_gram0_run box12269_4_gram0_left_eq box12269_4_gram0_right_eq box12269_4_gram1_checked box12269_4_gram24_checked

def box12269_4 : CoherenceTree 12 := .box box12269_4_gram0

theorem box12269_4_checked : box12269_4.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12269_4_gram0)
    box12269_4_start_eq box12269_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
