module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12269_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12269_8_start : Option (Grid 12) := box12269_8_startRows.map Grid.ofRows
private theorem box12269_8_start_eq : (some (angleStart row12269Pattern row12269Cuts (206743370393976, 207112806300908))) = box12269_8_start := by decide +kernel

private def box12269_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_start.bind (run row12269Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box12269_8_gram0_run0 : Option (Grid 12) := box12269_8_gram0_run0Rows.map Grid.ofRows
private theorem box12269_8_gram0_run0_eq : (box12269_8_start.bind (run row12269Orientation.signs 2 0x32102130)) = box12269_8_gram0_run0 := by decide +kernel

private theorem box12269_8_gram0_run : box12269_8_start.bind (run row12269Orientation.signs 2 0x32102130) = box12269_8_gram0_run0 :=
  box12269_8_gram0_run0_eq

private def box12269_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram0_run0 0 0 3 6 (114671920349500) false).map Grid.toRows)
private def box12269_8_gram0_left : Option (Grid 12) := box12269_8_gram0_leftRows.map Grid.ofRows
private theorem box12269_8_gram0_left_eq : splitChild? row12269Orientation.signs box12269_8_gram0_run0 0 0 3 6 (114671920349500) false = box12269_8_gram0_left := by decide +kernel

private def box12269_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram0_run0 0 0 3 6 (114671920349500) true).map Grid.toRows)
private def box12269_8_gram0_right : Option (Grid 12) := box12269_8_gram0_rightRows.map Grid.ofRows
private theorem box12269_8_gram0_right_eq : splitChild? row12269Orientation.signs box12269_8_gram0_run0 0 0 3 6 (114671920349500) true = box12269_8_gram0_right := by decide +kernel

private theorem box12269_8_gram1_run : box12269_8_gram0_left.bind (run row12269Orientation.signs 0 0x0) = box12269_8_gram0_left :=
  run_from_zero row12269Orientation.signs 0 box12269_8_gram0_left

private def box12269_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram0_left 0 0 2 8 (-87516924846801) false).map Grid.toRows)
private def box12269_8_gram1_left : Option (Grid 12) := box12269_8_gram1_leftRows.map Grid.ofRows
private theorem box12269_8_gram1_left_eq : splitChild? row12269Orientation.signs box12269_8_gram0_left 0 0 2 8 (-87516924846801) false = box12269_8_gram1_left := by decide +kernel

private def box12269_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram0_left 0 0 2 8 (-87516924846801) true).map Grid.toRows)
private def box12269_8_gram1_right : Option (Grid 12) := box12269_8_gram1_rightRows.map Grid.ofRows
private theorem box12269_8_gram1_right_eq : splitChild? row12269Orientation.signs box12269_8_gram0_left 0 0 2 8 (-87516924846801) true = box12269_8_gram1_right := by decide +kernel

private def box12269_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram1_left.bind (run row12269Orientation.signs 15 0x82b5b285b652a2b582b5b285658282b5b28582b5b28582b5b28582b5b285))).map Grid.toRows)
private def box12269_8_gram2_run0 : Option (Grid 12) := box12269_8_gram2_run0Rows.map Grid.ofRows
private theorem box12269_8_gram2_run0_eq : (box12269_8_gram1_left.bind (run row12269Orientation.signs 15 0x82b5b285b652a2b582b5b285658282b5b28582b5b28582b5b28582b5b285)) = box12269_8_gram2_run0 := by decide +kernel

private theorem box12269_8_gram2_run : box12269_8_gram1_left.bind (run row12269Orientation.signs 15 0x82b5b285b652a2b582b5b285658282b5b28582b5b28582b5b28582b5b285) = box12269_8_gram2_run0 :=
  box12269_8_gram2_run0_eq

private def box12269_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram2_run0 0 0 2 3 (79839082910239) false).map Grid.toRows)
private def box12269_8_gram2_left : Option (Grid 12) := box12269_8_gram2_leftRows.map Grid.ofRows
private theorem box12269_8_gram2_left_eq : splitChild? row12269Orientation.signs box12269_8_gram2_run0 0 0 2 3 (79839082910239) false = box12269_8_gram2_left := by decide +kernel

private def box12269_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram2_run0 0 0 2 3 (79839082910239) true).map Grid.toRows)
private def box12269_8_gram2_right : Option (Grid 12) := box12269_8_gram2_rightRows.map Grid.ofRows
private theorem box12269_8_gram2_right_eq : splitChild? row12269Orientation.signs box12269_8_gram2_run0 0 0 2 3 (79839082910239) true = box12269_8_gram2_right := by decide +kernel

private def box12269_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram2_left.bind (run row12269Orientation.signs 5 0xb183b386b632b3822130))).map Grid.toRows)
private def box12269_8_gram3_run0 : Option (Grid 12) := box12269_8_gram3_run0Rows.map Grid.ofRows
private theorem box12269_8_gram3_run0_eq : (box12269_8_gram2_left.bind (run row12269Orientation.signs 5 0xb183b386b632b3822130)) = box12269_8_gram3_run0 := by decide +kernel

private theorem box12269_8_gram3_run : box12269_8_gram2_left.bind (run row12269Orientation.signs 5 0xb183b386b632b3822130) = box12269_8_gram3_run0 :=
  box12269_8_gram3_run0_eq

private def box12269_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram3_run0 0 0 3 6 (68451477373796) false).map Grid.toRows)
private def box12269_8_gram3_left : Option (Grid 12) := box12269_8_gram3_leftRows.map Grid.ofRows
private theorem box12269_8_gram3_left_eq : splitChild? row12269Orientation.signs box12269_8_gram3_run0 0 0 3 6 (68451477373796) false = box12269_8_gram3_left := by decide +kernel

private def box12269_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram3_run0 0 0 3 6 (68451477373796) true).map Grid.toRows)
private def box12269_8_gram3_right : Option (Grid 12) := box12269_8_gram3_rightRows.map Grid.ofRows
private theorem box12269_8_gram3_right_eq : splitChild? row12269Orientation.signs box12269_8_gram3_run0 0 0 3 6 (68451477373796) true = box12269_8_gram3_right := by decide +kernel

private def box12269_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram3_left.bind (run row12269Orientation.signs 7 0x81b2b1326130b38686b2b6326032))).map Grid.toRows)
private def box12269_8_gram4_run0 : Option (Grid 12) := box12269_8_gram4_run0Rows.map Grid.ofRows
private theorem box12269_8_gram4_run0_eq : (box12269_8_gram3_left.bind (run row12269Orientation.signs 7 0x81b2b1326130b38686b2b6326032)) = box12269_8_gram4_run0 := by decide +kernel

private theorem box12269_8_gram4_run : box12269_8_gram3_left.bind (run row12269Orientation.signs 7 0x81b2b1326130b38686b2b6326032) = box12269_8_gram4_run0 :=
  box12269_8_gram4_run0_eq

private def box12269_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram4_run0 0 0 2 3 (51035058654165) false).map Grid.toRows)
private def box12269_8_gram4_left : Option (Grid 12) := box12269_8_gram4_leftRows.map Grid.ofRows
private theorem box12269_8_gram4_left_eq : splitChild? row12269Orientation.signs box12269_8_gram4_run0 0 0 2 3 (51035058654165) false = box12269_8_gram4_left := by decide +kernel

private def box12269_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram4_run0 0 0 2 3 (51035058654165) true).map Grid.toRows)
private def box12269_8_gram4_right : Option (Grid 12) := box12269_8_gram4_rightRows.map Grid.ofRows
private theorem box12269_8_gram4_right_eq : splitChild? row12269Orientation.signs box12269_8_gram4_run0 0 0 2 3 (51035058654165) true = box12269_8_gram4_right := by decide +kernel

private def box12269_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram4_left.bind (run row12269Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12269_8_gram5_run0 : Option (Grid 12) := box12269_8_gram5_run0Rows.map Grid.ofRows
private theorem box12269_8_gram5_run0_eq : (box12269_8_gram4_left.bind (run row12269Orientation.signs 1 0x8632)) = box12269_8_gram5_run0 := by decide +kernel

private theorem box12269_8_gram5_run : box12269_8_gram4_left.bind (run row12269Orientation.signs 1 0x8632) = box12269_8_gram5_run0 :=
  box12269_8_gram5_run0_eq

def box12269_8_gram5 : Tree 12 := .close 1 0x8632
private theorem box12269_8_gram5_checked : box12269_8_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box12269_8_gram5_run (by decide +kernel)

private def box12269_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram4_right.bind (run row12269Orientation.signs 24 0xa763a653a3b263b2b3626532a3b7b6a75386a276b732a6717296b386928672636582b38263826182b632863281322130))).map Grid.toRows)
private def box12269_8_gram6_run0 : Option (Grid 12) := box12269_8_gram6_run0Rows.map Grid.ofRows
private theorem box12269_8_gram6_run0_eq : (box12269_8_gram4_right.bind (run row12269Orientation.signs 24 0xa763a653a3b263b2b3626532a3b7b6a75386a276b732a6717296b386928672636582b38263826182b632863281322130)) = box12269_8_gram6_run0 := by decide +kernel

private theorem box12269_8_gram6_run : box12269_8_gram4_right.bind (run row12269Orientation.signs 24 0xa763a653a3b263b2b3626532a3b7b6a75386a276b732a6717296b386928672636582b38263826182b632863281322130) = box12269_8_gram6_run0 :=
  box12269_8_gram6_run0_eq

def box12269_8_gram6 : Tree 12 := .close 24 0xa763a653a3b263b2b3626532a3b7b6a75386a276b732a6717296b386928672636582b38263826182b632863281322130
private theorem box12269_8_gram6_checked : box12269_8_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram6_run (by decide +kernel)

def box12269_8_gram4 : Tree 12 := .split 7 0x81b2b1326130b38686b2b6326032 2 3 (51035058654165) box12269_8_gram5 box12269_8_gram6
private theorem box12269_8_gram4_checked : box12269_8_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram4_run box12269_8_gram4_left_eq box12269_8_gram4_right_eq box12269_8_gram5_checked box12269_8_gram6_checked

private def box12269_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram3_right.bind (run row12269Orientation.signs 7 0x86528632653253b832b8b386b632))).map Grid.toRows)
private def box12269_8_gram7_run0 : Option (Grid 12) := box12269_8_gram7_run0Rows.map Grid.ofRows
private theorem box12269_8_gram7_run0_eq : (box12269_8_gram3_right.bind (run row12269Orientation.signs 7 0x86528632653253b832b8b386b632)) = box12269_8_gram7_run0 := by decide +kernel

private theorem box12269_8_gram7_run : box12269_8_gram3_right.bind (run row12269Orientation.signs 7 0x86528632653253b832b8b386b632) = box12269_8_gram7_run0 :=
  box12269_8_gram7_run0_eq

def box12269_8_gram7 : Tree 12 := .close 7 0x86528632653253b832b8b386b632
private theorem box12269_8_gram7_checked : box12269_8_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram7_run (by decide +kernel)

def box12269_8_gram3 : Tree 12 := .split 5 0xb183b386b632b3822130 3 6 (68451477373796) box12269_8_gram4 box12269_8_gram7
private theorem box12269_8_gram3_checked : box12269_8_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram3_run box12269_8_gram3_left_eq box12269_8_gram3_right_eq box12269_8_gram4_checked box12269_8_gram7_checked

private def box12269_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram2_right.bind (run row12269Orientation.signs 23 0xa67172613210b182b1328132613221303210213032102130321021303210213061203210b183b382813260322130))).map Grid.toRows)
private def box12269_8_gram8_run0 : Option (Grid 12) := box12269_8_gram8_run0Rows.map Grid.ofRows
private theorem box12269_8_gram8_run0_eq : (box12269_8_gram2_right.bind (run row12269Orientation.signs 23 0xa67172613210b182b1328132613221303210213032102130321021303210213061203210b183b382813260322130)) = box12269_8_gram8_run0 := by decide +kernel

private theorem box12269_8_gram8_run : box12269_8_gram2_right.bind (run row12269Orientation.signs 23 0xa67172613210b182b1328132613221303210213032102130321021303210213061203210b183b382813260322130) = box12269_8_gram8_run0 :=
  box12269_8_gram8_run0_eq

private def box12269_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram8_run0 0 0 3 6 (68451477373796) false).map Grid.toRows)
private def box12269_8_gram8_left : Option (Grid 12) := box12269_8_gram8_leftRows.map Grid.ofRows
private theorem box12269_8_gram8_left_eq : splitChild? row12269Orientation.signs box12269_8_gram8_run0 0 0 3 6 (68451477373796) false = box12269_8_gram8_left := by decide +kernel

private def box12269_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram8_run0 0 0 3 6 (68451477373796) true).map Grid.toRows)
private def box12269_8_gram8_right : Option (Grid 12) := box12269_8_gram8_rightRows.map Grid.ofRows
private theorem box12269_8_gram8_right_eq : splitChild? row12269Orientation.signs box12269_8_gram8_run0 0 0 3 6 (68451477373796) true = box12269_8_gram8_right := by decide +kernel

private def box12269_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram8_left.bind (run row12269Orientation.signs 10 0xb6a7b721b120b082b052a6715063653261326032))).map Grid.toRows)
private def box12269_8_gram9_run0 : Option (Grid 12) := box12269_8_gram9_run0Rows.map Grid.ofRows
private theorem box12269_8_gram9_run0_eq : (box12269_8_gram8_left.bind (run row12269Orientation.signs 10 0xb6a7b721b120b082b052a6715063653261326032)) = box12269_8_gram9_run0 := by decide +kernel

private theorem box12269_8_gram9_run : box12269_8_gram8_left.bind (run row12269Orientation.signs 10 0xb6a7b721b120b082b052a6715063653261326032) = box12269_8_gram9_run0 :=
  box12269_8_gram9_run0_eq

private def box12269_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram9_run0 0 0 3 6 (45341255885944) false).map Grid.toRows)
private def box12269_8_gram9_left : Option (Grid 12) := box12269_8_gram9_leftRows.map Grid.ofRows
private theorem box12269_8_gram9_left_eq : splitChild? row12269Orientation.signs box12269_8_gram9_run0 0 0 3 6 (45341255885944) false = box12269_8_gram9_left := by decide +kernel

private def box12269_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram9_run0 0 0 3 6 (45341255885944) true).map Grid.toRows)
private def box12269_8_gram9_right : Option (Grid 12) := box12269_8_gram9_rightRows.map Grid.ofRows
private theorem box12269_8_gram9_right_eq : splitChild? row12269Orientation.signs box12269_8_gram9_run0 0 0 3 6 (45341255885944) true = box12269_8_gram9_right := by decide +kernel

private def box12269_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram9_left.bind (run row12269Orientation.signs 7 0xb6a7a671b721a276927672636132))).map Grid.toRows)
private def box12269_8_gram10_run0 : Option (Grid 12) := box12269_8_gram10_run0Rows.map Grid.ofRows
private theorem box12269_8_gram10_run0_eq : (box12269_8_gram9_left.bind (run row12269Orientation.signs 7 0xb6a7a671b721a276927672636132)) = box12269_8_gram10_run0 := by decide +kernel

private theorem box12269_8_gram10_run : box12269_8_gram9_left.bind (run row12269Orientation.signs 7 0xb6a7a671b721a276927672636132) = box12269_8_gram10_run0 :=
  box12269_8_gram10_run0_eq

private def box12269_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram10_run0 0 0 2 3 (91877390643829) false).map Grid.toRows)
private def box12269_8_gram10_left : Option (Grid 12) := box12269_8_gram10_leftRows.map Grid.ofRows
private theorem box12269_8_gram10_left_eq : splitChild? row12269Orientation.signs box12269_8_gram10_run0 0 0 2 3 (91877390643829) false = box12269_8_gram10_left := by decide +kernel

private def box12269_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram10_run0 0 0 2 3 (91877390643829) true).map Grid.toRows)
private def box12269_8_gram10_right : Option (Grid 12) := box12269_8_gram10_rightRows.map Grid.ofRows
private theorem box12269_8_gram10_right_eq : splitChild? row12269Orientation.signs box12269_8_gram10_run0 0 0 2 3 (91877390643829) true = box12269_8_gram10_right := by decide +kernel

private def box12269_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram10_left.bind (run row12269Orientation.signs 20 0xb2a3a263a3b2b362a2b0a3b7b6a7a276a076a6b37063a0b2b382b082b762b362b652653280326032))).map Grid.toRows)
private def box12269_8_gram11_run0 : Option (Grid 12) := box12269_8_gram11_run0Rows.map Grid.ofRows
private theorem box12269_8_gram11_run0_eq : (box12269_8_gram10_left.bind (run row12269Orientation.signs 20 0xb2a3a263a3b2b362a2b0a3b7b6a7a276a076a6b37063a0b2b382b082b762b362b652653280326032)) = box12269_8_gram11_run0 := by decide +kernel

private theorem box12269_8_gram11_run : box12269_8_gram10_left.bind (run row12269Orientation.signs 20 0xb2a3a263a3b2b362a2b0a3b7b6a7a276a076a6b37063a0b2b382b082b762b362b652653280326032) = box12269_8_gram11_run0 :=
  box12269_8_gram11_run0_eq

def box12269_8_gram11 : Tree 12 := .close 20 0xb2a3a263a3b2b362a2b0a3b7b6a7a276a076a6b37063a0b2b382b082b762b362b652653280326032
private theorem box12269_8_gram11_checked : box12269_8_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box12269_8_gram11_run (by decide +kernel)

private def box12269_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram10_right.bind (run row12269Orientation.signs 32 0x964164306194406391b2b982b13292b1403143216430421092b64296b982b36292b1439140312130321064b9b6a791b2b982b1829362b652653281326132603292b14391a671b7212130321092769763726393b291b2b182813261322130))).map Grid.toRows)
private def box12269_8_gram12_run0 : Option (Grid 12) := box12269_8_gram12_run0Rows.map Grid.ofRows
private theorem box12269_8_gram12_run0_eq : (box12269_8_gram10_right.bind (run row12269Orientation.signs 32 0x964164306194406391b2b982b13292b1403143216430421092b64296b982b36292b1439140312130321064b9b6a791b2b982b1829362b652653281326132603292b14391a671b7212130321092769763726393b291b2b182813261322130)) = box12269_8_gram12_run0 := by decide +kernel

private def box12269_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram12_run0.bind (run row12269Orientation.signs 15 0x964164306194406391b2b982b13292b1403143216430421092b64296b982))).map Grid.toRows)
private def box12269_8_gram12_run32 : Option (Grid 12) := box12269_8_gram12_run32Rows.map Grid.ofRows
private theorem box12269_8_gram12_run32_eq : (box12269_8_gram12_run0.bind (run row12269Orientation.signs 15 0x964164306194406391b2b982b13292b1403143216430421092b64296b982)) = box12269_8_gram12_run32 := by decide +kernel

private theorem box12269_8_gram12_run : box12269_8_gram10_right.bind (run row12269Orientation.signs 47 0x964164306194406391b2b982b13292b1403143216430421092b64296b982b36292b1439140312130321064b9b6a791b2b982b1829362b652653281326132603292b14391a671b7212130321092769763726393b291b2b182813261322130) = box12269_8_gram12_run32 :=
  run_from_eq row12269Orientation.signs 32 15 0x964164306194406391b2b982b13292b1403143216430421092b64296b982b36292b1439140312130321064b9b6a791b2b982b1829362b652653281326132603292b14391a671b7212130321092769763726393b291b2b182813261322130 box12269_8_gram12_run0_eq (box12269_8_gram12_run32_eq)

def box12269_8_gram12 : Tree 12 := .close 47 0x964164306194406391b2b982b13292b1403143216430421092b64296b982b36292b1439140312130321064b9b6a791b2b982b1829362b652653281326132603292b14391a671b7212130321092769763726393b291b2b182813261322130
private theorem box12269_8_gram12_checked : box12269_8_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram12_run (by decide +kernel)

def box12269_8_gram10 : Tree 12 := .split 7 0xb6a7a671b721a276927672636132 2 3 (91877390643829) box12269_8_gram11 box12269_8_gram12
private theorem box12269_8_gram10_checked : box12269_8_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram10_run box12269_8_gram10_left_eq box12269_8_gram10_right_eq box12269_8_gram11_checked box12269_8_gram12_checked

private def box12269_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram9_right.bind (run row12269Orientation.signs 32 0x321021b992b6b982b13292b1b6a792b69286b183816386b2b362a671b721b6a7b183816386b2a1b2b362a671a271b721b6a7a194a1b291b2b132a671b721a2767263b362b65286526132))).map Grid.toRows)
private def box12269_8_gram13_run0 : Option (Grid 12) := box12269_8_gram13_run0Rows.map Grid.ofRows
private theorem box12269_8_gram13_run0_eq : (box12269_8_gram9_right.bind (run row12269Orientation.signs 32 0x321021b992b6b982b13292b1b6a792b69286b183816386b2b362a671b721b6a7b183816386b2a1b2b362a671a271b721b6a7a194a1b291b2b132a671b721a2767263b362b65286526132)) = box12269_8_gram13_run0 := by decide +kernel

private def box12269_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram13_run0.bind (run row12269Orientation.signs 5 0x321021b992b6b982b132))).map Grid.toRows)
private def box12269_8_gram13_run32 : Option (Grid 12) := box12269_8_gram13_run32Rows.map Grid.ofRows
private theorem box12269_8_gram13_run32_eq : (box12269_8_gram13_run0.bind (run row12269Orientation.signs 5 0x321021b992b6b982b132)) = box12269_8_gram13_run32 := by decide +kernel

private theorem box12269_8_gram13_run : box12269_8_gram9_right.bind (run row12269Orientation.signs 37 0x321021b992b6b982b13292b1b6a792b69286b183816386b2b362a671b721b6a7b183816386b2a1b2b362a671a271b721b6a7a194a1b291b2b132a671b721a2767263b362b65286526132) = box12269_8_gram13_run32 :=
  run_from_eq row12269Orientation.signs 32 5 0x321021b992b6b982b13292b1b6a792b69286b183816386b2b362a671b721b6a7b183816386b2a1b2b362a671a271b721b6a7a194a1b291b2b132a671b721a2767263b362b65286526132 box12269_8_gram13_run0_eq (box12269_8_gram13_run32_eq)

def box12269_8_gram13 : Tree 12 := .close 37 0x321021b992b6b982b13292b1b6a792b69286b183816386b2b362a671b721b6a7b183816386b2a1b2b362a671a271b721b6a7a194a1b291b2b132a671b721a2767263b362b65286526132
private theorem box12269_8_gram13_checked : box12269_8_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram13_run (by decide +kernel)

def box12269_8_gram9 : Tree 12 := .split 10 0xb6a7b721b120b082b052a6715063653261326032 3 6 (45341255885944) box12269_8_gram10 box12269_8_gram13
private theorem box12269_8_gram9_checked : box12269_8_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram9_run box12269_8_gram9_left_eq box12269_8_gram9_right_eq box12269_8_gram10_checked box12269_8_gram13_checked

private def box12269_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram8_right.bind (run row12269Orientation.signs 32 0x31b2b372b172b132713272b1b721b18381b271b2b372b362b162713272b1b721b6a7b132713272b1a671b721a1b2b362b132b120b6a7a276b082b362b052a671b6a75063a1b26082b65286526532b721a27672636582863261326032))).map Grid.toRows)
private def box12269_8_gram14_run0 : Option (Grid 12) := box12269_8_gram14_run0Rows.map Grid.ofRows
private theorem box12269_8_gram14_run0_eq : (box12269_8_gram8_right.bind (run row12269Orientation.signs 32 0x31b2b372b172b132713272b1b721b18381b271b2b372b362b162713272b1b721b6a7b132713272b1a671b721a1b2b362b132b120b6a7a276b082b362b052a671b6a75063a1b26082b65286526532b721a27672636582863261326032)) = box12269_8_gram14_run0 := by decide +kernel

private def box12269_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram14_run0.bind (run row12269Orientation.signs 14 0x31b2b372b172b132713272b1b721b18381b271b2b372b362b1627132))).map Grid.toRows)
private def box12269_8_gram14_run32 : Option (Grid 12) := box12269_8_gram14_run32Rows.map Grid.ofRows
private theorem box12269_8_gram14_run32_eq : (box12269_8_gram14_run0.bind (run row12269Orientation.signs 14 0x31b2b372b172b132713272b1b721b18381b271b2b372b362b1627132)) = box12269_8_gram14_run32 := by decide +kernel

private theorem box12269_8_gram14_run : box12269_8_gram8_right.bind (run row12269Orientation.signs 46 0x31b2b372b172b132713272b1b721b18381b271b2b372b362b162713272b1b721b6a7b132713272b1a671b721a1b2b362b132b120b6a7a276b082b362b052a671b6a75063a1b26082b65286526532b721a27672636582863261326032) = box12269_8_gram14_run32 :=
  run_from_eq row12269Orientation.signs 32 14 0x31b2b372b172b132713272b1b721b18381b271b2b372b362b162713272b1b721b6a7b132713272b1a671b721a1b2b362b132b120b6a7a276b082b362b052a671b6a75063a1b26082b65286526532b721a27672636582863261326032 box12269_8_gram14_run0_eq (box12269_8_gram14_run32_eq)

def box12269_8_gram14 : Tree 12 := .close 46 0x31b2b372b172b132713272b1b721b18381b271b2b372b362b162713272b1b721b6a7b132713272b1a671b721a1b2b362b132b120b6a7a276b082b362b052a671b6a75063a1b26082b65286526532b721a27672636582863261326032
private theorem box12269_8_gram14_checked : box12269_8_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram14_run (by decide +kernel)

def box12269_8_gram8 : Tree 12 := .split 23 0xa67172613210b182b1328132613221303210213032102130321021303210213061203210b183b382813260322130 3 6 (68451477373796) box12269_8_gram9 box12269_8_gram14
private theorem box12269_8_gram8_checked : box12269_8_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box12269_8_gram8_run box12269_8_gram8_left_eq box12269_8_gram8_right_eq box12269_8_gram9_checked box12269_8_gram14_checked

def box12269_8_gram2 : Tree 12 := .split 15 0x82b5b285b652a2b582b5b285658282b5b28582b5b28582b5b28582b5b285 2 3 (79839082910239) box12269_8_gram3 box12269_8_gram8
private theorem box12269_8_gram2_checked : box12269_8_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram2_run box12269_8_gram2_left_eq box12269_8_gram2_right_eq box12269_8_gram3_checked box12269_8_gram8_checked

private def box12269_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram1_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_8_gram15_run0 : Option (Grid 12) := box12269_8_gram15_run0Rows.map Grid.ofRows
private theorem box12269_8_gram15_run0_eq : (box12269_8_gram1_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_8_gram15_run0 := by decide +kernel

private theorem box12269_8_gram15_run : box12269_8_gram1_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_8_gram15_run0 :=
  box12269_8_gram15_run0_eq

private def box12269_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram15_run0 0 0 2 3 (87516924182672) false).map Grid.toRows)
private def box12269_8_gram15_left : Option (Grid 12) := box12269_8_gram15_leftRows.map Grid.ofRows
private theorem box12269_8_gram15_left_eq : splitChild? row12269Orientation.signs box12269_8_gram15_run0 0 0 2 3 (87516924182672) false = box12269_8_gram15_left := by decide +kernel

private def box12269_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram15_run0 0 0 2 3 (87516924182672) true).map Grid.toRows)
private def box12269_8_gram15_right : Option (Grid 12) := box12269_8_gram15_rightRows.map Grid.ofRows
private theorem box12269_8_gram15_right_eq : splitChild? row12269Orientation.signs box12269_8_gram15_run0 0 0 2 3 (87516924182672) true = box12269_8_gram15_right := by decide +kernel

private theorem box12269_8_gram16_run : box12269_8_gram15_left.bind (run row12269Orientation.signs 0 0x0) = box12269_8_gram15_left :=
  run_from_zero row12269Orientation.signs 0 box12269_8_gram15_left

private def box12269_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram15_left 0 0 3 6 (68451477373796) false).map Grid.toRows)
private def box12269_8_gram16_left : Option (Grid 12) := box12269_8_gram16_leftRows.map Grid.ofRows
private theorem box12269_8_gram16_left_eq : splitChild? row12269Orientation.signs box12269_8_gram15_left 0 0 3 6 (68451477373796) false = box12269_8_gram16_left := by decide +kernel

private def box12269_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram15_left 0 0 3 6 (68451477373796) true).map Grid.toRows)
private def box12269_8_gram16_right : Option (Grid 12) := box12269_8_gram16_rightRows.map Grid.ofRows
private theorem box12269_8_gram16_right_eq : splitChild? row12269Orientation.signs box12269_8_gram15_left 0 0 3 6 (68451477373796) true = box12269_8_gram16_right := by decide +kernel

private theorem box12269_8_gram17_run : box12269_8_gram16_left.bind (run row12269Orientation.signs 0 0x0) = box12269_8_gram16_left :=
  run_from_zero row12269Orientation.signs 0 box12269_8_gram16_left

private def box12269_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram16_left 0 0 2 8 (-54873979622447) false).map Grid.toRows)
private def box12269_8_gram17_left : Option (Grid 12) := box12269_8_gram17_leftRows.map Grid.ofRows
private theorem box12269_8_gram17_left_eq : splitChild? row12269Orientation.signs box12269_8_gram16_left 0 0 2 8 (-54873979622447) false = box12269_8_gram17_left := by decide +kernel

private def box12269_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram16_left 0 0 2 8 (-54873979622447) true).map Grid.toRows)
private def box12269_8_gram17_right : Option (Grid 12) := box12269_8_gram17_rightRows.map Grid.ofRows
private theorem box12269_8_gram17_right_eq : splitChild? row12269Orientation.signs box12269_8_gram16_left 0 0 2 8 (-54873979622447) true = box12269_8_gram17_right := by decide +kernel

private theorem box12269_8_gram18_run : box12269_8_gram17_left.bind (run row12269Orientation.signs 0 0x0) = box12269_8_gram17_left :=
  run_from_zero row12269Orientation.signs 0 box12269_8_gram17_left

private def box12269_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram17_left 0 0 2 3 (54873979290382) false).map Grid.toRows)
private def box12269_8_gram18_left : Option (Grid 12) := box12269_8_gram18_leftRows.map Grid.ofRows
private theorem box12269_8_gram18_left_eq : splitChild? row12269Orientation.signs box12269_8_gram17_left 0 0 2 3 (54873979290382) false = box12269_8_gram18_left := by decide +kernel

private def box12269_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram17_left 0 0 2 3 (54873979290382) true).map Grid.toRows)
private def box12269_8_gram18_right : Option (Grid 12) := box12269_8_gram18_rightRows.map Grid.ofRows
private theorem box12269_8_gram18_right_eq : splitChild? row12269Orientation.signs box12269_8_gram17_left 0 0 2 3 (54873979290382) true = box12269_8_gram18_right := by decide +kernel

private def box12269_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram18_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_8_gram19_run0 : Option (Grid 12) := box12269_8_gram19_run0Rows.map Grid.ofRows
private theorem box12269_8_gram19_run0_eq : (box12269_8_gram18_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_8_gram19_run0 := by decide +kernel

private theorem box12269_8_gram19_run : box12269_8_gram18_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_8_gram19_run0 :=
  box12269_8_gram19_run0_eq

def box12269_8_gram19 : Tree 12 := .close 3 0x865286326532
private theorem box12269_8_gram19_checked : box12269_8_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box12269_8_gram19_run (by decide +kernel)

private def box12269_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram18_right.bind (run row12269Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12269_8_gram20_run0 : Option (Grid 12) := box12269_8_gram20_run0Rows.map Grid.ofRows
private theorem box12269_8_gram20_run0_eq : (box12269_8_gram18_right.bind (run row12269Orientation.signs 2 0x86526532)) = box12269_8_gram20_run0 := by decide +kernel

private theorem box12269_8_gram20_run : box12269_8_gram18_right.bind (run row12269Orientation.signs 2 0x86526532) = box12269_8_gram20_run0 :=
  box12269_8_gram20_run0_eq

private def box12269_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram20_run0 0 0 3 6 (45341255885944) false).map Grid.toRows)
private def box12269_8_gram20_left : Option (Grid 12) := box12269_8_gram20_leftRows.map Grid.ofRows
private theorem box12269_8_gram20_left_eq : splitChild? row12269Orientation.signs box12269_8_gram20_run0 0 0 3 6 (45341255885944) false = box12269_8_gram20_left := by decide +kernel

private def box12269_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram20_run0 0 0 3 6 (45341255885944) true).map Grid.toRows)
private def box12269_8_gram20_right : Option (Grid 12) := box12269_8_gram20_rightRows.map Grid.ofRows
private theorem box12269_8_gram20_right_eq : splitChild? row12269Orientation.signs box12269_8_gram20_run0 0 0 3 6 (45341255885944) true = box12269_8_gram20_right := by decide +kernel

private def box12269_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram20_left.bind (run row12269Orientation.signs 19 0xb3a7a3b6b792b682b38263829762b652a6716130729692869276b28582638632603272636382))).map Grid.toRows)
private def box12269_8_gram21_run0 : Option (Grid 12) := box12269_8_gram21_run0Rows.map Grid.ofRows
private theorem box12269_8_gram21_run0_eq : (box12269_8_gram20_left.bind (run row12269Orientation.signs 19 0xb3a7a3b6b792b682b38263829762b652a6716130729692869276b28582638632603272636382)) = box12269_8_gram21_run0 := by decide +kernel

private theorem box12269_8_gram21_run : box12269_8_gram20_left.bind (run row12269Orientation.signs 19 0xb3a7a3b6b792b682b38263829762b652a6716130729692869276b28582638632603272636382) = box12269_8_gram21_run0 :=
  box12269_8_gram21_run0_eq

def box12269_8_gram21 : Tree 12 := .close 19 0xb3a7a3b6b792b682b38263829762b652a6716130729692869276b28582638632603272636382
private theorem box12269_8_gram21_checked : box12269_8_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box12269_8_gram21_run (by decide +kernel)

private def box12269_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram20_right.bind (run row12269Orientation.signs 4 0x8362865286326532))).map Grid.toRows)
private def box12269_8_gram22_run0 : Option (Grid 12) := box12269_8_gram22_run0Rows.map Grid.ofRows
private theorem box12269_8_gram22_run0_eq : (box12269_8_gram20_right.bind (run row12269Orientation.signs 4 0x8362865286326532)) = box12269_8_gram22_run0 := by decide +kernel

private theorem box12269_8_gram22_run : box12269_8_gram20_right.bind (run row12269Orientation.signs 4 0x8362865286326532) = box12269_8_gram22_run0 :=
  box12269_8_gram22_run0_eq

def box12269_8_gram22 : Tree 12 := .close 4 0x8362865286326532
private theorem box12269_8_gram22_checked : box12269_8_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram22_run (by decide +kernel)

def box12269_8_gram20 : Tree 12 := .split 2 0x86526532 3 6 (45341255885944) box12269_8_gram21 box12269_8_gram22
private theorem box12269_8_gram20_checked : box12269_8_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box12269_8_gram20_run box12269_8_gram20_left_eq box12269_8_gram20_right_eq box12269_8_gram21_checked box12269_8_gram22_checked

def box12269_8_gram18 : Tree 12 := .split 0 0x0 2 3 (54873979290382) box12269_8_gram19 box12269_8_gram20
private theorem box12269_8_gram18_checked : box12269_8_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram18_run box12269_8_gram18_left_eq box12269_8_gram18_right_eq box12269_8_gram19_checked box12269_8_gram20_checked

private def box12269_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram17_right.bind (run row12269Orientation.signs 3 0x635265828632))).map Grid.toRows)
private def box12269_8_gram23_run0 : Option (Grid 12) := box12269_8_gram23_run0Rows.map Grid.ofRows
private theorem box12269_8_gram23_run0_eq : (box12269_8_gram17_right.bind (run row12269Orientation.signs 3 0x635265828632)) = box12269_8_gram23_run0 := by decide +kernel

private theorem box12269_8_gram23_run : box12269_8_gram17_right.bind (run row12269Orientation.signs 3 0x635265828632) = box12269_8_gram23_run0 :=
  box12269_8_gram23_run0_eq

def box12269_8_gram23 : Tree 12 := .close 3 0x635265828632
private theorem box12269_8_gram23_checked : box12269_8_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram23_run (by decide +kernel)

def box12269_8_gram17 : Tree 12 := .split 0 0x0 2 8 (-54873979622447) box12269_8_gram18 box12269_8_gram23
private theorem box12269_8_gram17_checked : box12269_8_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram17_run box12269_8_gram17_left_eq box12269_8_gram17_right_eq box12269_8_gram18_checked box12269_8_gram23_checked

private def box12269_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram16_right.bind (run row12269Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12269_8_gram24_run0 : Option (Grid 12) := box12269_8_gram24_run0Rows.map Grid.ofRows
private theorem box12269_8_gram24_run0_eq : (box12269_8_gram16_right.bind (run row12269Orientation.signs 2 0x61306032)) = box12269_8_gram24_run0 := by decide +kernel

private theorem box12269_8_gram24_run : box12269_8_gram16_right.bind (run row12269Orientation.signs 2 0x61306032) = box12269_8_gram24_run0 :=
  box12269_8_gram24_run0_eq

private def box12269_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram24_run0 0 0 2 8 (-54873979622447) false).map Grid.toRows)
private def box12269_8_gram24_left : Option (Grid 12) := box12269_8_gram24_leftRows.map Grid.ofRows
private theorem box12269_8_gram24_left_eq : splitChild? row12269Orientation.signs box12269_8_gram24_run0 0 0 2 8 (-54873979622447) false = box12269_8_gram24_left := by decide +kernel

private def box12269_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram24_run0 0 0 2 8 (-54873979622447) true).map Grid.toRows)
private def box12269_8_gram24_right : Option (Grid 12) := box12269_8_gram24_rightRows.map Grid.ofRows
private theorem box12269_8_gram24_right_eq : splitChild? row12269Orientation.signs box12269_8_gram24_run0 0 0 2 8 (-54873979622447) true = box12269_8_gram24_right := by decide +kernel

private def box12269_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram24_left.bind (run row12269Orientation.signs 2 0xb652b285))).map Grid.toRows)
private def box12269_8_gram25_run0 : Option (Grid 12) := box12269_8_gram25_run0Rows.map Grid.ofRows
private theorem box12269_8_gram25_run0_eq : (box12269_8_gram24_left.bind (run row12269Orientation.signs 2 0xb652b285)) = box12269_8_gram25_run0 := by decide +kernel

private theorem box12269_8_gram25_run : box12269_8_gram24_left.bind (run row12269Orientation.signs 2 0xb652b285) = box12269_8_gram25_run0 :=
  box12269_8_gram25_run0_eq

private def box12269_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram25_run0 0 0 2 3 (54873979290382) false).map Grid.toRows)
private def box12269_8_gram25_left : Option (Grid 12) := box12269_8_gram25_leftRows.map Grid.ofRows
private theorem box12269_8_gram25_left_eq : splitChild? row12269Orientation.signs box12269_8_gram25_run0 0 0 2 3 (54873979290382) false = box12269_8_gram25_left := by decide +kernel

private def box12269_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram25_run0 0 0 2 3 (54873979290382) true).map Grid.toRows)
private def box12269_8_gram25_right : Option (Grid 12) := box12269_8_gram25_rightRows.map Grid.ofRows
private theorem box12269_8_gram25_right_eq : splitChild? row12269Orientation.signs box12269_8_gram25_run0 0 0 2 3 (54873979290382) true = box12269_8_gram25_right := by decide +kernel

private def box12269_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram25_left.bind (run row12269Orientation.signs 4 0x32b6b683b3828632))).map Grid.toRows)
private def box12269_8_gram26_run0 : Option (Grid 12) := box12269_8_gram26_run0Rows.map Grid.ofRows
private theorem box12269_8_gram26_run0_eq : (box12269_8_gram25_left.bind (run row12269Orientation.signs 4 0x32b6b683b3828632)) = box12269_8_gram26_run0 := by decide +kernel

private theorem box12269_8_gram26_run : box12269_8_gram25_left.bind (run row12269Orientation.signs 4 0x32b6b683b3828632) = box12269_8_gram26_run0 :=
  box12269_8_gram26_run0_eq

def box12269_8_gram26 : Tree 12 := .close 4 0x32b6b683b3828632
private theorem box12269_8_gram26_checked : box12269_8_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box12269_8_gram26_run (by decide +kernel)

private def box12269_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram25_right.bind (run row12269Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12269_8_gram27_run0 : Option (Grid 12) := box12269_8_gram27_run0Rows.map Grid.ofRows
private theorem box12269_8_gram27_run0_eq : (box12269_8_gram25_right.bind (run row12269Orientation.signs 1 0x2130)) = box12269_8_gram27_run0 := by decide +kernel

private theorem box12269_8_gram27_run : box12269_8_gram25_right.bind (run row12269Orientation.signs 1 0x2130) = box12269_8_gram27_run0 :=
  box12269_8_gram27_run0_eq

private def box12269_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram27_run0 0 0 3 6 (91561698861648) false).map Grid.toRows)
private def box12269_8_gram27_left : Option (Grid 12) := box12269_8_gram27_leftRows.map Grid.ofRows
private theorem box12269_8_gram27_left_eq : splitChild? row12269Orientation.signs box12269_8_gram27_run0 0 0 3 6 (91561698861648) false = box12269_8_gram27_left := by decide +kernel

private def box12269_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram27_run0 0 0 3 6 (91561698861648) true).map Grid.toRows)
private def box12269_8_gram27_right : Option (Grid 12) := box12269_8_gram27_rightRows.map Grid.ofRows
private theorem box12269_8_gram27_right_eq : splitChild? row12269Orientation.signs box12269_8_gram27_run0 0 0 3 6 (91561698861648) true = box12269_8_gram27_right := by decide +kernel

private def box12269_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram27_left.bind (run row12269Orientation.signs 12 0x816286328132613282312183867381728721876372638632))).map Grid.toRows)
private def box12269_8_gram28_run0 : Option (Grid 12) := box12269_8_gram28_run0Rows.map Grid.ofRows
private theorem box12269_8_gram28_run0_eq : (box12269_8_gram27_left.bind (run row12269Orientation.signs 12 0x816286328132613282312183867381728721876372638632)) = box12269_8_gram28_run0 := by decide +kernel

private theorem box12269_8_gram28_run : box12269_8_gram27_left.bind (run row12269Orientation.signs 12 0x816286328132613282312183867381728721876372638632) = box12269_8_gram28_run0 :=
  box12269_8_gram28_run0_eq

def box12269_8_gram28 : Tree 12 := .close 12 0x816286328132613282312183867381728721876372638632
private theorem box12269_8_gram28_checked : box12269_8_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box12269_8_gram28_run (by decide +kernel)

private def box12269_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram27_right.bind (run row12269Orientation.signs 8 0x81328130218381628062863261326032))).map Grid.toRows)
private def box12269_8_gram29_run0 : Option (Grid 12) := box12269_8_gram29_run0Rows.map Grid.ofRows
private theorem box12269_8_gram29_run0_eq : (box12269_8_gram27_right.bind (run row12269Orientation.signs 8 0x81328130218381628062863261326032)) = box12269_8_gram29_run0 := by decide +kernel

private theorem box12269_8_gram29_run : box12269_8_gram27_right.bind (run row12269Orientation.signs 8 0x81328130218381628062863261326032) = box12269_8_gram29_run0 :=
  box12269_8_gram29_run0_eq

def box12269_8_gram29 : Tree 12 := .close 8 0x81328130218381628062863261326032
private theorem box12269_8_gram29_checked : box12269_8_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram29_run (by decide +kernel)

def box12269_8_gram27 : Tree 12 := .split 1 0x2130 3 6 (91561698861648) box12269_8_gram28 box12269_8_gram29
private theorem box12269_8_gram27_checked : box12269_8_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box12269_8_gram27_run box12269_8_gram27_left_eq box12269_8_gram27_right_eq box12269_8_gram28_checked box12269_8_gram29_checked

def box12269_8_gram25 : Tree 12 := .split 2 0xb652b285 2 3 (54873979290382) box12269_8_gram26 box12269_8_gram27
private theorem box12269_8_gram25_checked : box12269_8_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram25_run box12269_8_gram25_left_eq box12269_8_gram25_right_eq box12269_8_gram26_checked box12269_8_gram27_checked

private def box12269_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram24_right.bind (run row12269Orientation.signs 2 0x50626582))).map Grid.toRows)
private def box12269_8_gram30_run0 : Option (Grid 12) := box12269_8_gram30_run0Rows.map Grid.ofRows
private theorem box12269_8_gram30_run0_eq : (box12269_8_gram24_right.bind (run row12269Orientation.signs 2 0x50626582)) = box12269_8_gram30_run0 := by decide +kernel

private theorem box12269_8_gram30_run : box12269_8_gram24_right.bind (run row12269Orientation.signs 2 0x50626582) = box12269_8_gram30_run0 :=
  box12269_8_gram30_run0_eq

private def box12269_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram30_run0 0 0 2 3 (54873979290382) false).map Grid.toRows)
private def box12269_8_gram30_left : Option (Grid 12) := box12269_8_gram30_leftRows.map Grid.ofRows
private theorem box12269_8_gram30_left_eq : splitChild? row12269Orientation.signs box12269_8_gram30_run0 0 0 2 3 (54873979290382) false = box12269_8_gram30_left := by decide +kernel

private def box12269_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram30_run0 0 0 2 3 (54873979290382) true).map Grid.toRows)
private def box12269_8_gram30_right : Option (Grid 12) := box12269_8_gram30_rightRows.map Grid.ofRows
private theorem box12269_8_gram30_right_eq : splitChild? row12269Orientation.signs box12269_8_gram30_run0 0 0 2 3 (54873979290382) true = box12269_8_gram30_right := by decide +kernel

private def box12269_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram30_left.bind (run row12269Orientation.signs 5 0x80626052863265326032))).map Grid.toRows)
private def box12269_8_gram31_run0 : Option (Grid 12) := box12269_8_gram31_run0Rows.map Grid.ofRows
private theorem box12269_8_gram31_run0_eq : (box12269_8_gram30_left.bind (run row12269Orientation.signs 5 0x80626052863265326032)) = box12269_8_gram31_run0 := by decide +kernel

private theorem box12269_8_gram31_run : box12269_8_gram30_left.bind (run row12269Orientation.signs 5 0x80626052863265326032) = box12269_8_gram31_run0 :=
  box12269_8_gram31_run0_eq

def box12269_8_gram31 : Tree 12 := .close 5 0x80626052863265326032
private theorem box12269_8_gram31_checked : box12269_8_gram31.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box12269_8_gram31_run (by decide +kernel)

private def box12269_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram30_right.bind (run row12269Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12269_8_gram32_run0 : Option (Grid 12) := box12269_8_gram32_run0Rows.map Grid.ofRows
private theorem box12269_8_gram32_run0_eq : (box12269_8_gram30_right.bind (run row12269Orientation.signs 6 0x816361828632813261322130)) = box12269_8_gram32_run0 := by decide +kernel

private theorem box12269_8_gram32_run : box12269_8_gram30_right.bind (run row12269Orientation.signs 6 0x816361828632813261322130) = box12269_8_gram32_run0 :=
  box12269_8_gram32_run0_eq

def box12269_8_gram32 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12269_8_gram32_checked : box12269_8_gram32.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram32_run (by decide +kernel)

def box12269_8_gram30 : Tree 12 := .split 2 0x50626582 2 3 (54873979290382) box12269_8_gram31 box12269_8_gram32
private theorem box12269_8_gram30_checked : box12269_8_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box12269_8_gram30_run box12269_8_gram30_left_eq box12269_8_gram30_right_eq box12269_8_gram31_checked box12269_8_gram32_checked

def box12269_8_gram24 : Tree 12 := .split 2 0x61306032 2 8 (-54873979622447) box12269_8_gram25 box12269_8_gram30
private theorem box12269_8_gram24_checked : box12269_8_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box12269_8_gram24_run box12269_8_gram24_left_eq box12269_8_gram24_right_eq box12269_8_gram25_checked box12269_8_gram30_checked

def box12269_8_gram16 : Tree 12 := .split 0 0x0 3 6 (68451477373796) box12269_8_gram17 box12269_8_gram24
private theorem box12269_8_gram16_checked : box12269_8_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram16_run box12269_8_gram16_left_eq box12269_8_gram16_right_eq box12269_8_gram17_checked box12269_8_gram24_checked

private def box12269_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram15_right.bind (run row12269Orientation.signs 8 0x32102130321021303210213032102130))).map Grid.toRows)
private def box12269_8_gram33_run0 : Option (Grid 12) := box12269_8_gram33_run0Rows.map Grid.ofRows
private theorem box12269_8_gram33_run0_eq : (box12269_8_gram15_right.bind (run row12269Orientation.signs 8 0x32102130321021303210213032102130)) = box12269_8_gram33_run0 := by decide +kernel

private theorem box12269_8_gram33_run : box12269_8_gram15_right.bind (run row12269Orientation.signs 8 0x32102130321021303210213032102130) = box12269_8_gram33_run0 :=
  box12269_8_gram33_run0_eq

private def box12269_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram33_run0 0 0 3 6 (68451477373796) false).map Grid.toRows)
private def box12269_8_gram33_left : Option (Grid 12) := box12269_8_gram33_leftRows.map Grid.ofRows
private theorem box12269_8_gram33_left_eq : splitChild? row12269Orientation.signs box12269_8_gram33_run0 0 0 3 6 (68451477373796) false = box12269_8_gram33_left := by decide +kernel

private def box12269_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram33_run0 0 0 3 6 (68451477373796) true).map Grid.toRows)
private def box12269_8_gram33_right : Option (Grid 12) := box12269_8_gram33_rightRows.map Grid.ofRows
private theorem box12269_8_gram33_right_eq : splitChild? row12269Orientation.signs box12269_8_gram33_run0 0 0 3 6 (68451477373796) true = box12269_8_gram33_right := by decide +kernel

private def box12269_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram33_left.bind (run row12269Orientation.signs 6 0xb15251325120506265326032))).map Grid.toRows)
private def box12269_8_gram34_run0 : Option (Grid 12) := box12269_8_gram34_run0Rows.map Grid.ofRows
private theorem box12269_8_gram34_run0_eq : (box12269_8_gram33_left.bind (run row12269Orientation.signs 6 0xb15251325120506265326032)) = box12269_8_gram34_run0 := by decide +kernel

private theorem box12269_8_gram34_run : box12269_8_gram33_left.bind (run row12269Orientation.signs 6 0xb15251325120506265326032) = box12269_8_gram34_run0 :=
  box12269_8_gram34_run0_eq

private def box12269_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram34_run0 0 0 2 8 (-54873979622447) false).map Grid.toRows)
private def box12269_8_gram34_left : Option (Grid 12) := box12269_8_gram34_leftRows.map Grid.ofRows
private theorem box12269_8_gram34_left_eq : splitChild? row12269Orientation.signs box12269_8_gram34_run0 0 0 2 8 (-54873979622447) false = box12269_8_gram34_left := by decide +kernel

private def box12269_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram34_run0 0 0 2 8 (-54873979622447) true).map Grid.toRows)
private def box12269_8_gram34_right : Option (Grid 12) := box12269_8_gram34_rightRows.map Grid.ofRows
private theorem box12269_8_gram34_right_eq : splitChild? row12269Orientation.signs box12269_8_gram34_run0 0 0 2 8 (-54873979622447) true = box12269_8_gram34_right := by decide +kernel

private def box12269_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram34_left.bind (run row12269Orientation.signs 9 0x86b2b632b382b321b021b685b285b1828132))).map Grid.toRows)
private def box12269_8_gram35_run0 : Option (Grid 12) := box12269_8_gram35_run0Rows.map Grid.ofRows
private theorem box12269_8_gram35_run0_eq : (box12269_8_gram34_left.bind (run row12269Orientation.signs 9 0x86b2b632b382b321b021b685b285b1828132)) = box12269_8_gram35_run0 := by decide +kernel

private theorem box12269_8_gram35_run : box12269_8_gram34_left.bind (run row12269Orientation.signs 9 0x86b2b632b382b321b021b685b285b1828132) = box12269_8_gram35_run0 :=
  box12269_8_gram35_run0_eq

private def box12269_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram35_run0 0 0 3 6 (45341255885944) false).map Grid.toRows)
private def box12269_8_gram35_left : Option (Grid 12) := box12269_8_gram35_leftRows.map Grid.ofRows
private theorem box12269_8_gram35_left_eq : splitChild? row12269Orientation.signs box12269_8_gram35_run0 0 0 3 6 (45341255885944) false = box12269_8_gram35_left := by decide +kernel

private def box12269_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram35_run0 0 0 3 6 (45341255885944) true).map Grid.toRows)
private def box12269_8_gram35_right : Option (Grid 12) := box12269_8_gram35_rightRows.map Grid.ofRows
private theorem box12269_8_gram35_right_eq : splitChild? row12269Orientation.signs box12269_8_gram35_run0 0 0 3 6 (45341255885944) true = box12269_8_gram35_right := by decide +kernel

private def box12269_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram35_left.bind (run row12269Orientation.signs 9 0xa276a076a671927672637063613260326130))).map Grid.toRows)
private def box12269_8_gram36_run0 : Option (Grid 12) := box12269_8_gram36_run0Rows.map Grid.ofRows
private theorem box12269_8_gram36_run0_eq : (box12269_8_gram35_left.bind (run row12269Orientation.signs 9 0xa276a076a671927672637063613260326130)) = box12269_8_gram36_run0 := by decide +kernel

private theorem box12269_8_gram36_run : box12269_8_gram35_left.bind (run row12269Orientation.signs 9 0xa276a076a671927672637063613260326130) = box12269_8_gram36_run0 :=
  box12269_8_gram36_run0_eq

private def box12269_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram36_run0 0 0 2 8 (-71195452234624) false).map Grid.toRows)
private def box12269_8_gram36_left : Option (Grid 12) := box12269_8_gram36_leftRows.map Grid.ofRows
private theorem box12269_8_gram36_left_eq : splitChild? row12269Orientation.signs box12269_8_gram36_run0 0 0 2 8 (-71195452234624) false = box12269_8_gram36_left := by decide +kernel

private def box12269_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram36_run0 0 0 2 8 (-71195452234624) true).map Grid.toRows)
private def box12269_8_gram36_right : Option (Grid 12) := box12269_8_gram36_rightRows.map Grid.ofRows
private theorem box12269_8_gram36_right_eq : splitChild? row12269Orientation.signs box12269_8_gram36_run0 0 0 2 8 (-71195452234624) true = box12269_8_gram36_right := by decide +kernel

private def box12269_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram36_left.bind (run row12269Orientation.signs 14 0x91a4a9b2a1b2a2b19281a2b0b285a194a0b2b1829182b08281328032))).map Grid.toRows)
private def box12269_8_gram37_run0 : Option (Grid 12) := box12269_8_gram37_run0Rows.map Grid.ofRows
private theorem box12269_8_gram37_run0_eq : (box12269_8_gram36_left.bind (run row12269Orientation.signs 14 0x91a4a9b2a1b2a2b19281a2b0b285a194a0b2b1829182b08281328032)) = box12269_8_gram37_run0 := by decide +kernel

private theorem box12269_8_gram37_run : box12269_8_gram36_left.bind (run row12269Orientation.signs 14 0x91a4a9b2a1b2a2b19281a2b0b285a194a0b2b1829182b08281328032) = box12269_8_gram37_run0 :=
  box12269_8_gram37_run0_eq

def box12269_8_gram37 : Tree 12 := .close 14 0x91a4a9b2a1b2a2b19281a2b0b285a194a0b2b1829182b08281328032
private theorem box12269_8_gram37_checked : box12269_8_gram37.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box12269_8_gram37_run (by decide +kernel)

private def box12269_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram36_right.bind (run row12269Orientation.signs 8 0xb3a7a3b6b786b682b382638287628632))).map Grid.toRows)
private def box12269_8_gram38_run0 : Option (Grid 12) := box12269_8_gram38_run0Rows.map Grid.ofRows
private theorem box12269_8_gram38_run0_eq : (box12269_8_gram36_right.bind (run row12269Orientation.signs 8 0xb3a7a3b6b786b682b382638287628632)) = box12269_8_gram38_run0 := by decide +kernel

private theorem box12269_8_gram38_run : box12269_8_gram36_right.bind (run row12269Orientation.signs 8 0xb3a7a3b6b786b682b382638287628632) = box12269_8_gram38_run0 :=
  box12269_8_gram38_run0_eq

def box12269_8_gram38 : Tree 12 := .close 8 0xb3a7a3b6b786b682b382638287628632
private theorem box12269_8_gram38_checked : box12269_8_gram38.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram38_run (by decide +kernel)

def box12269_8_gram36 : Tree 12 := .split 9 0xa276a076a671927672637063613260326130 2 8 (-71195452234624) box12269_8_gram37 box12269_8_gram38
private theorem box12269_8_gram36_checked : box12269_8_gram36.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram36_run box12269_8_gram36_left_eq box12269_8_gram36_right_eq box12269_8_gram37_checked box12269_8_gram38_checked

private def box12269_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram35_right.bind (run row12269Orientation.signs 10 0x63baa3b7b6a7b732a671b3867263b63261326130))).map Grid.toRows)
private def box12269_8_gram39_run0 : Option (Grid 12) := box12269_8_gram39_run0Rows.map Grid.ofRows
private theorem box12269_8_gram39_run0_eq : (box12269_8_gram35_right.bind (run row12269Orientation.signs 10 0x63baa3b7b6a7b732a671b3867263b63261326130)) = box12269_8_gram39_run0 := by decide +kernel

private theorem box12269_8_gram39_run : box12269_8_gram35_right.bind (run row12269Orientation.signs 10 0x63baa3b7b6a7b732a671b3867263b63261326130) = box12269_8_gram39_run0 :=
  box12269_8_gram39_run0_eq

def box12269_8_gram39 : Tree 12 := .close 10 0x63baa3b7b6a7b732a671b3867263b63261326130
private theorem box12269_8_gram39_checked : box12269_8_gram39.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram39_run (by decide +kernel)

def box12269_8_gram35 : Tree 12 := .split 9 0x86b2b632b382b321b021b685b285b1828132 3 6 (45341255885944) box12269_8_gram36 box12269_8_gram39
private theorem box12269_8_gram35_checked : box12269_8_gram35.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram35_run box12269_8_gram35_left_eq box12269_8_gram35_right_eq box12269_8_gram36_checked box12269_8_gram39_checked

private def box12269_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram34_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_8_gram40_run0 : Option (Grid 12) := box12269_8_gram40_run0Rows.map Grid.ofRows
private theorem box12269_8_gram40_run0_eq : (box12269_8_gram34_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_8_gram40_run0 := by decide +kernel

private theorem box12269_8_gram40_run : box12269_8_gram34_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_8_gram40_run0 :=
  box12269_8_gram40_run0_eq

def box12269_8_gram40 : Tree 12 := .close 2 0x86528632
private theorem box12269_8_gram40_checked : box12269_8_gram40.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram40_run (by decide +kernel)

def box12269_8_gram34 : Tree 12 := .split 6 0xb15251325120506265326032 2 8 (-54873979622447) box12269_8_gram35 box12269_8_gram40
private theorem box12269_8_gram34_checked : box12269_8_gram34.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram34_run box12269_8_gram34_left_eq box12269_8_gram34_right_eq box12269_8_gram35_checked box12269_8_gram40_checked

private def box12269_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram33_right.bind (run row12269Orientation.signs 3 0x816361326130))).map Grid.toRows)
private def box12269_8_gram41_run0 : Option (Grid 12) := box12269_8_gram41_run0Rows.map Grid.ofRows
private theorem box12269_8_gram41_run0_eq : (box12269_8_gram33_right.bind (run row12269Orientation.signs 3 0x816361326130)) = box12269_8_gram41_run0 := by decide +kernel

private theorem box12269_8_gram41_run : box12269_8_gram33_right.bind (run row12269Orientation.signs 3 0x816361326130) = box12269_8_gram41_run0 :=
  box12269_8_gram41_run0_eq

private def box12269_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram41_run0 0 0 2 8 (-54873979622447) false).map Grid.toRows)
private def box12269_8_gram41_left : Option (Grid 12) := box12269_8_gram41_leftRows.map Grid.ofRows
private theorem box12269_8_gram41_left_eq : splitChild? row12269Orientation.signs box12269_8_gram41_run0 0 0 2 8 (-54873979622447) false = box12269_8_gram41_left := by decide +kernel

private def box12269_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram41_run0 0 0 2 8 (-54873979622447) true).map Grid.toRows)
private def box12269_8_gram41_right : Option (Grid 12) := box12269_8_gram41_rightRows.map Grid.ofRows
private theorem box12269_8_gram41_right_eq : splitChild? row12269Orientation.signs box12269_8_gram41_run0 0 0 2 8 (-54873979622447) true = box12269_8_gram41_right := by decide +kernel

private def box12269_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram41_left.bind (run row12269Orientation.signs 5 0x86216183816386328132))).map Grid.toRows)
private def box12269_8_gram42_run0 : Option (Grid 12) := box12269_8_gram42_run0Rows.map Grid.ofRows
private theorem box12269_8_gram42_run0_eq : (box12269_8_gram41_left.bind (run row12269Orientation.signs 5 0x86216183816386328132)) = box12269_8_gram42_run0 := by decide +kernel

private theorem box12269_8_gram42_run : box12269_8_gram41_left.bind (run row12269Orientation.signs 5 0x86216183816386328132) = box12269_8_gram42_run0 :=
  box12269_8_gram42_run0_eq

def box12269_8_gram42 : Tree 12 := .close 5 0x86216183816386328132
private theorem box12269_8_gram42_checked : box12269_8_gram42.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box12269_8_gram42_run (by decide +kernel)

private def box12269_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram41_right.bind (run row12269Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12269_8_gram43_run0 : Option (Grid 12) := box12269_8_gram43_run0Rows.map Grid.ofRows
private theorem box12269_8_gram43_run0_eq : (box12269_8_gram41_right.bind (run row12269Orientation.signs 3 0x816286328132)) = box12269_8_gram43_run0 := by decide +kernel

private theorem box12269_8_gram43_run : box12269_8_gram41_right.bind (run row12269Orientation.signs 3 0x816286328132) = box12269_8_gram43_run0 :=
  box12269_8_gram43_run0_eq

def box12269_8_gram43 : Tree 12 := .close 3 0x816286328132
private theorem box12269_8_gram43_checked : box12269_8_gram43.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram43_run (by decide +kernel)

def box12269_8_gram41 : Tree 12 := .split 3 0x816361326130 2 8 (-54873979622447) box12269_8_gram42 box12269_8_gram43
private theorem box12269_8_gram41_checked : box12269_8_gram41.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box12269_8_gram41_run box12269_8_gram41_left_eq box12269_8_gram41_right_eq box12269_8_gram42_checked box12269_8_gram43_checked

def box12269_8_gram33 : Tree 12 := .split 8 0x32102130321021303210213032102130 3 6 (68451477373796) box12269_8_gram34 box12269_8_gram41
private theorem box12269_8_gram33_checked : box12269_8_gram33.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box12269_8_gram33_run box12269_8_gram33_left_eq box12269_8_gram33_right_eq box12269_8_gram34_checked box12269_8_gram41_checked

def box12269_8_gram15 : Tree 12 := .split 1 0xb285 2 3 (87516924182672) box12269_8_gram16 box12269_8_gram33
private theorem box12269_8_gram15_checked : box12269_8_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_8_gram15_run box12269_8_gram15_left_eq box12269_8_gram15_right_eq box12269_8_gram16_checked box12269_8_gram33_checked

def box12269_8_gram1 : Tree 12 := .split 0 0x0 2 8 (-87516924846801) box12269_8_gram2 box12269_8_gram15
private theorem box12269_8_gram1_checked : box12269_8_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram1_run box12269_8_gram1_left_eq box12269_8_gram1_right_eq box12269_8_gram2_checked box12269_8_gram15_checked

private def box12269_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_8_gram44_run0 : Option (Grid 12) := box12269_8_gram44_run0Rows.map Grid.ofRows
private theorem box12269_8_gram44_run0_eq : (box12269_8_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_8_gram44_run0 := by decide +kernel

private theorem box12269_8_gram44_run : box12269_8_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_8_gram44_run0 :=
  box12269_8_gram44_run0_eq

private def box12269_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram44_run0 0 0 2 8 (-87516924846801) false).map Grid.toRows)
private def box12269_8_gram44_left : Option (Grid 12) := box12269_8_gram44_leftRows.map Grid.ofRows
private theorem box12269_8_gram44_left_eq : splitChild? row12269Orientation.signs box12269_8_gram44_run0 0 0 2 8 (-87516924846801) false = box12269_8_gram44_left := by decide +kernel

private def box12269_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram44_run0 0 0 2 8 (-87516924846801) true).map Grid.toRows)
private def box12269_8_gram44_right : Option (Grid 12) := box12269_8_gram44_rightRows.map Grid.ofRows
private theorem box12269_8_gram44_right_eq : splitChild? row12269Orientation.signs box12269_8_gram44_run0 0 0 2 8 (-87516924846801) true = box12269_8_gram44_right := by decide +kernel

private def box12269_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram44_left.bind (run row12269Orientation.signs 10 0x82b5b28582b5b285b65282b5b285658282b5b285))).map Grid.toRows)
private def box12269_8_gram45_run0 : Option (Grid 12) := box12269_8_gram45_run0Rows.map Grid.ofRows
private theorem box12269_8_gram45_run0_eq : (box12269_8_gram44_left.bind (run row12269Orientation.signs 10 0x82b5b28582b5b285b65282b5b285658282b5b285)) = box12269_8_gram45_run0 := by decide +kernel

private theorem box12269_8_gram45_run : box12269_8_gram44_left.bind (run row12269Orientation.signs 10 0x82b5b28582b5b285b65282b5b285658282b5b285) = box12269_8_gram45_run0 :=
  box12269_8_gram45_run0_eq

private def box12269_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram45_run0 0 0 2 3 (79839082910239) false).map Grid.toRows)
private def box12269_8_gram45_left : Option (Grid 12) := box12269_8_gram45_leftRows.map Grid.ofRows
private theorem box12269_8_gram45_left_eq : splitChild? row12269Orientation.signs box12269_8_gram45_run0 0 0 2 3 (79839082910239) false = box12269_8_gram45_left := by decide +kernel

private def box12269_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram45_run0 0 0 2 3 (79839082910239) true).map Grid.toRows)
private def box12269_8_gram45_right : Option (Grid 12) := box12269_8_gram45_rightRows.map Grid.ofRows
private theorem box12269_8_gram45_right_eq : splitChild? row12269Orientation.signs box12269_8_gram45_run0 0 0 2 3 (79839082910239) true = box12269_8_gram45_right := by decide +kernel

private def box12269_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram45_left.bind (run row12269Orientation.signs 9 0xb362b63263b832b8b386b683b682b3828632))).map Grid.toRows)
private def box12269_8_gram46_run0 : Option (Grid 12) := box12269_8_gram46_run0Rows.map Grid.ofRows
private theorem box12269_8_gram46_run0_eq : (box12269_8_gram45_left.bind (run row12269Orientation.signs 9 0xb362b63263b832b8b386b683b682b3828632)) = box12269_8_gram46_run0 := by decide +kernel

private theorem box12269_8_gram46_run : box12269_8_gram45_left.bind (run row12269Orientation.signs 9 0xb362b63263b832b8b386b683b682b3828632) = box12269_8_gram46_run0 :=
  box12269_8_gram46_run0_eq

def box12269_8_gram46 : Tree 12 := .close 9 0xb362b63263b832b8b386b683b682b3828632
private theorem box12269_8_gram46_checked : box12269_8_gram46.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box12269_8_gram46_run (by decide +kernel)

private def box12269_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram45_right.bind (run row12269Orientation.signs 14 0x327672b13210b182816286326132213061203210b183b38281322130))).map Grid.toRows)
private def box12269_8_gram47_run0 : Option (Grid 12) := box12269_8_gram47_run0Rows.map Grid.ofRows
private theorem box12269_8_gram47_run0_eq : (box12269_8_gram45_right.bind (run row12269Orientation.signs 14 0x327672b13210b182816286326132213061203210b183b38281322130)) = box12269_8_gram47_run0 := by decide +kernel

private theorem box12269_8_gram47_run : box12269_8_gram45_right.bind (run row12269Orientation.signs 14 0x327672b13210b182816286326132213061203210b183b38281322130) = box12269_8_gram47_run0 :=
  box12269_8_gram47_run0_eq

def box12269_8_gram47 : Tree 12 := .close 14 0x327672b13210b182816286326132213061203210b183b38281322130
private theorem box12269_8_gram47_checked : box12269_8_gram47.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram47_run (by decide +kernel)

def box12269_8_gram45 : Tree 12 := .split 10 0x82b5b28582b5b285b65282b5b285658282b5b285 2 3 (79839082910239) box12269_8_gram46 box12269_8_gram47
private theorem box12269_8_gram45_checked : box12269_8_gram45.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram45_run box12269_8_gram45_left_eq box12269_8_gram45_right_eq box12269_8_gram46_checked box12269_8_gram47_checked

private theorem box12269_8_gram48_run : box12269_8_gram44_right.bind (run row12269Orientation.signs 0 0x0) = box12269_8_gram44_right :=
  run_from_zero row12269Orientation.signs 0 box12269_8_gram44_right

private def box12269_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram44_right 0 0 2 3 (87516924182672) false).map Grid.toRows)
private def box12269_8_gram48_left : Option (Grid 12) := box12269_8_gram48_leftRows.map Grid.ofRows
private theorem box12269_8_gram48_left_eq : splitChild? row12269Orientation.signs box12269_8_gram44_right 0 0 2 3 (87516924182672) false = box12269_8_gram48_left := by decide +kernel

private def box12269_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram44_right 0 0 2 3 (87516924182672) true).map Grid.toRows)
private def box12269_8_gram48_right : Option (Grid 12) := box12269_8_gram48_rightRows.map Grid.ofRows
private theorem box12269_8_gram48_right_eq : splitChild? row12269Orientation.signs box12269_8_gram44_right 0 0 2 3 (87516924182672) true = box12269_8_gram48_right := by decide +kernel

private def box12269_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram48_left.bind (run row12269Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12269_8_gram49_run0 : Option (Grid 12) := box12269_8_gram49_run0Rows.map Grid.ofRows
private theorem box12269_8_gram49_run0_eq : (box12269_8_gram48_left.bind (run row12269Orientation.signs 1 0x6032)) = box12269_8_gram49_run0 := by decide +kernel

private theorem box12269_8_gram49_run : box12269_8_gram48_left.bind (run row12269Orientation.signs 1 0x6032) = box12269_8_gram49_run0 :=
  box12269_8_gram49_run0_eq

private def box12269_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram49_run0 0 0 3 6 (160892363325204) false).map Grid.toRows)
private def box12269_8_gram49_left : Option (Grid 12) := box12269_8_gram49_leftRows.map Grid.ofRows
private theorem box12269_8_gram49_left_eq : splitChild? row12269Orientation.signs box12269_8_gram49_run0 0 0 3 6 (160892363325204) false = box12269_8_gram49_left := by decide +kernel

private def box12269_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram49_run0 0 0 3 6 (160892363325204) true).map Grid.toRows)
private def box12269_8_gram49_right : Option (Grid 12) := box12269_8_gram49_rightRows.map Grid.ofRows
private theorem box12269_8_gram49_right_eq : splitChild? row12269Orientation.signs box12269_8_gram49_run0 0 0 3 6 (160892363325204) true = box12269_8_gram49_right := by decide +kernel

private def box12269_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram49_left.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_8_gram50_run0 : Option (Grid 12) := box12269_8_gram50_run0Rows.map Grid.ofRows
private theorem box12269_8_gram50_run0_eq : (box12269_8_gram49_left.bind (run row12269Orientation.signs 1 0x6130)) = box12269_8_gram50_run0 := by decide +kernel

private theorem box12269_8_gram50_run : box12269_8_gram49_left.bind (run row12269Orientation.signs 1 0x6130) = box12269_8_gram50_run0 :=
  box12269_8_gram50_run0_eq

private def box12269_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram50_run0 0 0 2 8 (-54873979622447) false).map Grid.toRows)
private def box12269_8_gram50_left : Option (Grid 12) := box12269_8_gram50_leftRows.map Grid.ofRows
private theorem box12269_8_gram50_left_eq : splitChild? row12269Orientation.signs box12269_8_gram50_run0 0 0 2 8 (-54873979622447) false = box12269_8_gram50_left := by decide +kernel

private def box12269_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram50_run0 0 0 2 8 (-54873979622447) true).map Grid.toRows)
private def box12269_8_gram50_right : Option (Grid 12) := box12269_8_gram50_rightRows.map Grid.ofRows
private theorem box12269_8_gram50_right_eq : splitChild? row12269Orientation.signs box12269_8_gram50_run0 0 0 2 8 (-54873979622447) true = box12269_8_gram50_right := by decide +kernel

private def box12269_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram50_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_8_gram51_run0 : Option (Grid 12) := box12269_8_gram51_run0Rows.map Grid.ofRows
private theorem box12269_8_gram51_run0_eq : (box12269_8_gram50_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_8_gram51_run0 := by decide +kernel

private theorem box12269_8_gram51_run : box12269_8_gram50_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_8_gram51_run0 :=
  box12269_8_gram51_run0_eq

private def box12269_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram51_run0 0 0 2 3 (54873979290382) false).map Grid.toRows)
private def box12269_8_gram51_left : Option (Grid 12) := box12269_8_gram51_leftRows.map Grid.ofRows
private theorem box12269_8_gram51_left_eq : splitChild? row12269Orientation.signs box12269_8_gram51_run0 0 0 2 3 (54873979290382) false = box12269_8_gram51_left := by decide +kernel

private def box12269_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_8_gram51_run0 0 0 2 3 (54873979290382) true).map Grid.toRows)
private def box12269_8_gram51_right : Option (Grid 12) := box12269_8_gram51_rightRows.map Grid.ofRows
private theorem box12269_8_gram51_right_eq : splitChild? row12269Orientation.signs box12269_8_gram51_run0 0 0 2 3 (54873979290382) true = box12269_8_gram51_right := by decide +kernel

private def box12269_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram51_left.bind (run row12269Orientation.signs 3 0x906393b2b382))).map Grid.toRows)
private def box12269_8_gram52_run0 : Option (Grid 12) := box12269_8_gram52_run0Rows.map Grid.ofRows
private theorem box12269_8_gram52_run0_eq : (box12269_8_gram51_left.bind (run row12269Orientation.signs 3 0x906393b2b382)) = box12269_8_gram52_run0 := by decide +kernel

private theorem box12269_8_gram52_run : box12269_8_gram51_left.bind (run row12269Orientation.signs 3 0x906393b2b382) = box12269_8_gram52_run0 :=
  box12269_8_gram52_run0_eq

def box12269_8_gram52 : Tree 12 := .close 3 0x906393b2b382
private theorem box12269_8_gram52_checked : box12269_8_gram52.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box12269_8_gram52_run (by decide +kernel)

private def box12269_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram51_right.bind (run row12269Orientation.signs 5 0x21838162863261322130))).map Grid.toRows)
private def box12269_8_gram53_run0 : Option (Grid 12) := box12269_8_gram53_run0Rows.map Grid.ofRows
private theorem box12269_8_gram53_run0_eq : (box12269_8_gram51_right.bind (run row12269Orientation.signs 5 0x21838162863261322130)) = box12269_8_gram53_run0 := by decide +kernel

private theorem box12269_8_gram53_run : box12269_8_gram51_right.bind (run row12269Orientation.signs 5 0x21838162863261322130) = box12269_8_gram53_run0 :=
  box12269_8_gram53_run0_eq

def box12269_8_gram53 : Tree 12 := .close 5 0x21838162863261322130
private theorem box12269_8_gram53_checked : box12269_8_gram53.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram53_run (by decide +kernel)

def box12269_8_gram51 : Tree 12 := .split 1 0xb285 2 3 (54873979290382) box12269_8_gram52 box12269_8_gram53
private theorem box12269_8_gram51_checked : box12269_8_gram51.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram51_run box12269_8_gram51_left_eq box12269_8_gram51_right_eq box12269_8_gram52_checked box12269_8_gram53_checked

private def box12269_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram50_right.bind (run row12269Orientation.signs 2 0x80638620))).map Grid.toRows)
private def box12269_8_gram54_run0 : Option (Grid 12) := box12269_8_gram54_run0Rows.map Grid.ofRows
private theorem box12269_8_gram54_run0_eq : (box12269_8_gram50_right.bind (run row12269Orientation.signs 2 0x80638620)) = box12269_8_gram54_run0 := by decide +kernel

private theorem box12269_8_gram54_run : box12269_8_gram50_right.bind (run row12269Orientation.signs 2 0x80638620) = box12269_8_gram54_run0 :=
  box12269_8_gram54_run0_eq

def box12269_8_gram54 : Tree 12 := .close 2 0x80638620
private theorem box12269_8_gram54_checked : box12269_8_gram54.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram54_run (by decide +kernel)

def box12269_8_gram50 : Tree 12 := .split 1 0x6130 2 8 (-54873979622447) box12269_8_gram51 box12269_8_gram54
private theorem box12269_8_gram50_checked : box12269_8_gram50.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram50_run box12269_8_gram50_left_eq box12269_8_gram50_right_eq box12269_8_gram51_checked box12269_8_gram54_checked

private def box12269_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram49_right.bind (run row12269Orientation.signs 6 0x863086206082806260328630))).map Grid.toRows)
private def box12269_8_gram55_run0 : Option (Grid 12) := box12269_8_gram55_run0Rows.map Grid.ofRows
private theorem box12269_8_gram55_run0_eq : (box12269_8_gram49_right.bind (run row12269Orientation.signs 6 0x863086206082806260328630)) = box12269_8_gram55_run0 := by decide +kernel

private theorem box12269_8_gram55_run : box12269_8_gram49_right.bind (run row12269Orientation.signs 6 0x863086206082806260328630) = box12269_8_gram55_run0 :=
  box12269_8_gram55_run0_eq

def box12269_8_gram55 : Tree 12 := .close 6 0x863086206082806260328630
private theorem box12269_8_gram55_checked : box12269_8_gram55.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram55_run (by decide +kernel)

def box12269_8_gram49 : Tree 12 := .split 1 0x6032 3 6 (160892363325204) box12269_8_gram50 box12269_8_gram55
private theorem box12269_8_gram49_checked : box12269_8_gram49.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box12269_8_gram49_run box12269_8_gram49_left_eq box12269_8_gram49_right_eq box12269_8_gram50_checked box12269_8_gram55_checked

private def box12269_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_8_gram48_right.bind (run row12269Orientation.signs 16 0x8163618286328132823121303210816286326132213061203210213032102130))).map Grid.toRows)
private def box12269_8_gram56_run0 : Option (Grid 12) := box12269_8_gram56_run0Rows.map Grid.ofRows
private theorem box12269_8_gram56_run0_eq : (box12269_8_gram48_right.bind (run row12269Orientation.signs 16 0x8163618286328132823121303210816286326132213061203210213032102130)) = box12269_8_gram56_run0 := by decide +kernel

private theorem box12269_8_gram56_run : box12269_8_gram48_right.bind (run row12269Orientation.signs 16 0x8163618286328132823121303210816286326132213061203210213032102130) = box12269_8_gram56_run0 :=
  box12269_8_gram56_run0_eq

def box12269_8_gram56 : Tree 12 := .close 16 0x8163618286328132823121303210816286326132213061203210213032102130
private theorem box12269_8_gram56_checked : box12269_8_gram56.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box12269_8_gram56_run (by decide +kernel)

def box12269_8_gram48 : Tree 12 := .split 0 0x0 2 3 (87516924182672) box12269_8_gram49 box12269_8_gram56
private theorem box12269_8_gram48_checked : box12269_8_gram48.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box12269_8_gram48_run box12269_8_gram48_left_eq box12269_8_gram48_right_eq box12269_8_gram49_checked box12269_8_gram56_checked

def box12269_8_gram44 : Tree 12 := .split 1 0x8673 2 8 (-87516924846801) box12269_8_gram45 box12269_8_gram48
private theorem box12269_8_gram44_checked : box12269_8_gram44.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_8_gram44_run box12269_8_gram44_left_eq box12269_8_gram44_right_eq box12269_8_gram45_checked box12269_8_gram48_checked

def box12269_8_gram0 : Tree 12 := .split 2 0x32102130 3 6 (114671920349500) box12269_8_gram1 box12269_8_gram44
private theorem box12269_8_gram0_checked : box12269_8_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_8_start = true :=
  Tree.checkToFrom_split_eq box12269_8_gram0_run box12269_8_gram0_left_eq box12269_8_gram0_right_eq box12269_8_gram1_checked box12269_8_gram44_checked

def box12269_8 : CoherenceTree 12 := .box box12269_8_gram0

theorem box12269_8_checked : box12269_8.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12269_8_gram0)
    box12269_8_start_eq box12269_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
