module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12269_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12269_3_start : Option (Grid 12) := box12269_3_startRows.map Grid.ofRows
private theorem box12269_3_start_eq : (some (angleStart row12269Pattern row12269Cuts (204896190859312, 205265626766245))) = box12269_3_start := by decide +kernel

private def box12269_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_start.bind (run row12269Orientation.signs 3 0x321040312130))).map Grid.toRows)
private def box12269_3_gram0_run0 : Option (Grid 12) := box12269_3_gram0_run0Rows.map Grid.ofRows
private theorem box12269_3_gram0_run0_eq : (box12269_3_start.bind (run row12269Orientation.signs 3 0x321040312130)) = box12269_3_gram0_run0 := by decide +kernel

private theorem box12269_3_gram0_run : box12269_3_start.bind (run row12269Orientation.signs 3 0x321040312130) = box12269_3_gram0_run0 :=
  box12269_3_gram0_run0_eq

private def box12269_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram0_run0 0 0 3 6 (111046945961443) false).map Grid.toRows)
private def box12269_3_gram0_left : Option (Grid 12) := box12269_3_gram0_leftRows.map Grid.ofRows
private theorem box12269_3_gram0_left_eq : splitChild? row12269Orientation.signs box12269_3_gram0_run0 0 0 3 6 (111046945961443) false = box12269_3_gram0_left := by decide +kernel

private def box12269_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram0_run0 0 0 3 6 (111046945961443) true).map Grid.toRows)
private def box12269_3_gram0_right : Option (Grid 12) := box12269_3_gram0_rightRows.map Grid.ofRows
private theorem box12269_3_gram0_right_eq : splitChild? row12269Orientation.signs box12269_3_gram0_run0 0 0 3 6 (111046945961443) true = box12269_3_gram0_right := by decide +kernel

private theorem box12269_3_gram1_run : box12269_3_gram0_left.bind (run row12269Orientation.signs 0 0x0) = box12269_3_gram0_left :=
  run_from_zero row12269Orientation.signs 0 box12269_3_gram0_left

private def box12269_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram0_left 0 0 2 8 (-83458715433107) false).map Grid.toRows)
private def box12269_3_gram1_left : Option (Grid 12) := box12269_3_gram1_leftRows.map Grid.ofRows
private theorem box12269_3_gram1_left_eq : splitChild? row12269Orientation.signs box12269_3_gram0_left 0 0 2 8 (-83458715433107) false = box12269_3_gram1_left := by decide +kernel

private def box12269_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram0_left 0 0 2 8 (-83458715433107) true).map Grid.toRows)
private def box12269_3_gram1_right : Option (Grid 12) := box12269_3_gram1_rightRows.map Grid.ofRows
private theorem box12269_3_gram1_right_eq : splitChild? row12269Orientation.signs box12269_3_gram0_left 0 0 2 8 (-83458715433107) true = box12269_3_gram1_right := by decide +kernel

private def box12269_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram1_left.bind (run row12269Orientation.signs 11 0xb65232b882b5b285658282b5b28582b5b28582b5b285))).map Grid.toRows)
private def box12269_3_gram2_run0 : Option (Grid 12) := box12269_3_gram2_run0Rows.map Grid.ofRows
private theorem box12269_3_gram2_run0_eq : (box12269_3_gram1_left.bind (run row12269Orientation.signs 11 0xb65232b882b5b285658282b5b28582b5b28582b5b285)) = box12269_3_gram2_run0 := by decide +kernel

private theorem box12269_3_gram2_run : box12269_3_gram1_left.bind (run row12269Orientation.signs 11 0xb65232b882b5b285658282b5b28582b5b28582b5b285) = box12269_3_gram2_run0 :=
  box12269_3_gram2_run0_eq

private def box12269_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram2_run0 0 0 2 3 (80554302367617) false).map Grid.toRows)
private def box12269_3_gram2_left : Option (Grid 12) := box12269_3_gram2_leftRows.map Grid.ofRows
private theorem box12269_3_gram2_left_eq : splitChild? row12269Orientation.signs box12269_3_gram2_run0 0 0 2 3 (80554302367617) false = box12269_3_gram2_left := by decide +kernel

private def box12269_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram2_run0 0 0 2 3 (80554302367617) true).map Grid.toRows)
private def box12269_3_gram2_right : Option (Grid 12) := box12269_3_gram2_rightRows.map Grid.ofRows
private theorem box12269_3_gram2_right_eq : splitChild? row12269Orientation.signs box12269_3_gram2_run0 0 0 2 3 (80554302367617) true = box12269_3_gram2_right := by decide +kernel

private def box12269_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram2_left.bind (run row12269Orientation.signs 5 0x608286b2b632b083b382))).map Grid.toRows)
private def box12269_3_gram3_run0 : Option (Grid 12) := box12269_3_gram3_run0Rows.map Grid.ofRows
private theorem box12269_3_gram3_run0_eq : (box12269_3_gram2_left.bind (run row12269Orientation.signs 5 0x608286b2b632b083b382)) = box12269_3_gram3_run0 := by decide +kernel

private theorem box12269_3_gram3_run : box12269_3_gram2_left.bind (run row12269Orientation.signs 5 0x608286b2b632b083b382) = box12269_3_gram3_run0 :=
  box12269_3_gram3_run0_eq

private def box12269_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram3_run0 0 0 3 6 (62996927464603) false).map Grid.toRows)
private def box12269_3_gram3_left : Option (Grid 12) := box12269_3_gram3_leftRows.map Grid.ofRows
private theorem box12269_3_gram3_left_eq : splitChild? row12269Orientation.signs box12269_3_gram3_run0 0 0 3 6 (62996927464603) false = box12269_3_gram3_left := by decide +kernel

private def box12269_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram3_run0 0 0 3 6 (62996927464603) true).map Grid.toRows)
private def box12269_3_gram3_right : Option (Grid 12) := box12269_3_gram3_rightRows.map Grid.ofRows
private theorem box12269_3_gram3_right_eq : splitChild? row12269Orientation.signs box12269_3_gram3_run0 0 0 3 6 (62996927464603) true = box12269_3_gram3_right := by decide +kernel

private def box12269_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram3_left.bind (run row12269Orientation.signs 27 0xa763a3b263b2b382b362a2b0a3b7b6a7a276a0767263b082b732a67161307296b3869286328680637063638260828632328686b2b632))).map Grid.toRows)
private def box12269_3_gram4_run0 : Option (Grid 12) := box12269_3_gram4_run0Rows.map Grid.ofRows
private theorem box12269_3_gram4_run0_eq : (box12269_3_gram3_left.bind (run row12269Orientation.signs 27 0xa763a3b263b2b382b362a2b0a3b7b6a7a276a0767263b082b732a67161307296b3869286328680637063638260828632328686b2b632)) = box12269_3_gram4_run0 := by decide +kernel

private theorem box12269_3_gram4_run : box12269_3_gram3_left.bind (run row12269Orientation.signs 27 0xa763a3b263b2b382b362a2b0a3b7b6a7a276a0767263b082b732a67161307296b3869286328680637063638260828632328686b2b632) = box12269_3_gram4_run0 :=
  box12269_3_gram4_run0_eq

def box12269_3_gram4 : Tree 12 := .close 27 0xa763a3b263b2b382b362a2b0a3b7b6a7a276a0767263b082b732a67161307296b3869286328680637063638260828632328686b2b632
private theorem box12269_3_gram4_checked : box12269_3_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box12269_3_gram4_run (by decide +kernel)

private def box12269_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram3_right.bind (run row12269Orientation.signs 4 0x63b2b68286323260))).map Grid.toRows)
private def box12269_3_gram5_run0 : Option (Grid 12) := box12269_3_gram5_run0Rows.map Grid.ofRows
private theorem box12269_3_gram5_run0_eq : (box12269_3_gram3_right.bind (run row12269Orientation.signs 4 0x63b2b68286323260)) = box12269_3_gram5_run0 := by decide +kernel

private theorem box12269_3_gram5_run : box12269_3_gram3_right.bind (run row12269Orientation.signs 4 0x63b2b68286323260) = box12269_3_gram5_run0 :=
  box12269_3_gram5_run0_eq

def box12269_3_gram5 : Tree 12 := .close 4 0x63b2b68286323260
private theorem box12269_3_gram5_checked : box12269_3_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box12269_3_gram5_run (by decide +kernel)

def box12269_3_gram3 : Tree 12 := .split 5 0x608286b2b632b083b382 3 6 (62996927464603) box12269_3_gram4 box12269_3_gram5
private theorem box12269_3_gram3_checked : box12269_3_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_3_gram3_run box12269_3_gram3_left_eq box12269_3_gram3_right_eq box12269_3_gram4_checked box12269_3_gram5_checked

private def box12269_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram2_right.bind (run row12269Orientation.signs 32 0xa763a3b263b2b362b6a7a276a6b363b2a671a3b7b6a761828132a671b72181b261b2b382b1828652b6326532b13281322130321053b8b6a772b3b382a671b7212130b320b1203210b182b082813261328032b02121303210b182213061203210b183b382813260322130))).map Grid.toRows)
private def box12269_3_gram6_run0 : Option (Grid 12) := box12269_3_gram6_run0Rows.map Grid.ofRows
private theorem box12269_3_gram6_run0_eq : (box12269_3_gram2_right.bind (run row12269Orientation.signs 32 0xa763a3b263b2b362b6a7a276a6b363b2a671a3b7b6a761828132a671b72181b261b2b382b1828652b6326532b13281322130321053b8b6a772b3b382a671b7212130b320b1203210b182b082813261328032b02121303210b182213061203210b183b382813260322130)) = box12269_3_gram6_run0 := by decide +kernel

private def box12269_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram6_run0.bind (run row12269Orientation.signs 21 0xa763a3b263b2b362b6a7a276a6b363b2a671a3b7b6a761828132a671b72181b261b2b382b1828652b632))).map Grid.toRows)
private def box12269_3_gram6_run32 : Option (Grid 12) := box12269_3_gram6_run32Rows.map Grid.ofRows
private theorem box12269_3_gram6_run32_eq : (box12269_3_gram6_run0.bind (run row12269Orientation.signs 21 0xa763a3b263b2b362b6a7a276a6b363b2a671a3b7b6a761828132a671b72181b261b2b382b1828652b632)) = box12269_3_gram6_run32 := by decide +kernel

private theorem box12269_3_gram6_run : box12269_3_gram2_right.bind (run row12269Orientation.signs 53 0xa763a3b263b2b362b6a7a276a6b363b2a671a3b7b6a761828132a671b72181b261b2b382b1828652b6326532b13281322130321053b8b6a772b3b382a671b7212130b320b1203210b182b082813261328032b02121303210b182213061203210b183b382813260322130) = box12269_3_gram6_run32 :=
  run_from_eq row12269Orientation.signs 32 21 0xa763a3b263b2b362b6a7a276a6b363b2a671a3b7b6a761828132a671b72181b261b2b382b1828652b6326532b13281322130321053b8b6a772b3b382a671b7212130b320b1203210b182b082813261328032b02121303210b182213061203210b183b382813260322130 box12269_3_gram6_run0_eq (box12269_3_gram6_run32_eq)

def box12269_3_gram6 : Tree 12 := .close 53 0xa763a3b263b2b362b6a7a276a6b363b2a671a3b7b6a761828132a671b72181b261b2b382b1828652b6326532b13281322130321053b8b6a772b3b382a671b7212130b320b1203210b182b082813261328032b02121303210b182213061203210b183b382813260322130
private theorem box12269_3_gram6_checked : box12269_3_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box12269_3_gram6_run (by decide +kernel)

def box12269_3_gram2 : Tree 12 := .split 11 0xb65232b882b5b285658282b5b28582b5b28582b5b285 2 3 (80554302367617) box12269_3_gram3 box12269_3_gram6
private theorem box12269_3_gram2_checked : box12269_3_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_3_gram2_run box12269_3_gram2_left_eq box12269_3_gram2_right_eq box12269_3_gram3_checked box12269_3_gram6_checked

private def box12269_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram1_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_3_gram7_run0 : Option (Grid 12) := box12269_3_gram7_run0Rows.map Grid.ofRows
private theorem box12269_3_gram7_run0_eq : (box12269_3_gram1_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_3_gram7_run0 := by decide +kernel

private theorem box12269_3_gram7_run : box12269_3_gram1_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_3_gram7_run0 :=
  box12269_3_gram7_run0_eq

private def box12269_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram7_run0 0 0 2 3 (83458714825123) false).map Grid.toRows)
private def box12269_3_gram7_left : Option (Grid 12) := box12269_3_gram7_leftRows.map Grid.ofRows
private theorem box12269_3_gram7_left_eq : splitChild? row12269Orientation.signs box12269_3_gram7_run0 0 0 2 3 (83458714825123) false = box12269_3_gram7_left := by decide +kernel

private def box12269_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram7_run0 0 0 2 3 (83458714825123) true).map Grid.toRows)
private def box12269_3_gram7_right : Option (Grid 12) := box12269_3_gram7_rightRows.map Grid.ofRows
private theorem box12269_3_gram7_right_eq : splitChild? row12269Orientation.signs box12269_3_gram7_run0 0 0 2 3 (83458714825123) true = box12269_3_gram7_right := by decide +kernel

private def box12269_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram7_left.bind (run row12269Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12269_3_gram8_run0 : Option (Grid 12) := box12269_3_gram8_run0Rows.map Grid.ofRows
private theorem box12269_3_gram8_run0_eq : (box12269_3_gram7_left.bind (run row12269Orientation.signs 1 0x2130)) = box12269_3_gram8_run0 := by decide +kernel

private theorem box12269_3_gram8_run : box12269_3_gram7_left.bind (run row12269Orientation.signs 1 0x2130) = box12269_3_gram8_run0 :=
  box12269_3_gram8_run0_eq

private def box12269_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram8_run0 0 0 3 6 (63937605559042) false).map Grid.toRows)
private def box12269_3_gram8_left : Option (Grid 12) := box12269_3_gram8_leftRows.map Grid.ofRows
private theorem box12269_3_gram8_left_eq : splitChild? row12269Orientation.signs box12269_3_gram8_run0 0 0 3 6 (63937605559042) false = box12269_3_gram8_left := by decide +kernel

private def box12269_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram8_run0 0 0 3 6 (63937605559042) true).map Grid.toRows)
private def box12269_3_gram8_right : Option (Grid 12) := box12269_3_gram8_rightRows.map Grid.ofRows
private theorem box12269_3_gram8_right_eq : splitChild? row12269Orientation.signs box12269_3_gram8_run0 0 0 3 6 (63937605559042) true = box12269_3_gram8_right := by decide +kernel

private def box12269_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram8_left.bind (run row12269Orientation.signs 18 0x613064b9b685b28582636582b0828652b05265323286b285826350636082865265326032))).map Grid.toRows)
private def box12269_3_gram9_run0 : Option (Grid 12) := box12269_3_gram9_run0Rows.map Grid.ofRows
private theorem box12269_3_gram9_run0_eq : (box12269_3_gram8_left.bind (run row12269Orientation.signs 18 0x613064b9b685b28582636582b0828652b05265323286b285826350636082865265326032)) = box12269_3_gram9_run0 := by decide +kernel

private theorem box12269_3_gram9_run : box12269_3_gram8_left.bind (run row12269Orientation.signs 18 0x613064b9b685b28582636582b0828652b05265323286b285826350636082865265326032) = box12269_3_gram9_run0 :=
  box12269_3_gram9_run0_eq

private def box12269_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram9_run0 0 0 2 3 (58187887310986) false).map Grid.toRows)
private def box12269_3_gram9_left : Option (Grid 12) := box12269_3_gram9_leftRows.map Grid.ofRows
private theorem box12269_3_gram9_left_eq : splitChild? row12269Orientation.signs box12269_3_gram9_run0 0 0 2 3 (58187887310986) false = box12269_3_gram9_left := by decide +kernel

private def box12269_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram9_run0 0 0 2 3 (58187887310986) true).map Grid.toRows)
private def box12269_3_gram9_right : Option (Grid 12) := box12269_3_gram9_rightRows.map Grid.ofRows
private theorem box12269_3_gram9_right_eq : splitChild? row12269Orientation.signs box12269_3_gram9_run0 0 0 2 3 (58187887310986) true = box12269_3_gram9_right := by decide +kernel

private def box12269_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram9_left.bind (run row12269Orientation.signs 2 0x86326320))).map Grid.toRows)
private def box12269_3_gram10_run0 : Option (Grid 12) := box12269_3_gram10_run0Rows.map Grid.ofRows
private theorem box12269_3_gram10_run0_eq : (box12269_3_gram9_left.bind (run row12269Orientation.signs 2 0x86326320)) = box12269_3_gram10_run0 := by decide +kernel

private theorem box12269_3_gram10_run : box12269_3_gram9_left.bind (run row12269Orientation.signs 2 0x86326320) = box12269_3_gram10_run0 :=
  box12269_3_gram10_run0_eq

def box12269_3_gram10 : Tree 12 := .close 2 0x86326320
private theorem box12269_3_gram10_checked : box12269_3_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box12269_3_gram10_run (by decide +kernel)

private def box12269_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram9_right.bind (run row12269Orientation.signs 31 0x643264814281846184314321421043ba64b9a3b64296b386a376927692b3b68361839763826372638163b65393b2b382638261828652653281322130b320))).map Grid.toRows)
private def box12269_3_gram11_run0 : Option (Grid 12) := box12269_3_gram11_run0Rows.map Grid.ofRows
private theorem box12269_3_gram11_run0_eq : (box12269_3_gram9_right.bind (run row12269Orientation.signs 31 0x643264814281846184314321421043ba64b9a3b64296b386a376927692b3b68361839763826372638163b65393b2b382638261828652653281322130b320)) = box12269_3_gram11_run0 := by decide +kernel

private theorem box12269_3_gram11_run : box12269_3_gram9_right.bind (run row12269Orientation.signs 31 0x643264814281846184314321421043ba64b9a3b64296b386a376927692b3b68361839763826372638163b65393b2b382638261828652653281322130b320) = box12269_3_gram11_run0 :=
  box12269_3_gram11_run0_eq

def box12269_3_gram11 : Tree 12 := .close 31 0x643264814281846184314321421043ba64b9a3b64296b386a376927692b3b68361839763826372638163b65393b2b382638261828652653281322130b320
private theorem box12269_3_gram11_checked : box12269_3_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box12269_3_gram11_run (by decide +kernel)

def box12269_3_gram9 : Tree 12 := .split 18 0x613064b9b685b28582636582b0828652b05265323286b285826350636082865265326032 2 3 (58187887310986) box12269_3_gram10 box12269_3_gram11
private theorem box12269_3_gram9_checked : box12269_3_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box12269_3_gram9_run box12269_3_gram9_left_eq box12269_3_gram9_right_eq box12269_3_gram10_checked box12269_3_gram11_checked

private def box12269_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram8_right.bind (run row12269Orientation.signs 2 0x72636032))).map Grid.toRows)
private def box12269_3_gram12_run0 : Option (Grid 12) := box12269_3_gram12_run0Rows.map Grid.ofRows
private theorem box12269_3_gram12_run0_eq : (box12269_3_gram8_right.bind (run row12269Orientation.signs 2 0x72636032)) = box12269_3_gram12_run0 := by decide +kernel

private theorem box12269_3_gram12_run : box12269_3_gram8_right.bind (run row12269Orientation.signs 2 0x72636032) = box12269_3_gram12_run0 :=
  box12269_3_gram12_run0_eq

private def box12269_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram12_run0 0 0 2 8 (-50143490294875) false).map Grid.toRows)
private def box12269_3_gram12_left : Option (Grid 12) := box12269_3_gram12_leftRows.map Grid.ofRows
private theorem box12269_3_gram12_left_eq : splitChild? row12269Orientation.signs box12269_3_gram12_run0 0 0 2 8 (-50143490294875) false = box12269_3_gram12_left := by decide +kernel

private def box12269_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram12_run0 0 0 2 8 (-50143490294875) true).map Grid.toRows)
private def box12269_3_gram12_right : Option (Grid 12) := box12269_3_gram12_rightRows.map Grid.ofRows
private theorem box12269_3_gram12_right_eq : splitChild? row12269Orientation.signs box12269_3_gram12_run0 0 0 2 8 (-50143490294875) true = box12269_3_gram12_right := by decide +kernel

private def box12269_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram12_left.bind (run row12269Orientation.signs 11 0x863263b832b8b38686b3b632b620b082b083b382b285))).map Grid.toRows)
private def box12269_3_gram13_run0 : Option (Grid 12) := box12269_3_gram13_run0Rows.map Grid.ofRows
private theorem box12269_3_gram13_run0_eq : (box12269_3_gram12_left.bind (run row12269Orientation.signs 11 0x863263b832b8b38686b3b632b620b082b083b382b285)) = box12269_3_gram13_run0 := by decide +kernel

private theorem box12269_3_gram13_run : box12269_3_gram12_left.bind (run row12269Orientation.signs 11 0x863263b832b8b38686b3b632b620b082b083b382b285) = box12269_3_gram13_run0 :=
  box12269_3_gram13_run0_eq

def box12269_3_gram13 : Tree 12 := .close 11 0x863263b832b8b38686b3b632b620b082b083b382b285
private theorem box12269_3_gram13_checked : box12269_3_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box12269_3_gram13_run (by decide +kernel)

private def box12269_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram12_right.bind (run row12269Orientation.signs 7 0x8231213032102183817287628620))).map Grid.toRows)
private def box12269_3_gram14_run0 : Option (Grid 12) := box12269_3_gram14_run0Rows.map Grid.ofRows
private theorem box12269_3_gram14_run0_eq : (box12269_3_gram12_right.bind (run row12269Orientation.signs 7 0x8231213032102183817287628620)) = box12269_3_gram14_run0 := by decide +kernel

private theorem box12269_3_gram14_run : box12269_3_gram12_right.bind (run row12269Orientation.signs 7 0x8231213032102183817287628620) = box12269_3_gram14_run0 :=
  box12269_3_gram14_run0_eq

def box12269_3_gram14 : Tree 12 := .close 7 0x8231213032102183817287628620
private theorem box12269_3_gram14_checked : box12269_3_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box12269_3_gram14_run (by decide +kernel)

def box12269_3_gram12 : Tree 12 := .split 2 0x72636032 2 8 (-50143490294875) box12269_3_gram13 box12269_3_gram14
private theorem box12269_3_gram12_checked : box12269_3_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box12269_3_gram12_run box12269_3_gram12_left_eq box12269_3_gram12_right_eq box12269_3_gram13_checked box12269_3_gram14_checked

def box12269_3_gram8 : Tree 12 := .split 1 0x2130 3 6 (63937605559042) box12269_3_gram9 box12269_3_gram12
private theorem box12269_3_gram8_checked : box12269_3_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box12269_3_gram8_run box12269_3_gram8_left_eq box12269_3_gram8_right_eq box12269_3_gram9_checked box12269_3_gram12_checked

private def box12269_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram7_right.bind (run row12269Orientation.signs 13 0x321021303210b183813261322130321021306120321060322130))).map Grid.toRows)
private def box12269_3_gram15_run0 : Option (Grid 12) := box12269_3_gram15_run0Rows.map Grid.ofRows
private theorem box12269_3_gram15_run0_eq : (box12269_3_gram7_right.bind (run row12269Orientation.signs 13 0x321021303210b183813261322130321021306120321060322130)) = box12269_3_gram15_run0 := by decide +kernel

private theorem box12269_3_gram15_run : box12269_3_gram7_right.bind (run row12269Orientation.signs 13 0x321021303210b183813261322130321021306120321060322130) = box12269_3_gram15_run0 :=
  box12269_3_gram15_run0_eq

private def box12269_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram15_run0 0 0 3 6 (63937605559042) false).map Grid.toRows)
private def box12269_3_gram15_left : Option (Grid 12) := box12269_3_gram15_leftRows.map Grid.ofRows
private theorem box12269_3_gram15_left_eq : splitChild? row12269Orientation.signs box12269_3_gram15_run0 0 0 3 6 (63937605559042) false = box12269_3_gram15_left := by decide +kernel

private def box12269_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram15_run0 0 0 3 6 (63937605559042) true).map Grid.toRows)
private def box12269_3_gram15_right : Option (Grid 12) := box12269_3_gram15_rightRows.map Grid.ofRows
private theorem box12269_3_gram15_right_eq : splitChild? row12269Orientation.signs box12269_3_gram15_run0 0 0 3 6 (63937605559042) true = box12269_3_gram15_right := by decide +kernel

private def box12269_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram15_left.bind (run row12269Orientation.signs 3 0x726386526532))).map Grid.toRows)
private def box12269_3_gram16_run0 : Option (Grid 12) := box12269_3_gram16_run0Rows.map Grid.ofRows
private theorem box12269_3_gram16_run0_eq : (box12269_3_gram15_left.bind (run row12269Orientation.signs 3 0x726386526532)) = box12269_3_gram16_run0 := by decide +kernel

private theorem box12269_3_gram16_run : box12269_3_gram15_left.bind (run row12269Orientation.signs 3 0x726386526532) = box12269_3_gram16_run0 :=
  box12269_3_gram16_run0_eq

private def box12269_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram16_run0 0 0 2 8 (-50143490294875) false).map Grid.toRows)
private def box12269_3_gram16_left : Option (Grid 12) := box12269_3_gram16_leftRows.map Grid.ofRows
private theorem box12269_3_gram16_left_eq : splitChild? row12269Orientation.signs box12269_3_gram16_run0 0 0 2 8 (-50143490294875) false = box12269_3_gram16_left := by decide +kernel

private def box12269_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram16_run0 0 0 2 8 (-50143490294875) true).map Grid.toRows)
private def box12269_3_gram16_right : Option (Grid 12) := box12269_3_gram16_rightRows.map Grid.ofRows
private theorem box12269_3_gram16_right_eq : splitChild? row12269Orientation.signs box12269_3_gram16_run0 0 0 2 8 (-50143490294875) true = box12269_3_gram16_right := by decide +kernel

private def box12269_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram16_left.bind (run row12269Orientation.signs 23 0xb3a7a3b6a6b36382b3628621a3b7b6a7619491b2b76264b9b6a7b732b632b382a671b321b685b285b18261828132))).map Grid.toRows)
private def box12269_3_gram17_run0 : Option (Grid 12) := box12269_3_gram17_run0Rows.map Grid.ofRows
private theorem box12269_3_gram17_run0_eq : (box12269_3_gram16_left.bind (run row12269Orientation.signs 23 0xb3a7a3b6a6b36382b3628621a3b7b6a7619491b2b76264b9b6a7b732b632b382a671b321b685b285b18261828132)) = box12269_3_gram17_run0 := by decide +kernel

private theorem box12269_3_gram17_run : box12269_3_gram16_left.bind (run row12269Orientation.signs 23 0xb3a7a3b6a6b36382b3628621a3b7b6a7619491b2b76264b9b6a7b732b632b382a671b321b685b285b18261828132) = box12269_3_gram17_run0 :=
  box12269_3_gram17_run0_eq

def box12269_3_gram17 : Tree 12 := .close 23 0xb3a7a3b6a6b36382b3628621a3b7b6a7619491b2b76264b9b6a7b732b632b382a671b321b685b285b18261828132
private theorem box12269_3_gram17_checked : box12269_3_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box12269_3_gram17_run (by decide +kernel)

private def box12269_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram16_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_3_gram18_run0 : Option (Grid 12) := box12269_3_gram18_run0Rows.map Grid.ofRows
private theorem box12269_3_gram18_run0_eq : (box12269_3_gram16_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_3_gram18_run0 := by decide +kernel

private theorem box12269_3_gram18_run : box12269_3_gram16_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_3_gram18_run0 :=
  box12269_3_gram18_run0_eq

def box12269_3_gram18 : Tree 12 := .close 2 0x86528632
private theorem box12269_3_gram18_checked : box12269_3_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box12269_3_gram18_run (by decide +kernel)

def box12269_3_gram16 : Tree 12 := .split 3 0x726386526532 2 8 (-50143490294875) box12269_3_gram17 box12269_3_gram18
private theorem box12269_3_gram16_checked : box12269_3_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box12269_3_gram16_run box12269_3_gram16_left_eq box12269_3_gram16_right_eq box12269_3_gram17_checked box12269_3_gram18_checked

private def box12269_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram15_right.bind (run row12269Orientation.signs 6 0x862161838162863261328631))).map Grid.toRows)
private def box12269_3_gram19_run0 : Option (Grid 12) := box12269_3_gram19_run0Rows.map Grid.ofRows
private theorem box12269_3_gram19_run0_eq : (box12269_3_gram15_right.bind (run row12269Orientation.signs 6 0x862161838162863261328631)) = box12269_3_gram19_run0 := by decide +kernel

private theorem box12269_3_gram19_run : box12269_3_gram15_right.bind (run row12269Orientation.signs 6 0x862161838162863261328631) = box12269_3_gram19_run0 :=
  box12269_3_gram19_run0_eq

def box12269_3_gram19 : Tree 12 := .close 6 0x862161838162863261328631
private theorem box12269_3_gram19_checked : box12269_3_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box12269_3_gram19_run (by decide +kernel)

def box12269_3_gram15 : Tree 12 := .split 13 0x321021303210b183813261322130321021306120321060322130 3 6 (63937605559042) box12269_3_gram16 box12269_3_gram19
private theorem box12269_3_gram15_checked : box12269_3_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box12269_3_gram15_run box12269_3_gram15_left_eq box12269_3_gram15_right_eq box12269_3_gram16_checked box12269_3_gram19_checked

def box12269_3_gram7 : Tree 12 := .split 1 0xb285 2 3 (83458714825123) box12269_3_gram8 box12269_3_gram15
private theorem box12269_3_gram7_checked : box12269_3_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_3_gram7_run box12269_3_gram7_left_eq box12269_3_gram7_right_eq box12269_3_gram8_checked box12269_3_gram15_checked

def box12269_3_gram1 : Tree 12 := .split 0 0x0 2 8 (-83458715433107) box12269_3_gram2 box12269_3_gram7
private theorem box12269_3_gram1_checked : box12269_3_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_3_gram1_run box12269_3_gram1_left_eq box12269_3_gram1_right_eq box12269_3_gram2_checked box12269_3_gram7_checked

private def box12269_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_3_gram20_run0 : Option (Grid 12) := box12269_3_gram20_run0Rows.map Grid.ofRows
private theorem box12269_3_gram20_run0_eq : (box12269_3_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_3_gram20_run0 := by decide +kernel

private theorem box12269_3_gram20_run : box12269_3_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_3_gram20_run0 :=
  box12269_3_gram20_run0_eq

private def box12269_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram20_run0 0 0 2 8 (-83458715433107) false).map Grid.toRows)
private def box12269_3_gram20_left : Option (Grid 12) := box12269_3_gram20_leftRows.map Grid.ofRows
private theorem box12269_3_gram20_left_eq : splitChild? row12269Orientation.signs box12269_3_gram20_run0 0 0 2 8 (-83458715433107) false = box12269_3_gram20_left := by decide +kernel

private def box12269_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram20_run0 0 0 2 8 (-83458715433107) true).map Grid.toRows)
private def box12269_3_gram20_right : Option (Grid 12) := box12269_3_gram20_rightRows.map Grid.ofRows
private theorem box12269_3_gram20_right_eq : splitChild? row12269Orientation.signs box12269_3_gram20_run0 0 0 2 8 (-83458715433107) true = box12269_3_gram20_right := by decide +kernel

private def box12269_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram20_left.bind (run row12269Orientation.signs 8 0x82b5b285b65282b5b285658282b5b285))).map Grid.toRows)
private def box12269_3_gram21_run0 : Option (Grid 12) := box12269_3_gram21_run0Rows.map Grid.ofRows
private theorem box12269_3_gram21_run0_eq : (box12269_3_gram20_left.bind (run row12269Orientation.signs 8 0x82b5b285b65282b5b285658282b5b285)) = box12269_3_gram21_run0 := by decide +kernel

private theorem box12269_3_gram21_run : box12269_3_gram20_left.bind (run row12269Orientation.signs 8 0x82b5b285b65282b5b285658282b5b285) = box12269_3_gram21_run0 :=
  box12269_3_gram21_run0_eq

private def box12269_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram21_run0 0 0 2 3 (80554302367617) false).map Grid.toRows)
private def box12269_3_gram21_left : Option (Grid 12) := box12269_3_gram21_leftRows.map Grid.ofRows
private theorem box12269_3_gram21_left_eq : splitChild? row12269Orientation.signs box12269_3_gram21_run0 0 0 2 3 (80554302367617) false = box12269_3_gram21_left := by decide +kernel

private def box12269_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram21_run0 0 0 2 3 (80554302367617) true).map Grid.toRows)
private def box12269_3_gram21_right : Option (Grid 12) := box12269_3_gram21_rightRows.map Grid.ofRows
private theorem box12269_3_gram21_right_eq : splitChild? row12269Orientation.signs box12269_3_gram21_run0 0 0 2 3 (80554302367617) true = box12269_3_gram21_right := by decide +kernel

private def box12269_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram21_left.bind (run row12269Orientation.signs 14 0x906393b263b2b63263b83298b38692b3b68393b2b682b38293628632))).map Grid.toRows)
private def box12269_3_gram22_run0 : Option (Grid 12) := box12269_3_gram22_run0Rows.map Grid.ofRows
private theorem box12269_3_gram22_run0_eq : (box12269_3_gram21_left.bind (run row12269Orientation.signs 14 0x906393b263b2b63263b83298b38692b3b68393b2b682b38293628632)) = box12269_3_gram22_run0 := by decide +kernel

private theorem box12269_3_gram22_run : box12269_3_gram21_left.bind (run row12269Orientation.signs 14 0x906393b263b2b63263b83298b38692b3b68393b2b682b38293628632) = box12269_3_gram22_run0 :=
  box12269_3_gram22_run0_eq

def box12269_3_gram22 : Tree 12 := .close 14 0x906393b263b2b63263b83298b38692b3b68393b2b682b38293628632
private theorem box12269_3_gram22_checked : box12269_3_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box12269_3_gram22_run (by decide +kernel)

private def box12269_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram21_right.bind (run row12269Orientation.signs 23 0x10737063608271627062863261328032603272b121303210b182816286326132213061203210b183b38281322130))).map Grid.toRows)
private def box12269_3_gram23_run0 : Option (Grid 12) := box12269_3_gram23_run0Rows.map Grid.ofRows
private theorem box12269_3_gram23_run0_eq : (box12269_3_gram21_right.bind (run row12269Orientation.signs 23 0x10737063608271627062863261328032603272b121303210b182816286326132213061203210b183b38281322130)) = box12269_3_gram23_run0 := by decide +kernel

private theorem box12269_3_gram23_run : box12269_3_gram21_right.bind (run row12269Orientation.signs 23 0x10737063608271627062863261328032603272b121303210b182816286326132213061203210b183b38281322130) = box12269_3_gram23_run0 :=
  box12269_3_gram23_run0_eq

def box12269_3_gram23 : Tree 12 := .close 23 0x10737063608271627062863261328032603272b121303210b182816286326132213061203210b183b38281322130
private theorem box12269_3_gram23_checked : box12269_3_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box12269_3_gram23_run (by decide +kernel)

def box12269_3_gram21 : Tree 12 := .split 8 0x82b5b285b65282b5b285658282b5b285 2 3 (80554302367617) box12269_3_gram22 box12269_3_gram23
private theorem box12269_3_gram21_checked : box12269_3_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box12269_3_gram21_run box12269_3_gram21_left_eq box12269_3_gram21_right_eq box12269_3_gram22_checked box12269_3_gram23_checked

private theorem box12269_3_gram24_run : box12269_3_gram20_right.bind (run row12269Orientation.signs 0 0x0) = box12269_3_gram20_right :=
  run_from_zero row12269Orientation.signs 0 box12269_3_gram20_right

private def box12269_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram20_right 0 0 2 3 (83458714825123) false).map Grid.toRows)
private def box12269_3_gram24_left : Option (Grid 12) := box12269_3_gram24_leftRows.map Grid.ofRows
private theorem box12269_3_gram24_left_eq : splitChild? row12269Orientation.signs box12269_3_gram20_right 0 0 2 3 (83458714825123) false = box12269_3_gram24_left := by decide +kernel

private def box12269_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram20_right 0 0 2 3 (83458714825123) true).map Grid.toRows)
private def box12269_3_gram24_right : Option (Grid 12) := box12269_3_gram24_rightRows.map Grid.ofRows
private theorem box12269_3_gram24_right_eq : splitChild? row12269Orientation.signs box12269_3_gram20_right 0 0 2 3 (83458714825123) true = box12269_3_gram24_right := by decide +kernel

private def box12269_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram24_left.bind (run row12269Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12269_3_gram25_run0 : Option (Grid 12) := box12269_3_gram25_run0Rows.map Grid.ofRows
private theorem box12269_3_gram25_run0_eq : (box12269_3_gram24_left.bind (run row12269Orientation.signs 1 0x6032)) = box12269_3_gram25_run0 := by decide +kernel

private theorem box12269_3_gram25_run : box12269_3_gram24_left.bind (run row12269Orientation.signs 1 0x6032) = box12269_3_gram25_run0 :=
  box12269_3_gram25_run0_eq

private def box12269_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram25_run0 0 0 3 6 (158156286363844) false).map Grid.toRows)
private def box12269_3_gram25_left : Option (Grid 12) := box12269_3_gram25_leftRows.map Grid.ofRows
private theorem box12269_3_gram25_left_eq : splitChild? row12269Orientation.signs box12269_3_gram25_run0 0 0 3 6 (158156286363844) false = box12269_3_gram25_left := by decide +kernel

private def box12269_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram25_run0 0 0 3 6 (158156286363844) true).map Grid.toRows)
private def box12269_3_gram25_right : Option (Grid 12) := box12269_3_gram25_rightRows.map Grid.ofRows
private theorem box12269_3_gram25_right_eq : splitChild? row12269Orientation.signs box12269_3_gram25_run0 0 0 3 6 (158156286363844) true = box12269_3_gram25_right := by decide +kernel

private theorem box12269_3_gram26_run : box12269_3_gram25_left.bind (run row12269Orientation.signs 0 0x0) = box12269_3_gram25_left :=
  run_from_zero row12269Orientation.signs 0 box12269_3_gram25_left

private def box12269_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram25_left 0 0 2 8 (-50143490294875) false).map Grid.toRows)
private def box12269_3_gram26_left : Option (Grid 12) := box12269_3_gram26_leftRows.map Grid.ofRows
private theorem box12269_3_gram26_left_eq : splitChild? row12269Orientation.signs box12269_3_gram25_left 0 0 2 8 (-50143490294875) false = box12269_3_gram26_left := by decide +kernel

private def box12269_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_3_gram25_left 0 0 2 8 (-50143490294875) true).map Grid.toRows)
private def box12269_3_gram26_right : Option (Grid 12) := box12269_3_gram26_rightRows.map Grid.ofRows
private theorem box12269_3_gram26_right_eq : splitChild? row12269Orientation.signs box12269_3_gram25_left 0 0 2 8 (-50143490294875) true = box12269_3_gram26_right := by decide +kernel

private def box12269_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram26_left.bind (run row12269Orientation.signs 9 0x906393b232b6b683b382b652b28565828632))).map Grid.toRows)
private def box12269_3_gram27_run0 : Option (Grid 12) := box12269_3_gram27_run0Rows.map Grid.ofRows
private theorem box12269_3_gram27_run0_eq : (box12269_3_gram26_left.bind (run row12269Orientation.signs 9 0x906393b232b6b683b382b652b28565828632)) = box12269_3_gram27_run0 := by decide +kernel

private theorem box12269_3_gram27_run : box12269_3_gram26_left.bind (run row12269Orientation.signs 9 0x906393b232b6b683b382b652b28565828632) = box12269_3_gram27_run0 :=
  box12269_3_gram27_run0_eq

def box12269_3_gram27 : Tree 12 := .close 9 0x906393b232b6b683b382b652b28565828632
private theorem box12269_3_gram27_checked : box12269_3_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box12269_3_gram27_run (by decide +kernel)

private def box12269_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram26_right.bind (run row12269Orientation.signs 2 0x80638620))).map Grid.toRows)
private def box12269_3_gram28_run0 : Option (Grid 12) := box12269_3_gram28_run0Rows.map Grid.ofRows
private theorem box12269_3_gram28_run0_eq : (box12269_3_gram26_right.bind (run row12269Orientation.signs 2 0x80638620)) = box12269_3_gram28_run0 := by decide +kernel

private theorem box12269_3_gram28_run : box12269_3_gram26_right.bind (run row12269Orientation.signs 2 0x80638620) = box12269_3_gram28_run0 :=
  box12269_3_gram28_run0_eq

def box12269_3_gram28 : Tree 12 := .close 2 0x80638620
private theorem box12269_3_gram28_checked : box12269_3_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box12269_3_gram28_run (by decide +kernel)

def box12269_3_gram26 : Tree 12 := .split 0 0x0 2 8 (-50143490294875) box12269_3_gram27 box12269_3_gram28
private theorem box12269_3_gram26_checked : box12269_3_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box12269_3_gram26_run box12269_3_gram26_left_eq box12269_3_gram26_right_eq box12269_3_gram27_checked box12269_3_gram28_checked

private def box12269_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram25_right.bind (run row12269Orientation.signs 5 0x86308620806286326032))).map Grid.toRows)
private def box12269_3_gram29_run0 : Option (Grid 12) := box12269_3_gram29_run0Rows.map Grid.ofRows
private theorem box12269_3_gram29_run0_eq : (box12269_3_gram25_right.bind (run row12269Orientation.signs 5 0x86308620806286326032)) = box12269_3_gram29_run0 := by decide +kernel

private theorem box12269_3_gram29_run : box12269_3_gram25_right.bind (run row12269Orientation.signs 5 0x86308620806286326032) = box12269_3_gram29_run0 :=
  box12269_3_gram29_run0_eq

def box12269_3_gram29 : Tree 12 := .close 5 0x86308620806286326032
private theorem box12269_3_gram29_checked : box12269_3_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box12269_3_gram29_run (by decide +kernel)

def box12269_3_gram25 : Tree 12 := .split 1 0x6032 3 6 (158156286363844) box12269_3_gram26 box12269_3_gram29
private theorem box12269_3_gram25_checked : box12269_3_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box12269_3_gram25_run box12269_3_gram25_left_eq box12269_3_gram25_right_eq box12269_3_gram26_checked box12269_3_gram29_checked

private def box12269_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_3_gram24_right.bind (run row12269Orientation.signs 16 0x8631862163212130321061838162863281326132213061203210213032102130))).map Grid.toRows)
private def box12269_3_gram30_run0 : Option (Grid 12) := box12269_3_gram30_run0Rows.map Grid.ofRows
private theorem box12269_3_gram30_run0_eq : (box12269_3_gram24_right.bind (run row12269Orientation.signs 16 0x8631862163212130321061838162863281326132213061203210213032102130)) = box12269_3_gram30_run0 := by decide +kernel

private theorem box12269_3_gram30_run : box12269_3_gram24_right.bind (run row12269Orientation.signs 16 0x8631862163212130321061838162863281326132213061203210213032102130) = box12269_3_gram30_run0 :=
  box12269_3_gram30_run0_eq

def box12269_3_gram30 : Tree 12 := .close 16 0x8631862163212130321061838162863281326132213061203210213032102130
private theorem box12269_3_gram30_checked : box12269_3_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box12269_3_gram30_run (by decide +kernel)

def box12269_3_gram24 : Tree 12 := .split 0 0x0 2 3 (83458714825123) box12269_3_gram25 box12269_3_gram30
private theorem box12269_3_gram24_checked : box12269_3_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box12269_3_gram24_run box12269_3_gram24_left_eq box12269_3_gram24_right_eq box12269_3_gram25_checked box12269_3_gram30_checked

def box12269_3_gram20 : Tree 12 := .split 1 0x8673 2 8 (-83458715433107) box12269_3_gram21 box12269_3_gram24
private theorem box12269_3_gram20_checked : box12269_3_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_3_gram20_run box12269_3_gram20_left_eq box12269_3_gram20_right_eq box12269_3_gram21_checked box12269_3_gram24_checked

def box12269_3_gram0 : Tree 12 := .split 3 0x321040312130 3 6 (111046945961443) box12269_3_gram1 box12269_3_gram20
private theorem box12269_3_gram0_checked : box12269_3_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_3_start = true :=
  Tree.checkToFrom_split_eq box12269_3_gram0_run box12269_3_gram0_left_eq box12269_3_gram0_right_eq box12269_3_gram1_checked box12269_3_gram20_checked

def box12269_3 : CoherenceTree 12 := .box box12269_3_gram0

theorem box12269_3_checked : box12269_3.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12269_3_gram0)
    box12269_3_start_eq box12269_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
