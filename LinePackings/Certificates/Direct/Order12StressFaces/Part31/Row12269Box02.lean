module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12269_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12269_2_start : Option (Grid 12) := box12269_2_startRows.map Grid.ofRows
private theorem box12269_2_start_eq : (some (angleStart row12269Pattern row12269Cuts (204526754952379, 204896190859312))) = box12269_2_start := by decide +kernel

private def box12269_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_start.bind (run row12269Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12269_2_gram0_run0 : Option (Grid 12) := box12269_2_gram0_run0Rows.map Grid.ofRows
private theorem box12269_2_gram0_run0_eq : (box12269_2_start.bind (run row12269Orientation.signs 1 0x3210)) = box12269_2_gram0_run0 := by decide +kernel

private theorem box12269_2_gram0_run : box12269_2_start.bind (run row12269Orientation.signs 1 0x3210) = box12269_2_gram0_run0 :=
  box12269_2_gram0_run0_eq

private def box12269_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram0_run0 0 0 3 6 (110324860391599) false).map Grid.toRows)
private def box12269_2_gram0_left : Option (Grid 12) := box12269_2_gram0_leftRows.map Grid.ofRows
private theorem box12269_2_gram0_left_eq : splitChild? row12269Orientation.signs box12269_2_gram0_run0 0 0 3 6 (110324860391599) false = box12269_2_gram0_left := by decide +kernel

private def box12269_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram0_run0 0 0 3 6 (110324860391599) true).map Grid.toRows)
private def box12269_2_gram0_right : Option (Grid 12) := box12269_2_gram0_rightRows.map Grid.ofRows
private theorem box12269_2_gram0_right_eq : splitChild? row12269Orientation.signs box12269_2_gram0_run0 0 0 3 6 (110324860391599) true = box12269_2_gram0_right := by decide +kernel

private theorem box12269_2_gram1_run : box12269_2_gram0_left.bind (run row12269Orientation.signs 0 0x0) = box12269_2_gram0_left :=
  run_from_zero row12269Orientation.signs 0 box12269_2_gram0_left

private def box12269_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram0_left 0 0 2 8 (-82651442371114) false).map Grid.toRows)
private def box12269_2_gram1_left : Option (Grid 12) := box12269_2_gram1_leftRows.map Grid.ofRows
private theorem box12269_2_gram1_left_eq : splitChild? row12269Orientation.signs box12269_2_gram0_left 0 0 2 8 (-82651442371114) false = box12269_2_gram1_left := by decide +kernel

private def box12269_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram0_left 0 0 2 8 (-82651442371114) true).map Grid.toRows)
private def box12269_2_gram1_right : Option (Grid 12) := box12269_2_gram1_rightRows.map Grid.ofRows
private theorem box12269_2_gram1_right_eq : splitChild? row12269Orientation.signs box12269_2_gram0_left 0 0 2 8 (-82651442371114) true = box12269_2_gram1_right := by decide +kernel

private def box12269_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram1_left.bind (run row12269Orientation.signs 12 0xb652b28532b882b5b285658282b5b28582b5b28582b5b285))).map Grid.toRows)
private def box12269_2_gram2_run0 : Option (Grid 12) := box12269_2_gram2_run0Rows.map Grid.ofRows
private theorem box12269_2_gram2_run0_eq : (box12269_2_gram1_left.bind (run row12269Orientation.signs 12 0xb652b28532b882b5b285658282b5b28582b5b28582b5b285)) = box12269_2_gram2_run0 := by decide +kernel

private theorem box12269_2_gram2_run : box12269_2_gram1_left.bind (run row12269Orientation.signs 12 0xb652b28532b882b5b285658282b5b28582b5b28582b5b285) = box12269_2_gram2_run0 :=
  box12269_2_gram2_run0_eq

private def box12269_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram2_run0 0 0 2 3 (80690528850731) false).map Grid.toRows)
private def box12269_2_gram2_left : Option (Grid 12) := box12269_2_gram2_leftRows.map Grid.ofRows
private theorem box12269_2_gram2_left_eq : splitChild? row12269Orientation.signs box12269_2_gram2_run0 0 0 2 3 (80690528850731) false = box12269_2_gram2_left := by decide +kernel

private def box12269_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram2_run0 0 0 2 3 (80690528850731) true).map Grid.toRows)
private def box12269_2_gram2_right : Option (Grid 12) := box12269_2_gram2_rightRows.map Grid.ofRows
private theorem box12269_2_gram2_right_eq : splitChild? row12269Orientation.signs box12269_2_gram2_run0 0 0 2 3 (80690528850731) true = box12269_2_gram2_right := by decide +kernel

private def box12269_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram2_left.bind (run row12269Orientation.signs 5 0x608286b2b632b083b382))).map Grid.toRows)
private def box12269_2_gram3_run0 : Option (Grid 12) := box12269_2_gram3_run0Rows.map Grid.ofRows
private theorem box12269_2_gram3_run0_eq : (box12269_2_gram2_left.bind (run row12269Orientation.signs 5 0x608286b2b632b083b382)) = box12269_2_gram3_run0 := by decide +kernel

private theorem box12269_2_gram3_run : box12269_2_gram2_left.bind (run row12269Orientation.signs 5 0x608286b2b632b083b382) = box12269_2_gram3_run0 :=
  box12269_2_gram3_run0_eq

private def box12269_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram3_run0 0 0 3 6 (61694435581160) false).map Grid.toRows)
private def box12269_2_gram3_left : Option (Grid 12) := box12269_2_gram3_leftRows.map Grid.ofRows
private theorem box12269_2_gram3_left_eq : splitChild? row12269Orientation.signs box12269_2_gram3_run0 0 0 3 6 (61694435581160) false = box12269_2_gram3_left := by decide +kernel

private def box12269_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram3_run0 0 0 3 6 (61694435581160) true).map Grid.toRows)
private def box12269_2_gram3_right : Option (Grid 12) := box12269_2_gram3_rightRows.map Grid.ofRows
private theorem box12269_2_gram3_right_eq : splitChild? row12269Orientation.signs box12269_2_gram3_run0 0 0 3 6 (61694435581160) true = box12269_2_gram3_right := by decide +kernel

private def box12269_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram3_left.bind (run row12269Orientation.signs 24 0xa3b2b382b362a2b0a3b7b6a7a276a07672637063b082b732a67161307296b38692863286806363826082863286b2b632))).map Grid.toRows)
private def box12269_2_gram4_run0 : Option (Grid 12) := box12269_2_gram4_run0Rows.map Grid.ofRows
private theorem box12269_2_gram4_run0_eq : (box12269_2_gram3_left.bind (run row12269Orientation.signs 24 0xa3b2b382b362a2b0a3b7b6a7a276a07672637063b082b732a67161307296b38692863286806363826082863286b2b632)) = box12269_2_gram4_run0 := by decide +kernel

private theorem box12269_2_gram4_run : box12269_2_gram3_left.bind (run row12269Orientation.signs 24 0xa3b2b382b362a2b0a3b7b6a7a276a07672637063b082b732a67161307296b38692863286806363826082863286b2b632) = box12269_2_gram4_run0 :=
  box12269_2_gram4_run0_eq

def box12269_2_gram4 : Tree 12 := .close 24 0xa3b2b382b362a2b0a3b7b6a7a276a07672637063b082b732a67161307296b38692863286806363826082863286b2b632
private theorem box12269_2_gram4_checked : box12269_2_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box12269_2_gram4_run (by decide +kernel)

private def box12269_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram3_right.bind (run row12269Orientation.signs 4 0x63b2b68286323260))).map Grid.toRows)
private def box12269_2_gram5_run0 : Option (Grid 12) := box12269_2_gram5_run0Rows.map Grid.ofRows
private theorem box12269_2_gram5_run0_eq : (box12269_2_gram3_right.bind (run row12269Orientation.signs 4 0x63b2b68286323260)) = box12269_2_gram5_run0 := by decide +kernel

private theorem box12269_2_gram5_run : box12269_2_gram3_right.bind (run row12269Orientation.signs 4 0x63b2b68286323260) = box12269_2_gram5_run0 :=
  box12269_2_gram5_run0_eq

def box12269_2_gram5 : Tree 12 := .close 4 0x63b2b68286323260
private theorem box12269_2_gram5_checked : box12269_2_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box12269_2_gram5_run (by decide +kernel)

def box12269_2_gram3 : Tree 12 := .split 5 0x608286b2b632b083b382 3 6 (61694435581160) box12269_2_gram4 box12269_2_gram5
private theorem box12269_2_gram3_checked : box12269_2_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_2_gram3_run box12269_2_gram3_left_eq box12269_2_gram3_right_eq box12269_2_gram4_checked box12269_2_gram5_checked

private def box12269_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram2_right.bind (run row12269Orientation.signs 32 0x21b6b1a661a4a194a6b363b2a1b291b261b2b362b162b632b13292812130321064b9a3b7b6a7a276a2b5619472b391b2b382b632a671b7212130321064b972b3b382b18261828652b63265328132b7212130321053b8b38221303210213061203210b183b382b18281322130))).map Grid.toRows)
private def box12269_2_gram6_run0 : Option (Grid 12) := box12269_2_gram6_run0Rows.map Grid.ofRows
private theorem box12269_2_gram6_run0_eq : (box12269_2_gram2_right.bind (run row12269Orientation.signs 32 0x21b6b1a661a4a194a6b363b2a1b291b261b2b362b162b632b13292812130321064b9a3b7b6a7a276a2b5619472b391b2b382b632a671b7212130321064b972b3b382b18261828652b63265328132b7212130321053b8b38221303210213061203210b183b382b18281322130)) = box12269_2_gram6_run0 := by decide +kernel

private def box12269_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram6_run0.bind (run row12269Orientation.signs 22 0x21b6b1a661a4a194a6b363b2a1b291b261b2b362b162b632b13292812130321064b9a3b7b6a7a276a2b56194))).map Grid.toRows)
private def box12269_2_gram6_run32 : Option (Grid 12) := box12269_2_gram6_run32Rows.map Grid.ofRows
private theorem box12269_2_gram6_run32_eq : (box12269_2_gram6_run0.bind (run row12269Orientation.signs 22 0x21b6b1a661a4a194a6b363b2a1b291b261b2b362b162b632b13292812130321064b9a3b7b6a7a276a2b56194)) = box12269_2_gram6_run32 := by decide +kernel

private theorem box12269_2_gram6_run : box12269_2_gram2_right.bind (run row12269Orientation.signs 54 0x21b6b1a661a4a194a6b363b2a1b291b261b2b362b162b632b13292812130321064b9a3b7b6a7a276a2b5619472b391b2b382b632a671b7212130321064b972b3b382b18261828652b63265328132b7212130321053b8b38221303210213061203210b183b382b18281322130) = box12269_2_gram6_run32 :=
  run_from_eq row12269Orientation.signs 32 22 0x21b6b1a661a4a194a6b363b2a1b291b261b2b362b162b632b13292812130321064b9a3b7b6a7a276a2b5619472b391b2b382b632a671b7212130321064b972b3b382b18261828652b63265328132b7212130321053b8b38221303210213061203210b183b382b18281322130 box12269_2_gram6_run0_eq (box12269_2_gram6_run32_eq)

def box12269_2_gram6 : Tree 12 := .close 54 0x21b6b1a661a4a194a6b363b2a1b291b261b2b362b162b632b13292812130321064b9a3b7b6a7a276a2b5619472b391b2b382b632a671b7212130321064b972b3b382b18261828652b63265328132b7212130321053b8b38221303210213061203210b183b382b18281322130
private theorem box12269_2_gram6_checked : box12269_2_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box12269_2_gram6_run (by decide +kernel)

def box12269_2_gram2 : Tree 12 := .split 12 0xb652b28532b882b5b285658282b5b28582b5b28582b5b285 2 3 (80690528850731) box12269_2_gram3 box12269_2_gram6
private theorem box12269_2_gram2_checked : box12269_2_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_2_gram2_run box12269_2_gram2_left_eq box12269_2_gram2_right_eq box12269_2_gram3_checked box12269_2_gram6_checked

private def box12269_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram1_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_2_gram7_run0 : Option (Grid 12) := box12269_2_gram7_run0Rows.map Grid.ofRows
private theorem box12269_2_gram7_run0_eq : (box12269_2_gram1_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_2_gram7_run0 := by decide +kernel

private theorem box12269_2_gram7_run : box12269_2_gram1_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_2_gram7_run0 :=
  box12269_2_gram7_run0_eq

private def box12269_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram7_run0 0 0 2 3 (82651441773904) false).map Grid.toRows)
private def box12269_2_gram7_left : Option (Grid 12) := box12269_2_gram7_leftRows.map Grid.ofRows
private theorem box12269_2_gram7_left_eq : splitChild? row12269Orientation.signs box12269_2_gram7_run0 0 0 2 3 (82651441773904) false = box12269_2_gram7_left := by decide +kernel

private def box12269_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram7_run0 0 0 2 3 (82651441773904) true).map Grid.toRows)
private def box12269_2_gram7_right : Option (Grid 12) := box12269_2_gram7_rightRows.map Grid.ofRows
private theorem box12269_2_gram7_right_eq : splitChild? row12269Orientation.signs box12269_2_gram7_run0 0 0 2 3 (82651441773904) true = box12269_2_gram7_right := by decide +kernel

private def box12269_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram7_left.bind (run row12269Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12269_2_gram8_run0 : Option (Grid 12) := box12269_2_gram8_run0Rows.map Grid.ofRows
private theorem box12269_2_gram8_run0_eq : (box12269_2_gram7_left.bind (run row12269Orientation.signs 1 0x2130)) = box12269_2_gram8_run0 := by decide +kernel

private theorem box12269_2_gram8_run : box12269_2_gram7_left.bind (run row12269Orientation.signs 1 0x2130) = box12269_2_gram8_run0 :=
  box12269_2_gram8_run0_eq

private def box12269_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram8_run0 0 0 3 6 (63039195157742) false).map Grid.toRows)
private def box12269_2_gram8_left : Option (Grid 12) := box12269_2_gram8_leftRows.map Grid.ofRows
private theorem box12269_2_gram8_left_eq : splitChild? row12269Orientation.signs box12269_2_gram8_run0 0 0 3 6 (63039195157742) false = box12269_2_gram8_left := by decide +kernel

private def box12269_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram8_run0 0 0 3 6 (63039195157742) true).map Grid.toRows)
private def box12269_2_gram8_right : Option (Grid 12) := box12269_2_gram8_rightRows.map Grid.ofRows
private theorem box12269_2_gram8_right_eq : splitChild? row12269Orientation.signs box12269_2_gram8_run0 0 0 3 6 (63039195157742) true = box12269_2_gram8_right := by decide +kernel

private def box12269_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram8_left.bind (run row12269Orientation.signs 32 0x928692769763826372636382863282638652653253b8b386b653b382b320b3863286b685b2858263b0828652b05265323286b285826350636082865265326032))).map Grid.toRows)
private def box12269_2_gram9_run0 : Option (Grid 12) := box12269_2_gram9_run0Rows.map Grid.ofRows
private theorem box12269_2_gram9_run0_eq : (box12269_2_gram8_left.bind (run row12269Orientation.signs 32 0x928692769763826372636382863282638652653253b8b386b653b382b320b3863286b685b2858263b0828652b05265323286b285826350636082865265326032)) = box12269_2_gram9_run0 := by decide +kernel

private theorem box12269_2_gram9_run : box12269_2_gram8_left.bind (run row12269Orientation.signs 32 0x928692769763826372636382863282638652653253b8b386b653b382b320b3863286b685b2858263b0828652b05265323286b285826350636082865265326032) = box12269_2_gram9_run0 :=
  box12269_2_gram9_run0_eq

def box12269_2_gram9 : Tree 12 := .close 32 0x928692769763826372636382863282638652653253b8b386b653b382b320b3863286b685b2858263b0828652b05265323286b285826350636082865265326032
private theorem box12269_2_gram9_checked : box12269_2_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box12269_2_gram9_run (by decide +kernel)

private def box12269_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram8_right.bind (run row12269Orientation.signs 2 0x72636032))).map Grid.toRows)
private def box12269_2_gram10_run0 : Option (Grid 12) := box12269_2_gram10_run0Rows.map Grid.ofRows
private theorem box12269_2_gram10_run0_eq : (box12269_2_gram8_right.bind (run row12269Orientation.signs 2 0x72636032)) = box12269_2_gram10_run0 := by decide +kernel

private theorem box12269_2_gram10_run : box12269_2_gram8_right.bind (run row12269Orientation.signs 2 0x72636032) = box12269_2_gram10_run0 :=
  box12269_2_gram10_run0_eq

private def box12269_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram10_run0 0 0 2 8 (-49202486147500) false).map Grid.toRows)
private def box12269_2_gram10_left : Option (Grid 12) := box12269_2_gram10_leftRows.map Grid.ofRows
private theorem box12269_2_gram10_left_eq : splitChild? row12269Orientation.signs box12269_2_gram10_run0 0 0 2 8 (-49202486147500) false = box12269_2_gram10_left := by decide +kernel

private def box12269_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram10_run0 0 0 2 8 (-49202486147500) true).map Grid.toRows)
private def box12269_2_gram10_right : Option (Grid 12) := box12269_2_gram10_rightRows.map Grid.ofRows
private theorem box12269_2_gram10_right_eq : splitChild? row12269Orientation.signs box12269_2_gram10_run0 0 0 2 8 (-49202486147500) true = box12269_2_gram10_right := by decide +kernel

private def box12269_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram10_left.bind (run row12269Orientation.signs 10 0x63b2b362b632b620b082b683b083b382b2858632))).map Grid.toRows)
private def box12269_2_gram11_run0 : Option (Grid 12) := box12269_2_gram11_run0Rows.map Grid.ofRows
private theorem box12269_2_gram11_run0_eq : (box12269_2_gram10_left.bind (run row12269Orientation.signs 10 0x63b2b362b632b620b082b683b083b382b2858632)) = box12269_2_gram11_run0 := by decide +kernel

private theorem box12269_2_gram11_run : box12269_2_gram10_left.bind (run row12269Orientation.signs 10 0x63b2b362b632b620b082b683b083b382b2858632) = box12269_2_gram11_run0 :=
  box12269_2_gram11_run0_eq

def box12269_2_gram11 : Tree 12 := .close 10 0x63b2b362b632b620b082b683b083b382b2858632
private theorem box12269_2_gram11_checked : box12269_2_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box12269_2_gram11_run (by decide +kernel)

private def box12269_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram10_right.bind (run row12269Orientation.signs 8 0x83212130812032102183817287628620))).map Grid.toRows)
private def box12269_2_gram12_run0 : Option (Grid 12) := box12269_2_gram12_run0Rows.map Grid.ofRows
private theorem box12269_2_gram12_run0_eq : (box12269_2_gram10_right.bind (run row12269Orientation.signs 8 0x83212130812032102183817287628620)) = box12269_2_gram12_run0 := by decide +kernel

private theorem box12269_2_gram12_run : box12269_2_gram10_right.bind (run row12269Orientation.signs 8 0x83212130812032102183817287628620) = box12269_2_gram12_run0 :=
  box12269_2_gram12_run0_eq

def box12269_2_gram12 : Tree 12 := .close 8 0x83212130812032102183817287628620
private theorem box12269_2_gram12_checked : box12269_2_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box12269_2_gram12_run (by decide +kernel)

def box12269_2_gram10 : Tree 12 := .split 2 0x72636032 2 8 (-49202486147500) box12269_2_gram11 box12269_2_gram12
private theorem box12269_2_gram10_checked : box12269_2_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box12269_2_gram10_run box12269_2_gram10_left_eq box12269_2_gram10_right_eq box12269_2_gram11_checked box12269_2_gram12_checked

def box12269_2_gram8 : Tree 12 := .split 1 0x2130 3 6 (63039195157742) box12269_2_gram9 box12269_2_gram10
private theorem box12269_2_gram8_checked : box12269_2_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box12269_2_gram8_run box12269_2_gram8_left_eq box12269_2_gram8_right_eq box12269_2_gram9_checked box12269_2_gram10_checked

private def box12269_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram7_right.bind (run row12269Orientation.signs 13 0x321021303210b183813261322130321061302130321060322130))).map Grid.toRows)
private def box12269_2_gram13_run0 : Option (Grid 12) := box12269_2_gram13_run0Rows.map Grid.ofRows
private theorem box12269_2_gram13_run0_eq : (box12269_2_gram7_right.bind (run row12269Orientation.signs 13 0x321021303210b183813261322130321061302130321060322130)) = box12269_2_gram13_run0 := by decide +kernel

private theorem box12269_2_gram13_run : box12269_2_gram7_right.bind (run row12269Orientation.signs 13 0x321021303210b183813261322130321061302130321060322130) = box12269_2_gram13_run0 :=
  box12269_2_gram13_run0_eq

private def box12269_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram13_run0 0 0 3 6 (63039195157742) false).map Grid.toRows)
private def box12269_2_gram13_left : Option (Grid 12) := box12269_2_gram13_leftRows.map Grid.ofRows
private theorem box12269_2_gram13_left_eq : splitChild? row12269Orientation.signs box12269_2_gram13_run0 0 0 3 6 (63039195157742) false = box12269_2_gram13_left := by decide +kernel

private def box12269_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram13_run0 0 0 3 6 (63039195157742) true).map Grid.toRows)
private def box12269_2_gram13_right : Option (Grid 12) := box12269_2_gram13_rightRows.map Grid.ofRows
private theorem box12269_2_gram13_right_eq : splitChild? row12269Orientation.signs box12269_2_gram13_run0 0 0 3 6 (63039195157742) true = box12269_2_gram13_right := by decide +kernel

private def box12269_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram13_left.bind (run row12269Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12269_2_gram14_run0 : Option (Grid 12) := box12269_2_gram14_run0Rows.map Grid.ofRows
private theorem box12269_2_gram14_run0_eq : (box12269_2_gram13_left.bind (run row12269Orientation.signs 1 0x6532)) = box12269_2_gram14_run0 := by decide +kernel

private theorem box12269_2_gram14_run : box12269_2_gram13_left.bind (run row12269Orientation.signs 1 0x6532) = box12269_2_gram14_run0 :=
  box12269_2_gram14_run0_eq

private def box12269_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram14_run0 0 0 2 8 (-49202486147500) false).map Grid.toRows)
private def box12269_2_gram14_left : Option (Grid 12) := box12269_2_gram14_leftRows.map Grid.ofRows
private theorem box12269_2_gram14_left_eq : splitChild? row12269Orientation.signs box12269_2_gram14_run0 0 0 2 8 (-49202486147500) false = box12269_2_gram14_left := by decide +kernel

private def box12269_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram14_run0 0 0 2 8 (-49202486147500) true).map Grid.toRows)
private def box12269_2_gram14_right : Option (Grid 12) := box12269_2_gram14_rightRows.map Grid.ofRows
private theorem box12269_2_gram14_right_eq : splitChild? row12269Orientation.signs box12269_2_gram14_run0 0 0 2 8 (-49202486147500) true = box12269_2_gram14_right := by decide +kernel

private def box12269_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram14_left.bind (run row12269Orientation.signs 19 0x61949184846186216194816391b26382618264b986b2b632b382b182b321b685b285b1828132))).map Grid.toRows)
private def box12269_2_gram15_run0 : Option (Grid 12) := box12269_2_gram15_run0Rows.map Grid.ofRows
private theorem box12269_2_gram15_run0_eq : (box12269_2_gram14_left.bind (run row12269Orientation.signs 19 0x61949184846186216194816391b26382618264b986b2b632b382b182b321b685b285b1828132)) = box12269_2_gram15_run0 := by decide +kernel

private theorem box12269_2_gram15_run : box12269_2_gram14_left.bind (run row12269Orientation.signs 19 0x61949184846186216194816391b26382618264b986b2b632b382b182b321b685b285b1828132) = box12269_2_gram15_run0 :=
  box12269_2_gram15_run0_eq

def box12269_2_gram15 : Tree 12 := .close 19 0x61949184846186216194816391b26382618264b986b2b632b382b182b321b685b285b1828132
private theorem box12269_2_gram15_checked : box12269_2_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box12269_2_gram15_run (by decide +kernel)

private def box12269_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram14_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_2_gram16_run0 : Option (Grid 12) := box12269_2_gram16_run0Rows.map Grid.ofRows
private theorem box12269_2_gram16_run0_eq : (box12269_2_gram14_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_2_gram16_run0 := by decide +kernel

private theorem box12269_2_gram16_run : box12269_2_gram14_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_2_gram16_run0 :=
  box12269_2_gram16_run0_eq

def box12269_2_gram16 : Tree 12 := .close 2 0x86528632
private theorem box12269_2_gram16_checked : box12269_2_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box12269_2_gram16_run (by decide +kernel)

def box12269_2_gram14 : Tree 12 := .split 1 0x6532 2 8 (-49202486147500) box12269_2_gram15 box12269_2_gram16
private theorem box12269_2_gram14_checked : box12269_2_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box12269_2_gram14_run box12269_2_gram14_left_eq box12269_2_gram14_right_eq box12269_2_gram15_checked box12269_2_gram16_checked

private def box12269_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram13_right.bind (run row12269Orientation.signs 6 0x862161838162863261328631))).map Grid.toRows)
private def box12269_2_gram17_run0 : Option (Grid 12) := box12269_2_gram17_run0Rows.map Grid.ofRows
private theorem box12269_2_gram17_run0_eq : (box12269_2_gram13_right.bind (run row12269Orientation.signs 6 0x862161838162863261328631)) = box12269_2_gram17_run0 := by decide +kernel

private theorem box12269_2_gram17_run : box12269_2_gram13_right.bind (run row12269Orientation.signs 6 0x862161838162863261328631) = box12269_2_gram17_run0 :=
  box12269_2_gram17_run0_eq

def box12269_2_gram17 : Tree 12 := .close 6 0x862161838162863261328631
private theorem box12269_2_gram17_checked : box12269_2_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box12269_2_gram17_run (by decide +kernel)

def box12269_2_gram13 : Tree 12 := .split 13 0x321021303210b183813261322130321061302130321060322130 3 6 (63039195157742) box12269_2_gram14 box12269_2_gram17
private theorem box12269_2_gram13_checked : box12269_2_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box12269_2_gram13_run box12269_2_gram13_left_eq box12269_2_gram13_right_eq box12269_2_gram14_checked box12269_2_gram17_checked

def box12269_2_gram7 : Tree 12 := .split 1 0xb285 2 3 (82651441773904) box12269_2_gram8 box12269_2_gram13
private theorem box12269_2_gram7_checked : box12269_2_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_2_gram7_run box12269_2_gram7_left_eq box12269_2_gram7_right_eq box12269_2_gram8_checked box12269_2_gram13_checked

def box12269_2_gram1 : Tree 12 := .split 0 0x0 2 8 (-82651442371114) box12269_2_gram2 box12269_2_gram7
private theorem box12269_2_gram1_checked : box12269_2_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_2_gram1_run box12269_2_gram1_left_eq box12269_2_gram1_right_eq box12269_2_gram2_checked box12269_2_gram7_checked

private def box12269_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_2_gram18_run0 : Option (Grid 12) := box12269_2_gram18_run0Rows.map Grid.ofRows
private theorem box12269_2_gram18_run0_eq : (box12269_2_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_2_gram18_run0 := by decide +kernel

private theorem box12269_2_gram18_run : box12269_2_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_2_gram18_run0 :=
  box12269_2_gram18_run0_eq

private def box12269_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram18_run0 0 0 2 8 (-82651442371114) false).map Grid.toRows)
private def box12269_2_gram18_left : Option (Grid 12) := box12269_2_gram18_leftRows.map Grid.ofRows
private theorem box12269_2_gram18_left_eq : splitChild? row12269Orientation.signs box12269_2_gram18_run0 0 0 2 8 (-82651442371114) false = box12269_2_gram18_left := by decide +kernel

private def box12269_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram18_run0 0 0 2 8 (-82651442371114) true).map Grid.toRows)
private def box12269_2_gram18_right : Option (Grid 12) := box12269_2_gram18_rightRows.map Grid.ofRows
private theorem box12269_2_gram18_right_eq : splitChild? row12269Orientation.signs box12269_2_gram18_run0 0 0 2 8 (-82651442371114) true = box12269_2_gram18_right := by decide +kernel

private def box12269_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram18_left.bind (run row12269Orientation.signs 10 0xb28532b882b5b285b65282b5b285658282b5b285))).map Grid.toRows)
private def box12269_2_gram19_run0 : Option (Grid 12) := box12269_2_gram19_run0Rows.map Grid.ofRows
private theorem box12269_2_gram19_run0_eq : (box12269_2_gram18_left.bind (run row12269Orientation.signs 10 0xb28532b882b5b285b65282b5b285658282b5b285)) = box12269_2_gram19_run0 := by decide +kernel

private theorem box12269_2_gram19_run : box12269_2_gram18_left.bind (run row12269Orientation.signs 10 0xb28532b882b5b285b65282b5b285658282b5b285) = box12269_2_gram19_run0 :=
  box12269_2_gram19_run0_eq

private def box12269_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram19_run0 0 0 2 3 (80690528850731) false).map Grid.toRows)
private def box12269_2_gram19_left : Option (Grid 12) := box12269_2_gram19_leftRows.map Grid.ofRows
private theorem box12269_2_gram19_left_eq : splitChild? row12269Orientation.signs box12269_2_gram19_run0 0 0 2 3 (80690528850731) false = box12269_2_gram19_left := by decide +kernel

private def box12269_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram19_run0 0 0 2 3 (80690528850731) true).map Grid.toRows)
private def box12269_2_gram19_right : Option (Grid 12) := box12269_2_gram19_rightRows.map Grid.ofRows
private theorem box12269_2_gram19_right_eq : splitChild? row12269Orientation.signs box12269_2_gram19_run0 0 0 2 3 (80690528850731) true = box12269_2_gram19_right := by decide +kernel

private def box12269_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram19_left.bind (run row12269Orientation.signs 13 0x906363b2b63263b83298b38692b3b68393b2b682b38293628632))).map Grid.toRows)
private def box12269_2_gram20_run0 : Option (Grid 12) := box12269_2_gram20_run0Rows.map Grid.ofRows
private theorem box12269_2_gram20_run0_eq : (box12269_2_gram19_left.bind (run row12269Orientation.signs 13 0x906363b2b63263b83298b38692b3b68393b2b682b38293628632)) = box12269_2_gram20_run0 := by decide +kernel

private theorem box12269_2_gram20_run : box12269_2_gram19_left.bind (run row12269Orientation.signs 13 0x906363b2b63263b83298b38692b3b68393b2b682b38293628632) = box12269_2_gram20_run0 :=
  box12269_2_gram20_run0_eq

def box12269_2_gram20 : Tree 12 := .close 13 0x906363b2b63263b83298b38692b3b68393b2b682b38293628632
private theorem box12269_2_gram20_checked : box12269_2_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box12269_2_gram20_run (by decide +kernel)

private def box12269_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram19_right.bind (run row12269Orientation.signs 20 0x70636082637270628032603272b1213032107263b182816286326132213061203210b183b3822130))).map Grid.toRows)
private def box12269_2_gram21_run0 : Option (Grid 12) := box12269_2_gram21_run0Rows.map Grid.ofRows
private theorem box12269_2_gram21_run0_eq : (box12269_2_gram19_right.bind (run row12269Orientation.signs 20 0x70636082637270628032603272b1213032107263b182816286326132213061203210b183b3822130)) = box12269_2_gram21_run0 := by decide +kernel

private theorem box12269_2_gram21_run : box12269_2_gram19_right.bind (run row12269Orientation.signs 20 0x70636082637270628032603272b1213032107263b182816286326132213061203210b183b3822130) = box12269_2_gram21_run0 :=
  box12269_2_gram21_run0_eq

def box12269_2_gram21 : Tree 12 := .close 20 0x70636082637270628032603272b1213032107263b182816286326132213061203210b183b3822130
private theorem box12269_2_gram21_checked : box12269_2_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box12269_2_gram21_run (by decide +kernel)

def box12269_2_gram19 : Tree 12 := .split 10 0xb28532b882b5b285b65282b5b285658282b5b285 2 3 (80690528850731) box12269_2_gram20 box12269_2_gram21
private theorem box12269_2_gram19_checked : box12269_2_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box12269_2_gram19_run box12269_2_gram19_left_eq box12269_2_gram19_right_eq box12269_2_gram20_checked box12269_2_gram21_checked

private theorem box12269_2_gram22_run : box12269_2_gram18_right.bind (run row12269Orientation.signs 0 0x0) = box12269_2_gram18_right :=
  run_from_zero row12269Orientation.signs 0 box12269_2_gram18_right

private def box12269_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram18_right 0 0 2 3 (82651441773904) false).map Grid.toRows)
private def box12269_2_gram22_left : Option (Grid 12) := box12269_2_gram22_leftRows.map Grid.ofRows
private theorem box12269_2_gram22_left_eq : splitChild? row12269Orientation.signs box12269_2_gram18_right 0 0 2 3 (82651441773904) false = box12269_2_gram22_left := by decide +kernel

private def box12269_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram18_right 0 0 2 3 (82651441773904) true).map Grid.toRows)
private def box12269_2_gram22_right : Option (Grid 12) := box12269_2_gram22_rightRows.map Grid.ofRows
private theorem box12269_2_gram22_right_eq : splitChild? row12269Orientation.signs box12269_2_gram18_right 0 0 2 3 (82651441773904) true = box12269_2_gram22_right := by decide +kernel

private def box12269_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram22_left.bind (run row12269Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12269_2_gram23_run0 : Option (Grid 12) := box12269_2_gram23_run0Rows.map Grid.ofRows
private theorem box12269_2_gram23_run0_eq : (box12269_2_gram22_left.bind (run row12269Orientation.signs 1 0x6032)) = box12269_2_gram23_run0 := by decide +kernel

private theorem box12269_2_gram23_run : box12269_2_gram22_left.bind (run row12269Orientation.signs 1 0x6032) = box12269_2_gram23_run0 :=
  box12269_2_gram23_run0_eq

private def box12269_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram23_run0 0 0 3 6 (157610525625455) false).map Grid.toRows)
private def box12269_2_gram23_left : Option (Grid 12) := box12269_2_gram23_leftRows.map Grid.ofRows
private theorem box12269_2_gram23_left_eq : splitChild? row12269Orientation.signs box12269_2_gram23_run0 0 0 3 6 (157610525625455) false = box12269_2_gram23_left := by decide +kernel

private def box12269_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram23_run0 0 0 3 6 (157610525625455) true).map Grid.toRows)
private def box12269_2_gram23_right : Option (Grid 12) := box12269_2_gram23_rightRows.map Grid.ofRows
private theorem box12269_2_gram23_right_eq : splitChild? row12269Orientation.signs box12269_2_gram23_run0 0 0 3 6 (157610525625455) true = box12269_2_gram23_right := by decide +kernel

private theorem box12269_2_gram24_run : box12269_2_gram23_left.bind (run row12269Orientation.signs 0 0x0) = box12269_2_gram23_left :=
  run_from_zero row12269Orientation.signs 0 box12269_2_gram23_left

private def box12269_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram23_left 0 0 2 8 (-49202486147500) false).map Grid.toRows)
private def box12269_2_gram24_left : Option (Grid 12) := box12269_2_gram24_leftRows.map Grid.ofRows
private theorem box12269_2_gram24_left_eq : splitChild? row12269Orientation.signs box12269_2_gram23_left 0 0 2 8 (-49202486147500) false = box12269_2_gram24_left := by decide +kernel

private def box12269_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_2_gram23_left 0 0 2 8 (-49202486147500) true).map Grid.toRows)
private def box12269_2_gram24_right : Option (Grid 12) := box12269_2_gram24_rightRows.map Grid.ofRows
private theorem box12269_2_gram24_right_eq : splitChild? row12269Orientation.signs box12269_2_gram23_left 0 0 2 8 (-49202486147500) true = box12269_2_gram24_right := by decide +kernel

private def box12269_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram24_left.bind (run row12269Orientation.signs 9 0x906393b232b6b683b382b652b28565828632))).map Grid.toRows)
private def box12269_2_gram25_run0 : Option (Grid 12) := box12269_2_gram25_run0Rows.map Grid.ofRows
private theorem box12269_2_gram25_run0_eq : (box12269_2_gram24_left.bind (run row12269Orientation.signs 9 0x906393b232b6b683b382b652b28565828632)) = box12269_2_gram25_run0 := by decide +kernel

private theorem box12269_2_gram25_run : box12269_2_gram24_left.bind (run row12269Orientation.signs 9 0x906393b232b6b683b382b652b28565828632) = box12269_2_gram25_run0 :=
  box12269_2_gram25_run0_eq

def box12269_2_gram25 : Tree 12 := .close 9 0x906393b232b6b683b382b652b28565828632
private theorem box12269_2_gram25_checked : box12269_2_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box12269_2_gram25_run (by decide +kernel)

private def box12269_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram24_right.bind (run row12269Orientation.signs 2 0x80638620))).map Grid.toRows)
private def box12269_2_gram26_run0 : Option (Grid 12) := box12269_2_gram26_run0Rows.map Grid.ofRows
private theorem box12269_2_gram26_run0_eq : (box12269_2_gram24_right.bind (run row12269Orientation.signs 2 0x80638620)) = box12269_2_gram26_run0 := by decide +kernel

private theorem box12269_2_gram26_run : box12269_2_gram24_right.bind (run row12269Orientation.signs 2 0x80638620) = box12269_2_gram26_run0 :=
  box12269_2_gram26_run0_eq

def box12269_2_gram26 : Tree 12 := .close 2 0x80638620
private theorem box12269_2_gram26_checked : box12269_2_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box12269_2_gram26_run (by decide +kernel)

def box12269_2_gram24 : Tree 12 := .split 0 0x0 2 8 (-49202486147500) box12269_2_gram25 box12269_2_gram26
private theorem box12269_2_gram24_checked : box12269_2_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box12269_2_gram24_run box12269_2_gram24_left_eq box12269_2_gram24_right_eq box12269_2_gram25_checked box12269_2_gram26_checked

private def box12269_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram23_right.bind (run row12269Orientation.signs 5 0x86308620806286326032))).map Grid.toRows)
private def box12269_2_gram27_run0 : Option (Grid 12) := box12269_2_gram27_run0Rows.map Grid.ofRows
private theorem box12269_2_gram27_run0_eq : (box12269_2_gram23_right.bind (run row12269Orientation.signs 5 0x86308620806286326032)) = box12269_2_gram27_run0 := by decide +kernel

private theorem box12269_2_gram27_run : box12269_2_gram23_right.bind (run row12269Orientation.signs 5 0x86308620806286326032) = box12269_2_gram27_run0 :=
  box12269_2_gram27_run0_eq

def box12269_2_gram27 : Tree 12 := .close 5 0x86308620806286326032
private theorem box12269_2_gram27_checked : box12269_2_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box12269_2_gram27_run (by decide +kernel)

def box12269_2_gram23 : Tree 12 := .split 1 0x6032 3 6 (157610525625455) box12269_2_gram24 box12269_2_gram27
private theorem box12269_2_gram23_checked : box12269_2_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box12269_2_gram23_run box12269_2_gram23_left_eq box12269_2_gram23_right_eq box12269_2_gram24_checked box12269_2_gram27_checked

private def box12269_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_2_gram22_right.bind (run row12269Orientation.signs 14 0x86318621632161838162863281326132213061203210213032102130))).map Grid.toRows)
private def box12269_2_gram28_run0 : Option (Grid 12) := box12269_2_gram28_run0Rows.map Grid.ofRows
private theorem box12269_2_gram28_run0_eq : (box12269_2_gram22_right.bind (run row12269Orientation.signs 14 0x86318621632161838162863281326132213061203210213032102130)) = box12269_2_gram28_run0 := by decide +kernel

private theorem box12269_2_gram28_run : box12269_2_gram22_right.bind (run row12269Orientation.signs 14 0x86318621632161838162863281326132213061203210213032102130) = box12269_2_gram28_run0 :=
  box12269_2_gram28_run0_eq

def box12269_2_gram28 : Tree 12 := .close 14 0x86318621632161838162863281326132213061203210213032102130
private theorem box12269_2_gram28_checked : box12269_2_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box12269_2_gram28_run (by decide +kernel)

def box12269_2_gram22 : Tree 12 := .split 0 0x0 2 3 (82651441773904) box12269_2_gram23 box12269_2_gram28
private theorem box12269_2_gram22_checked : box12269_2_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box12269_2_gram22_run box12269_2_gram22_left_eq box12269_2_gram22_right_eq box12269_2_gram23_checked box12269_2_gram28_checked

def box12269_2_gram18 : Tree 12 := .split 1 0x8673 2 8 (-82651442371114) box12269_2_gram19 box12269_2_gram22
private theorem box12269_2_gram18_checked : box12269_2_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_2_gram18_run box12269_2_gram18_left_eq box12269_2_gram18_right_eq box12269_2_gram19_checked box12269_2_gram22_checked

def box12269_2_gram0 : Tree 12 := .split 1 0x3210 3 6 (110324860391599) box12269_2_gram1 box12269_2_gram18
private theorem box12269_2_gram0_checked : box12269_2_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_2_start = true :=
  Tree.checkToFrom_split_eq box12269_2_gram0_run box12269_2_gram0_left_eq box12269_2_gram0_right_eq box12269_2_gram1_checked box12269_2_gram18_checked

def box12269_2 : CoherenceTree 12 := .box box12269_2_gram0

theorem box12269_2_checked : box12269_2.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12269_2_gram0)
    box12269_2_start_eq box12269_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
