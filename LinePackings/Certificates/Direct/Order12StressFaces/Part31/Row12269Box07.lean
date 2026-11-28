module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12269_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12269_7_start : Option (Grid 12) := box12269_7_startRows.map Grid.ofRows
private theorem box12269_7_start_eq : (some (angleStart row12269Pattern row12269Cuts (206373934487043, 206743370393976))) = box12269_7_start := by decide +kernel

private theorem box12269_7_gram0_run : box12269_7_start.bind (run row12269Orientation.signs 0 0x0) = box12269_7_start :=
  run_from_zero row12269Orientation.signs 0 box12269_7_start

private def box12269_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_start 0 0 3 6 (113944985933378) false).map Grid.toRows)
private def box12269_7_gram0_left : Option (Grid 12) := box12269_7_gram0_leftRows.map Grid.ofRows
private theorem box12269_7_gram0_left_eq : splitChild? row12269Orientation.signs box12269_7_start 0 0 3 6 (113944985933378) false = box12269_7_gram0_left := by decide +kernel

private def box12269_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_start 0 0 3 6 (113944985933378) true).map Grid.toRows)
private def box12269_7_gram0_right : Option (Grid 12) := box12269_7_gram0_rightRows.map Grid.ofRows
private theorem box12269_7_gram0_right_eq : splitChild? row12269Orientation.signs box12269_7_start 0 0 3 6 (113944985933378) true = box12269_7_gram0_right := by decide +kernel

private def box12269_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram0_left.bind (run row12269Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12269_7_gram1_run0 : Option (Grid 12) := box12269_7_gram1_run0Rows.map Grid.ofRows
private theorem box12269_7_gram1_run0_eq : (box12269_7_gram0_left.bind (run row12269Orientation.signs 1 0x6173)) = box12269_7_gram1_run0 := by decide +kernel

private theorem box12269_7_gram1_run : box12269_7_gram0_left.bind (run row12269Orientation.signs 1 0x6173) = box12269_7_gram1_run0 :=
  box12269_7_gram1_run0_eq

private def box12269_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram1_run0 0 0 2 8 (-86702370399419) false).map Grid.toRows)
private def box12269_7_gram1_left : Option (Grid 12) := box12269_7_gram1_leftRows.map Grid.ofRows
private theorem box12269_7_gram1_left_eq : splitChild? row12269Orientation.signs box12269_7_gram1_run0 0 0 2 8 (-86702370399419) false = box12269_7_gram1_left := by decide +kernel

private def box12269_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram1_run0 0 0 2 8 (-86702370399419) true).map Grid.toRows)
private def box12269_7_gram1_right : Option (Grid 12) := box12269_7_gram1_rightRows.map Grid.ofRows
private theorem box12269_7_gram1_right_eq : splitChild? row12269Orientation.signs box12269_7_gram1_run0 0 0 2 8 (-86702370399419) true = box12269_7_gram1_right := by decide +kernel

private def box12269_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram1_left.bind (run row12269Orientation.signs 14 0xb28582b5b285b65232b882b5b28582b5b285658282b5b28582b5b285))).map Grid.toRows)
private def box12269_7_gram2_run0 : Option (Grid 12) := box12269_7_gram2_run0Rows.map Grid.ofRows
private theorem box12269_7_gram2_run0_eq : (box12269_7_gram1_left.bind (run row12269Orientation.signs 14 0xb28582b5b285b65232b882b5b28582b5b285658282b5b28582b5b285)) = box12269_7_gram2_run0 := by decide +kernel

private theorem box12269_7_gram2_run : box12269_7_gram1_left.bind (run row12269Orientation.signs 14 0xb28582b5b285b65232b882b5b28582b5b285658282b5b28582b5b285) = box12269_7_gram2_run0 :=
  box12269_7_gram2_run0_eq

private def box12269_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram2_run0 0 0 2 3 (79986677560656) false).map Grid.toRows)
private def box12269_7_gram2_left : Option (Grid 12) := box12269_7_gram2_leftRows.map Grid.ofRows
private theorem box12269_7_gram2_left_eq : splitChild? row12269Orientation.signs box12269_7_gram2_run0 0 0 2 3 (79986677560656) false = box12269_7_gram2_left := by decide +kernel

private def box12269_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram2_run0 0 0 2 3 (79986677560656) true).map Grid.toRows)
private def box12269_7_gram2_right : Option (Grid 12) := box12269_7_gram2_rightRows.map Grid.ofRows
private theorem box12269_7_gram2_right_eq : splitChild? row12269Orientation.signs box12269_7_gram2_run0 0 0 2 3 (79986677560656) true = box12269_7_gram2_right := by decide +kernel

private def box12269_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram2_left.bind (run row12269Orientation.signs 6 0xb183b386b632b083b3822130))).map Grid.toRows)
private def box12269_7_gram3_run0 : Option (Grid 12) := box12269_7_gram3_run0Rows.map Grid.ofRows
private theorem box12269_7_gram3_run0_eq : (box12269_7_gram2_left.bind (run row12269Orientation.signs 6 0xb183b386b632b083b3822130)) = box12269_7_gram3_run0 := by decide +kernel

private theorem box12269_7_gram3_run : box12269_7_gram2_left.bind (run row12269Orientation.signs 6 0xb183b386b632b083b3822130) = box12269_7_gram3_run0 :=
  box12269_7_gram3_run0_eq

private def box12269_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram3_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box12269_7_gram3_left : Option (Grid 12) := box12269_7_gram3_leftRows.map Grid.ofRows
private theorem box12269_7_gram3_left_eq : splitChild? row12269Orientation.signs box12269_7_gram3_run0 0 0 3 6 (67545793703079) false = box12269_7_gram3_left := by decide +kernel

private def box12269_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram3_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box12269_7_gram3_right : Option (Grid 12) := box12269_7_gram3_rightRows.map Grid.ofRows
private theorem box12269_7_gram3_right_eq : splitChild? row12269Orientation.signs box12269_7_gram3_run0 0 0 3 6 (67545793703079) true = box12269_7_gram3_right := by decide +kernel

private def box12269_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram3_left.bind (run row12269Orientation.signs 10 0x81b2b132a671613086b260828652b63265326032))).map Grid.toRows)
private def box12269_7_gram4_run0 : Option (Grid 12) := box12269_7_gram4_run0Rows.map Grid.ofRows
private theorem box12269_7_gram4_run0_eq : (box12269_7_gram3_left.bind (run row12269Orientation.signs 10 0x81b2b132a671613086b260828652b63265326032)) = box12269_7_gram4_run0 := by decide +kernel

private theorem box12269_7_gram4_run : box12269_7_gram3_left.bind (run row12269Orientation.signs 10 0x81b2b132a671613086b260828652b63265326032) = box12269_7_gram4_run0 :=
  box12269_7_gram4_run0_eq

private def box12269_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram4_run0 0 0 2 3 (50566639516718) false).map Grid.toRows)
private def box12269_7_gram4_left : Option (Grid 12) := box12269_7_gram4_leftRows.map Grid.ofRows
private theorem box12269_7_gram4_left_eq : splitChild? row12269Orientation.signs box12269_7_gram4_run0 0 0 2 3 (50566639516718) false = box12269_7_gram4_left := by decide +kernel

private def box12269_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram4_run0 0 0 2 3 (50566639516718) true).map Grid.toRows)
private def box12269_7_gram4_right : Option (Grid 12) := box12269_7_gram4_rightRows.map Grid.ofRows
private theorem box12269_7_gram4_right_eq : splitChild? row12269Orientation.signs box12269_7_gram4_run0 0 0 2 3 (50566639516718) true = box12269_7_gram4_right := by decide +kernel

private def box12269_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram4_left.bind (run row12269Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12269_7_gram5_run0 : Option (Grid 12) := box12269_7_gram5_run0Rows.map Grid.ofRows
private theorem box12269_7_gram5_run0_eq : (box12269_7_gram4_left.bind (run row12269Orientation.signs 1 0x8632)) = box12269_7_gram5_run0 := by decide +kernel

private theorem box12269_7_gram5_run : box12269_7_gram4_left.bind (run row12269Orientation.signs 1 0x8632) = box12269_7_gram5_run0 :=
  box12269_7_gram5_run0_eq

def box12269_7_gram5 : Tree 12 := .close 1 0x8632
private theorem box12269_7_gram5_checked : box12269_7_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box12269_7_gram5_run (by decide +kernel)

private def box12269_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram4_right.bind (run row12269Orientation.signs 23 0xa3b2b362a2b0a3b7b6a7b386a276a0b2b382b082b732a67172969286a2767263a063806363826182863281322130))).map Grid.toRows)
private def box12269_7_gram6_run0 : Option (Grid 12) := box12269_7_gram6_run0Rows.map Grid.ofRows
private theorem box12269_7_gram6_run0_eq : (box12269_7_gram4_right.bind (run row12269Orientation.signs 23 0xa3b2b362a2b0a3b7b6a7b386a276a0b2b382b082b732a67172969286a2767263a063806363826182863281322130)) = box12269_7_gram6_run0 := by decide +kernel

private theorem box12269_7_gram6_run : box12269_7_gram4_right.bind (run row12269Orientation.signs 23 0xa3b2b362a2b0a3b7b6a7b386a276a0b2b382b082b732a67172969286a2767263a063806363826182863281322130) = box12269_7_gram6_run0 :=
  box12269_7_gram6_run0_eq

def box12269_7_gram6 : Tree 12 := .close 23 0xa3b2b362a2b0a3b7b6a7b386a276a0b2b382b082b732a67172969286a2767263a063806363826182863281322130
private theorem box12269_7_gram6_checked : box12269_7_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram6_run (by decide +kernel)

def box12269_7_gram4 : Tree 12 := .split 10 0x81b2b132a671613086b260828652b63265326032 2 3 (50566639516718) box12269_7_gram5 box12269_7_gram6
private theorem box12269_7_gram4_checked : box12269_7_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram4_run box12269_7_gram4_left_eq box12269_7_gram4_right_eq box12269_7_gram5_checked box12269_7_gram6_checked

private def box12269_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram3_right.bind (run row12269Orientation.signs 7 0x86528632653253b832b8b386b632))).map Grid.toRows)
private def box12269_7_gram7_run0 : Option (Grid 12) := box12269_7_gram7_run0Rows.map Grid.ofRows
private theorem box12269_7_gram7_run0_eq : (box12269_7_gram3_right.bind (run row12269Orientation.signs 7 0x86528632653253b832b8b386b632)) = box12269_7_gram7_run0 := by decide +kernel

private theorem box12269_7_gram7_run : box12269_7_gram3_right.bind (run row12269Orientation.signs 7 0x86528632653253b832b8b386b632) = box12269_7_gram7_run0 :=
  box12269_7_gram7_run0_eq

def box12269_7_gram7 : Tree 12 := .close 7 0x86528632653253b832b8b386b632
private theorem box12269_7_gram7_checked : box12269_7_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram7_run (by decide +kernel)

def box12269_7_gram3 : Tree 12 := .split 6 0xb183b386b632b083b3822130 3 6 (67545793703079) box12269_7_gram4 box12269_7_gram7
private theorem box12269_7_gram3_checked : box12269_7_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram3_run box12269_7_gram3_left_eq box12269_7_gram3_right_eq box12269_7_gram4_checked box12269_7_gram7_checked

private def box12269_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram2_right.bind (run row12269Orientation.signs 23 0xb120b082a6717261b02121303210b182b132813261322130321021303210613021303210b183b382813260322130))).map Grid.toRows)
private def box12269_7_gram8_run0 : Option (Grid 12) := box12269_7_gram8_run0Rows.map Grid.ofRows
private theorem box12269_7_gram8_run0_eq : (box12269_7_gram2_right.bind (run row12269Orientation.signs 23 0xb120b082a6717261b02121303210b182b132813261322130321021303210613021303210b183b382813260322130)) = box12269_7_gram8_run0 := by decide +kernel

private theorem box12269_7_gram8_run : box12269_7_gram2_right.bind (run row12269Orientation.signs 23 0xb120b082a6717261b02121303210b182b132813261322130321021303210613021303210b183b382813260322130) = box12269_7_gram8_run0 :=
  box12269_7_gram8_run0_eq

private def box12269_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram8_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box12269_7_gram8_left : Option (Grid 12) := box12269_7_gram8_leftRows.map Grid.ofRows
private theorem box12269_7_gram8_left_eq : splitChild? row12269Orientation.signs box12269_7_gram8_run0 0 0 3 6 (67545793703079) false = box12269_7_gram8_left := by decide +kernel

private def box12269_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram8_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box12269_7_gram8_right : Option (Grid 12) := box12269_7_gram8_rightRows.map Grid.ofRows
private theorem box12269_7_gram8_right_eq : splitChild? row12269Orientation.signs box12269_7_gram8_run0 0 0 3 6 (67545793703079) true = box12269_7_gram8_right := by decide +kernel

private def box12269_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram8_left.bind (run row12269Orientation.signs 6 0xb6a7a671b721b65265326132))).map Grid.toRows)
private def box12269_7_gram9_run0 : Option (Grid 12) := box12269_7_gram9_run0Rows.map Grid.ofRows
private theorem box12269_7_gram9_run0_eq : (box12269_7_gram8_left.bind (run row12269Orientation.signs 6 0xb6a7a671b721b65265326132)) = box12269_7_gram9_run0 := by decide +kernel

private theorem box12269_7_gram9_run : box12269_7_gram8_left.bind (run row12269Orientation.signs 6 0xb6a7a671b721b65265326132) = box12269_7_gram9_run0 :=
  box12269_7_gram9_run0_eq

private def box12269_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram9_run0 0 0 3 6 (44346197587929) false).map Grid.toRows)
private def box12269_7_gram9_left : Option (Grid 12) := box12269_7_gram9_leftRows.map Grid.ofRows
private theorem box12269_7_gram9_left_eq : splitChild? row12269Orientation.signs box12269_7_gram9_run0 0 0 3 6 (44346197587929) false = box12269_7_gram9_left := by decide +kernel

private def box12269_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram9_run0 0 0 3 6 (44346197587929) true).map Grid.toRows)
private def box12269_7_gram9_right : Option (Grid 12) := box12269_7_gram9_rightRows.map Grid.ofRows
private theorem box12269_7_gram9_right_eq : splitChild? row12269Orientation.signs box12269_7_gram9_run0 0 0 3 6 (44346197587929) true = box12269_7_gram9_right := by decide +kernel

private def box12269_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram9_left.bind (run row12269Orientation.signs 12 0xb362b6a793b2b762b6a7a19491b2a671b721927672636132))).map Grid.toRows)
private def box12269_7_gram10_run0 : Option (Grid 12) := box12269_7_gram10_run0Rows.map Grid.ofRows
private theorem box12269_7_gram10_run0_eq : (box12269_7_gram9_left.bind (run row12269Orientation.signs 12 0xb362b6a793b2b762b6a7a19491b2a671b721927672636132)) = box12269_7_gram10_run0 := by decide +kernel

private theorem box12269_7_gram10_run : box12269_7_gram9_left.bind (run row12269Orientation.signs 12 0xb362b6a793b2b762b6a7a19491b2a671b721927672636132) = box12269_7_gram10_run0 :=
  box12269_7_gram10_run0_eq

private def box12269_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram10_run0 0 0 3 6 (32746399530354) false).map Grid.toRows)
private def box12269_7_gram10_left : Option (Grid 12) := box12269_7_gram10_leftRows.map Grid.ofRows
private theorem box12269_7_gram10_left_eq : splitChild? row12269Orientation.signs box12269_7_gram10_run0 0 0 3 6 (32746399530354) false = box12269_7_gram10_left := by decide +kernel

private def box12269_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram10_run0 0 0 3 6 (32746399530354) true).map Grid.toRows)
private def box12269_7_gram10_right : Option (Grid 12) := box12269_7_gram10_rightRows.map Grid.ofRows
private theorem box12269_7_gram10_right_eq : splitChild? row12269Orientation.signs box12269_7_gram10_run0 0 0 3 6 (32746399530354) true = box12269_7_gram10_right := by decide +kernel

private def box12269_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram10_left.bind (run row12269Orientation.signs 20 0x6194643040314321421042964391403164b99276976391b2936292b1927697637263b13261326032))).map Grid.toRows)
private def box12269_7_gram11_run0 : Option (Grid 12) := box12269_7_gram11_run0Rows.map Grid.ofRows
private theorem box12269_7_gram11_run0_eq : (box12269_7_gram10_left.bind (run row12269Orientation.signs 20 0x6194643040314321421042964391403164b99276976391b2936292b1927697637263b13261326032)) = box12269_7_gram11_run0 := by decide +kernel

private theorem box12269_7_gram11_run : box12269_7_gram10_left.bind (run row12269Orientation.signs 20 0x6194643040314321421042964391403164b99276976391b2936292b1927697637263b13261326032) = box12269_7_gram11_run0 :=
  box12269_7_gram11_run0_eq

def box12269_7_gram11 : Tree 12 := .close 20 0x6194643040314321421042964391403164b99276976391b2936292b1927697637263b13261326032
private theorem box12269_7_gram11_checked : box12269_7_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box12269_7_gram11_run (by decide +kernel)

private def box12269_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram10_right.bind (run row12269Orientation.signs 22 0xb962926161b9b6a7b1a2b98292b1a671a271b721a276a1b291b2b1a2b132a671a271a27692767263b3626132))).map Grid.toRows)
private def box12269_7_gram12_run0 : Option (Grid 12) := box12269_7_gram12_run0Rows.map Grid.ofRows
private theorem box12269_7_gram12_run0_eq : (box12269_7_gram10_right.bind (run row12269Orientation.signs 22 0xb962926161b9b6a7b1a2b98292b1a671a271b721a276a1b291b2b1a2b132a671a271a27692767263b3626132)) = box12269_7_gram12_run0 := by decide +kernel

private theorem box12269_7_gram12_run : box12269_7_gram10_right.bind (run row12269Orientation.signs 22 0xb962926161b9b6a7b1a2b98292b1a671a271b721a276a1b291b2b1a2b132a671a271a27692767263b3626132) = box12269_7_gram12_run0 :=
  box12269_7_gram12_run0_eq

def box12269_7_gram12 : Tree 12 := .close 22 0xb962926161b9b6a7b1a2b98292b1a671a271b721a276a1b291b2b1a2b132a671a271a27692767263b3626132
private theorem box12269_7_gram12_checked : box12269_7_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram12_run (by decide +kernel)

def box12269_7_gram10 : Tree 12 := .split 12 0xb362b6a793b2b762b6a7a19491b2a671b721927672636132 3 6 (32746399530354) box12269_7_gram11 box12269_7_gram12
private theorem box12269_7_gram10_checked : box12269_7_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram10_run box12269_7_gram10_left_eq box12269_7_gram10_right_eq box12269_7_gram11_checked box12269_7_gram12_checked

private def box12269_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram9_right.bind (run row12269Orientation.signs 27 0xb982b96292b1b921213032b8b6a792b6b183816386b2b362a671b6a7a1b2a671a271b721a194a1b291b2b132a271a2767263b3626132))).map Grid.toRows)
private def box12269_7_gram13_run0 : Option (Grid 12) := box12269_7_gram13_run0Rows.map Grid.ofRows
private theorem box12269_7_gram13_run0_eq : (box12269_7_gram9_right.bind (run row12269Orientation.signs 27 0xb982b96292b1b921213032b8b6a792b6b183816386b2b362a671b6a7a1b2a671a271b721a194a1b291b2b132a271a2767263b3626132)) = box12269_7_gram13_run0 := by decide +kernel

private theorem box12269_7_gram13_run : box12269_7_gram9_right.bind (run row12269Orientation.signs 27 0xb982b96292b1b921213032b8b6a792b6b183816386b2b362a671b6a7a1b2a671a271b721a194a1b291b2b132a271a2767263b3626132) = box12269_7_gram13_run0 :=
  box12269_7_gram13_run0_eq

def box12269_7_gram13 : Tree 12 := .close 27 0xb982b96292b1b921213032b8b6a792b6b183816386b2b362a671b6a7a1b2a671a271b721a194a1b291b2b132a271a2767263b3626132
private theorem box12269_7_gram13_checked : box12269_7_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram13_run (by decide +kernel)

def box12269_7_gram9 : Tree 12 := .split 6 0xb6a7a671b721b65265326132 3 6 (44346197587929) box12269_7_gram10 box12269_7_gram13
private theorem box12269_7_gram9_checked : box12269_7_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram9_run box12269_7_gram9_left_eq box12269_7_gram9_right_eq box12269_7_gram10_checked box12269_7_gram13_checked

private def box12269_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram8_right.bind (run row12269Orientation.signs 11 0x32b6b376b67363b2b362b632b321b6a7b172b7217263))).map Grid.toRows)
private def box12269_7_gram14_run0 : Option (Grid 12) := box12269_7_gram14_run0Rows.map Grid.ofRows
private theorem box12269_7_gram14_run0_eq : (box12269_7_gram8_right.bind (run row12269Orientation.signs 11 0x32b6b376b67363b2b362b632b321b6a7b172b7217263)) = box12269_7_gram14_run0 := by decide +kernel

private theorem box12269_7_gram14_run : box12269_7_gram8_right.bind (run row12269Orientation.signs 11 0x32b6b376b67363b2b362b632b321b6a7b172b7217263) = box12269_7_gram14_run0 :=
  box12269_7_gram14_run0_eq

def box12269_7_gram14 : Tree 12 := .close 11 0x32b6b376b67363b2b362b632b321b6a7b172b7217263
private theorem box12269_7_gram14_checked : box12269_7_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram14_run (by decide +kernel)

def box12269_7_gram8 : Tree 12 := .split 23 0xb120b082a6717261b02121303210b182b132813261322130321021303210613021303210b183b382813260322130 3 6 (67545793703079) box12269_7_gram9 box12269_7_gram14
private theorem box12269_7_gram8_checked : box12269_7_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12269_7_gram8_run box12269_7_gram8_left_eq box12269_7_gram8_right_eq box12269_7_gram9_checked box12269_7_gram14_checked

def box12269_7_gram2 : Tree 12 := .split 14 0xb28582b5b285b65232b882b5b28582b5b285658282b5b28582b5b285 2 3 (79986677560656) box12269_7_gram3 box12269_7_gram8
private theorem box12269_7_gram2_checked : box12269_7_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram2_run box12269_7_gram2_left_eq box12269_7_gram2_right_eq box12269_7_gram3_checked box12269_7_gram8_checked

private def box12269_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram1_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_7_gram15_run0 : Option (Grid 12) := box12269_7_gram15_run0Rows.map Grid.ofRows
private theorem box12269_7_gram15_run0_eq : (box12269_7_gram1_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_7_gram15_run0 := by decide +kernel

private theorem box12269_7_gram15_run : box12269_7_gram1_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_7_gram15_run0 :=
  box12269_7_gram15_run0_eq

private def box12269_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram15_run0 0 0 2 3 (86702369746827) false).map Grid.toRows)
private def box12269_7_gram15_left : Option (Grid 12) := box12269_7_gram15_leftRows.map Grid.ofRows
private theorem box12269_7_gram15_left_eq : splitChild? row12269Orientation.signs box12269_7_gram15_run0 0 0 2 3 (86702369746827) false = box12269_7_gram15_left := by decide +kernel

private def box12269_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram15_run0 0 0 2 3 (86702369746827) true).map Grid.toRows)
private def box12269_7_gram15_right : Option (Grid 12) := box12269_7_gram15_rightRows.map Grid.ofRows
private theorem box12269_7_gram15_right_eq : splitChild? row12269Orientation.signs box12269_7_gram15_run0 0 0 2 3 (86702369746827) true = box12269_7_gram15_right := by decide +kernel

private theorem box12269_7_gram16_run : box12269_7_gram15_left.bind (run row12269Orientation.signs 0 0x0) = box12269_7_gram15_left :=
  run_from_zero row12269Orientation.signs 0 box12269_7_gram15_left

private def box12269_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram15_left 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box12269_7_gram16_left : Option (Grid 12) := box12269_7_gram16_leftRows.map Grid.ofRows
private theorem box12269_7_gram16_left_eq : splitChild? row12269Orientation.signs box12269_7_gram15_left 0 0 3 6 (67545793703079) false = box12269_7_gram16_left := by decide +kernel

private def box12269_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram15_left 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box12269_7_gram16_right : Option (Grid 12) := box12269_7_gram16_rightRows.map Grid.ofRows
private theorem box12269_7_gram16_right_eq : splitChild? row12269Orientation.signs box12269_7_gram15_left 0 0 3 6 (67545793703079) true = box12269_7_gram16_right := by decide +kernel

private theorem box12269_7_gram17_run : box12269_7_gram16_left.bind (run row12269Orientation.signs 0 0x0) = box12269_7_gram16_left :=
  run_from_zero row12269Orientation.signs 0 box12269_7_gram16_left

private def box12269_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram16_left 0 0 2 8 (-53924485936100) false).map Grid.toRows)
private def box12269_7_gram17_left : Option (Grid 12) := box12269_7_gram17_leftRows.map Grid.ofRows
private theorem box12269_7_gram17_left_eq : splitChild? row12269Orientation.signs box12269_7_gram16_left 0 0 2 8 (-53924485936100) false = box12269_7_gram17_left := by decide +kernel

private def box12269_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram16_left 0 0 2 8 (-53924485936100) true).map Grid.toRows)
private def box12269_7_gram17_right : Option (Grid 12) := box12269_7_gram17_rightRows.map Grid.ofRows
private theorem box12269_7_gram17_right_eq : splitChild? row12269Orientation.signs box12269_7_gram16_left 0 0 2 8 (-53924485936100) true = box12269_7_gram17_right := by decide +kernel

private theorem box12269_7_gram18_run : box12269_7_gram17_left.bind (run row12269Orientation.signs 0 0x0) = box12269_7_gram17_left :=
  run_from_zero row12269Orientation.signs 0 box12269_7_gram17_left

private def box12269_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram17_left 0 0 2 3 (53924485609803) false).map Grid.toRows)
private def box12269_7_gram18_left : Option (Grid 12) := box12269_7_gram18_leftRows.map Grid.ofRows
private theorem box12269_7_gram18_left_eq : splitChild? row12269Orientation.signs box12269_7_gram17_left 0 0 2 3 (53924485609803) false = box12269_7_gram18_left := by decide +kernel

private def box12269_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram17_left 0 0 2 3 (53924485609803) true).map Grid.toRows)
private def box12269_7_gram18_right : Option (Grid 12) := box12269_7_gram18_rightRows.map Grid.ofRows
private theorem box12269_7_gram18_right_eq : splitChild? row12269Orientation.signs box12269_7_gram17_left 0 0 2 3 (53924485609803) true = box12269_7_gram18_right := by decide +kernel

private def box12269_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram18_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_7_gram19_run0 : Option (Grid 12) := box12269_7_gram19_run0Rows.map Grid.ofRows
private theorem box12269_7_gram19_run0_eq : (box12269_7_gram18_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_7_gram19_run0 := by decide +kernel

private theorem box12269_7_gram19_run : box12269_7_gram18_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_7_gram19_run0 :=
  box12269_7_gram19_run0_eq

def box12269_7_gram19 : Tree 12 := .close 3 0x865286326532
private theorem box12269_7_gram19_checked : box12269_7_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box12269_7_gram19_run (by decide +kernel)

private def box12269_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram18_right.bind (run row12269Orientation.signs 4 0x6082865265326032))).map Grid.toRows)
private def box12269_7_gram20_run0 : Option (Grid 12) := box12269_7_gram20_run0Rows.map Grid.ofRows
private theorem box12269_7_gram20_run0_eq : (box12269_7_gram18_right.bind (run row12269Orientation.signs 4 0x6082865265326032)) = box12269_7_gram20_run0 := by decide +kernel

private theorem box12269_7_gram20_run : box12269_7_gram18_right.bind (run row12269Orientation.signs 4 0x6082865265326032) = box12269_7_gram20_run0 :=
  box12269_7_gram20_run0_eq

private def box12269_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram20_run0 0 0 3 6 (44346197587929) false).map Grid.toRows)
private def box12269_7_gram20_left : Option (Grid 12) := box12269_7_gram20_leftRows.map Grid.ofRows
private theorem box12269_7_gram20_left_eq : splitChild? row12269Orientation.signs box12269_7_gram20_run0 0 0 3 6 (44346197587929) false = box12269_7_gram20_left := by decide +kernel

private def box12269_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram20_run0 0 0 3 6 (44346197587929) true).map Grid.toRows)
private def box12269_7_gram20_right : Option (Grid 12) := box12269_7_gram20_rightRows.map Grid.ofRows
private theorem box12269_7_gram20_right_eq : splitChild? row12269Orientation.signs box12269_7_gram20_run0 0 0 3 6 (44346197587929) true = box12269_7_gram20_right := by decide +kernel

private def box12269_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram20_left.bind (run row12269Orientation.signs 29 0x83a7a897a387a3b6b3869783a8738763b682b38263829362b65287328632729692863286a3769276b285976387638263726363828632a6716130))).map Grid.toRows)
private def box12269_7_gram21_run0 : Option (Grid 12) := box12269_7_gram21_run0Rows.map Grid.ofRows
private theorem box12269_7_gram21_run0_eq : (box12269_7_gram20_left.bind (run row12269Orientation.signs 29 0x83a7a897a387a3b6b3869783a8738763b682b38263829362b65287328632729692863286a3769276b285976387638263726363828632a6716130)) = box12269_7_gram21_run0 := by decide +kernel

private theorem box12269_7_gram21_run : box12269_7_gram20_left.bind (run row12269Orientation.signs 29 0x83a7a897a387a3b6b3869783a8738763b682b38263829362b65287328632729692863286a3769276b285976387638263726363828632a6716130) = box12269_7_gram21_run0 :=
  box12269_7_gram21_run0_eq

def box12269_7_gram21 : Tree 12 := .close 29 0x83a7a897a387a3b6b3869783a8738763b682b38263829362b65287328632729692863286a3769276b285976387638263726363828632a6716130
private theorem box12269_7_gram21_checked : box12269_7_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box12269_7_gram21_run (by decide +kernel)

private def box12269_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram20_right.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_7_gram22_run0 : Option (Grid 12) := box12269_7_gram22_run0Rows.map Grid.ofRows
private theorem box12269_7_gram22_run0_eq : (box12269_7_gram20_right.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_7_gram22_run0 := by decide +kernel

private theorem box12269_7_gram22_run : box12269_7_gram20_right.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_7_gram22_run0 :=
  box12269_7_gram22_run0_eq

def box12269_7_gram22 : Tree 12 := .close 3 0x865286326532
private theorem box12269_7_gram22_checked : box12269_7_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram22_run (by decide +kernel)

def box12269_7_gram20 : Tree 12 := .split 4 0x6082865265326032 3 6 (44346197587929) box12269_7_gram21 box12269_7_gram22
private theorem box12269_7_gram20_checked : box12269_7_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box12269_7_gram20_run box12269_7_gram20_left_eq box12269_7_gram20_right_eq box12269_7_gram21_checked box12269_7_gram22_checked

def box12269_7_gram18 : Tree 12 := .split 0 0x0 2 3 (53924485609803) box12269_7_gram19 box12269_7_gram20
private theorem box12269_7_gram18_checked : box12269_7_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram18_run box12269_7_gram18_left_eq box12269_7_gram18_right_eq box12269_7_gram19_checked box12269_7_gram20_checked

private def box12269_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram17_right.bind (run row12269Orientation.signs 3 0x635265828632))).map Grid.toRows)
private def box12269_7_gram23_run0 : Option (Grid 12) := box12269_7_gram23_run0Rows.map Grid.ofRows
private theorem box12269_7_gram23_run0_eq : (box12269_7_gram17_right.bind (run row12269Orientation.signs 3 0x635265828632)) = box12269_7_gram23_run0 := by decide +kernel

private theorem box12269_7_gram23_run : box12269_7_gram17_right.bind (run row12269Orientation.signs 3 0x635265828632) = box12269_7_gram23_run0 :=
  box12269_7_gram23_run0_eq

def box12269_7_gram23 : Tree 12 := .close 3 0x635265828632
private theorem box12269_7_gram23_checked : box12269_7_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram23_run (by decide +kernel)

def box12269_7_gram17 : Tree 12 := .split 0 0x0 2 8 (-53924485936100) box12269_7_gram18 box12269_7_gram23
private theorem box12269_7_gram17_checked : box12269_7_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram17_run box12269_7_gram17_left_eq box12269_7_gram17_right_eq box12269_7_gram18_checked box12269_7_gram23_checked

private def box12269_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram16_right.bind (run row12269Orientation.signs 2 0x72636032))).map Grid.toRows)
private def box12269_7_gram24_run0 : Option (Grid 12) := box12269_7_gram24_run0Rows.map Grid.ofRows
private theorem box12269_7_gram24_run0_eq : (box12269_7_gram16_right.bind (run row12269Orientation.signs 2 0x72636032)) = box12269_7_gram24_run0 := by decide +kernel

private theorem box12269_7_gram24_run : box12269_7_gram16_right.bind (run row12269Orientation.signs 2 0x72636032) = box12269_7_gram24_run0 :=
  box12269_7_gram24_run0_eq

private def box12269_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram24_run0 0 0 2 8 (-53924485936100) false).map Grid.toRows)
private def box12269_7_gram24_left : Option (Grid 12) := box12269_7_gram24_leftRows.map Grid.ofRows
private theorem box12269_7_gram24_left_eq : splitChild? row12269Orientation.signs box12269_7_gram24_run0 0 0 2 8 (-53924485936100) false = box12269_7_gram24_left := by decide +kernel

private def box12269_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram24_run0 0 0 2 8 (-53924485936100) true).map Grid.toRows)
private def box12269_7_gram24_right : Option (Grid 12) := box12269_7_gram24_rightRows.map Grid.ofRows
private theorem box12269_7_gram24_right_eq : splitChild? row12269Orientation.signs box12269_7_gram24_run0 0 0 2 8 (-53924485936100) true = box12269_7_gram24_right := by decide +kernel

private def box12269_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram24_left.bind (run row12269Orientation.signs 2 0xb652b285))).map Grid.toRows)
private def box12269_7_gram25_run0 : Option (Grid 12) := box12269_7_gram25_run0Rows.map Grid.ofRows
private theorem box12269_7_gram25_run0_eq : (box12269_7_gram24_left.bind (run row12269Orientation.signs 2 0xb652b285)) = box12269_7_gram25_run0 := by decide +kernel

private theorem box12269_7_gram25_run : box12269_7_gram24_left.bind (run row12269Orientation.signs 2 0xb652b285) = box12269_7_gram25_run0 :=
  box12269_7_gram25_run0_eq

private def box12269_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram25_run0 0 0 2 3 (53924485609803) false).map Grid.toRows)
private def box12269_7_gram25_left : Option (Grid 12) := box12269_7_gram25_leftRows.map Grid.ofRows
private theorem box12269_7_gram25_left_eq : splitChild? row12269Orientation.signs box12269_7_gram25_run0 0 0 2 3 (53924485609803) false = box12269_7_gram25_left := by decide +kernel

private def box12269_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram25_run0 0 0 2 3 (53924485609803) true).map Grid.toRows)
private def box12269_7_gram25_right : Option (Grid 12) := box12269_7_gram25_rightRows.map Grid.ofRows
private theorem box12269_7_gram25_right_eq : splitChild? row12269Orientation.signs box12269_7_gram25_run0 0 0 2 3 (53924485609803) true = box12269_7_gram25_right := by decide +kernel

private def box12269_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram25_left.bind (run row12269Orientation.signs 6 0xb29692b3b683b38293628632))).map Grid.toRows)
private def box12269_7_gram26_run0 : Option (Grid 12) := box12269_7_gram26_run0Rows.map Grid.ofRows
private theorem box12269_7_gram26_run0_eq : (box12269_7_gram25_left.bind (run row12269Orientation.signs 6 0xb29692b3b683b38293628632)) = box12269_7_gram26_run0 := by decide +kernel

private theorem box12269_7_gram26_run : box12269_7_gram25_left.bind (run row12269Orientation.signs 6 0xb29692b3b683b38293628632) = box12269_7_gram26_run0 :=
  box12269_7_gram26_run0_eq

def box12269_7_gram26 : Tree 12 := .close 6 0xb29692b3b683b38293628632
private theorem box12269_7_gram26_checked : box12269_7_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box12269_7_gram26_run (by decide +kernel)

private def box12269_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram25_right.bind (run row12269Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12269_7_gram27_run0 : Option (Grid 12) := box12269_7_gram27_run0Rows.map Grid.ofRows
private theorem box12269_7_gram27_run0_eq : (box12269_7_gram25_right.bind (run row12269Orientation.signs 1 0x2130)) = box12269_7_gram27_run0 := by decide +kernel

private theorem box12269_7_gram27_run : box12269_7_gram25_right.bind (run row12269Orientation.signs 1 0x2130) = box12269_7_gram27_run0 :=
  box12269_7_gram27_run0_eq

private def box12269_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram27_run0 0 0 3 6 (90745389818228) false).map Grid.toRows)
private def box12269_7_gram27_left : Option (Grid 12) := box12269_7_gram27_leftRows.map Grid.ofRows
private theorem box12269_7_gram27_left_eq : splitChild? row12269Orientation.signs box12269_7_gram27_run0 0 0 3 6 (90745389818228) false = box12269_7_gram27_left := by decide +kernel

private def box12269_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram27_run0 0 0 3 6 (90745389818228) true).map Grid.toRows)
private def box12269_7_gram27_right : Option (Grid 12) := box12269_7_gram27_rightRows.map Grid.ofRows
private theorem box12269_7_gram27_right_eq : splitChild? row12269Orientation.signs box12269_7_gram27_run0 0 0 3 6 (90745389818228) true = box12269_7_gram27_right := by decide +kernel

private def box12269_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram27_left.bind (run row12269Orientation.signs 8 0x71828132218387637263816386326132))).map Grid.toRows)
private def box12269_7_gram28_run0 : Option (Grid 12) := box12269_7_gram28_run0Rows.map Grid.ofRows
private theorem box12269_7_gram28_run0_eq : (box12269_7_gram27_left.bind (run row12269Orientation.signs 8 0x71828132218387637263816386326132)) = box12269_7_gram28_run0 := by decide +kernel

private theorem box12269_7_gram28_run : box12269_7_gram27_left.bind (run row12269Orientation.signs 8 0x71828132218387637263816386326132) = box12269_7_gram28_run0 :=
  box12269_7_gram28_run0_eq

def box12269_7_gram28 : Tree 12 := .close 8 0x71828132218387637263816386326132
private theorem box12269_7_gram28_checked : box12269_7_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box12269_7_gram28_run (by decide +kernel)

private def box12269_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram27_right.bind (run row12269Orientation.signs 8 0x81328231813081628062863261326032))).map Grid.toRows)
private def box12269_7_gram29_run0 : Option (Grid 12) := box12269_7_gram29_run0Rows.map Grid.ofRows
private theorem box12269_7_gram29_run0_eq : (box12269_7_gram27_right.bind (run row12269Orientation.signs 8 0x81328231813081628062863261326032)) = box12269_7_gram29_run0 := by decide +kernel

private theorem box12269_7_gram29_run : box12269_7_gram27_right.bind (run row12269Orientation.signs 8 0x81328231813081628062863261326032) = box12269_7_gram29_run0 :=
  box12269_7_gram29_run0_eq

def box12269_7_gram29 : Tree 12 := .close 8 0x81328231813081628062863261326032
private theorem box12269_7_gram29_checked : box12269_7_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram29_run (by decide +kernel)

def box12269_7_gram27 : Tree 12 := .split 1 0x2130 3 6 (90745389818228) box12269_7_gram28 box12269_7_gram29
private theorem box12269_7_gram27_checked : box12269_7_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box12269_7_gram27_run box12269_7_gram27_left_eq box12269_7_gram27_right_eq box12269_7_gram28_checked box12269_7_gram29_checked

def box12269_7_gram25 : Tree 12 := .split 2 0xb652b285 2 3 (53924485609803) box12269_7_gram26 box12269_7_gram27
private theorem box12269_7_gram25_checked : box12269_7_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram25_run box12269_7_gram25_left_eq box12269_7_gram25_right_eq box12269_7_gram26_checked box12269_7_gram27_checked

private def box12269_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram24_right.bind (run row12269Orientation.signs 2 0x50626582))).map Grid.toRows)
private def box12269_7_gram30_run0 : Option (Grid 12) := box12269_7_gram30_run0Rows.map Grid.ofRows
private theorem box12269_7_gram30_run0_eq : (box12269_7_gram24_right.bind (run row12269Orientation.signs 2 0x50626582)) = box12269_7_gram30_run0 := by decide +kernel

private theorem box12269_7_gram30_run : box12269_7_gram24_right.bind (run row12269Orientation.signs 2 0x50626582) = box12269_7_gram30_run0 :=
  box12269_7_gram30_run0_eq

private def box12269_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram30_run0 0 0 2 3 (53924485609803) false).map Grid.toRows)
private def box12269_7_gram30_left : Option (Grid 12) := box12269_7_gram30_leftRows.map Grid.ofRows
private theorem box12269_7_gram30_left_eq : splitChild? row12269Orientation.signs box12269_7_gram30_run0 0 0 2 3 (53924485609803) false = box12269_7_gram30_left := by decide +kernel

private def box12269_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram30_run0 0 0 2 3 (53924485609803) true).map Grid.toRows)
private def box12269_7_gram30_right : Option (Grid 12) := box12269_7_gram30_rightRows.map Grid.ofRows
private theorem box12269_7_gram30_right_eq : splitChild? row12269Orientation.signs box12269_7_gram30_run0 0 0 2 3 (53924485609803) true = box12269_7_gram30_right := by decide +kernel

private def box12269_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram30_left.bind (run row12269Orientation.signs 5 0x80626052863265326032))).map Grid.toRows)
private def box12269_7_gram31_run0 : Option (Grid 12) := box12269_7_gram31_run0Rows.map Grid.ofRows
private theorem box12269_7_gram31_run0_eq : (box12269_7_gram30_left.bind (run row12269Orientation.signs 5 0x80626052863265326032)) = box12269_7_gram31_run0 := by decide +kernel

private theorem box12269_7_gram31_run : box12269_7_gram30_left.bind (run row12269Orientation.signs 5 0x80626052863265326032) = box12269_7_gram31_run0 :=
  box12269_7_gram31_run0_eq

def box12269_7_gram31 : Tree 12 := .close 5 0x80626052863265326032
private theorem box12269_7_gram31_checked : box12269_7_gram31.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box12269_7_gram31_run (by decide +kernel)

private def box12269_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram30_right.bind (run row12269Orientation.signs 5 0x71828762863281322130))).map Grid.toRows)
private def box12269_7_gram32_run0 : Option (Grid 12) := box12269_7_gram32_run0Rows.map Grid.ofRows
private theorem box12269_7_gram32_run0_eq : (box12269_7_gram30_right.bind (run row12269Orientation.signs 5 0x71828762863281322130)) = box12269_7_gram32_run0 := by decide +kernel

private theorem box12269_7_gram32_run : box12269_7_gram30_right.bind (run row12269Orientation.signs 5 0x71828762863281322130) = box12269_7_gram32_run0 :=
  box12269_7_gram32_run0_eq

def box12269_7_gram32 : Tree 12 := .close 5 0x71828762863281322130
private theorem box12269_7_gram32_checked : box12269_7_gram32.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram32_run (by decide +kernel)

def box12269_7_gram30 : Tree 12 := .split 2 0x50626582 2 3 (53924485609803) box12269_7_gram31 box12269_7_gram32
private theorem box12269_7_gram30_checked : box12269_7_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box12269_7_gram30_run box12269_7_gram30_left_eq box12269_7_gram30_right_eq box12269_7_gram31_checked box12269_7_gram32_checked

def box12269_7_gram24 : Tree 12 := .split 2 0x72636032 2 8 (-53924485936100) box12269_7_gram25 box12269_7_gram30
private theorem box12269_7_gram24_checked : box12269_7_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box12269_7_gram24_run box12269_7_gram24_left_eq box12269_7_gram24_right_eq box12269_7_gram25_checked box12269_7_gram30_checked

def box12269_7_gram16 : Tree 12 := .split 0 0x0 3 6 (67545793703079) box12269_7_gram17 box12269_7_gram24
private theorem box12269_7_gram16_checked : box12269_7_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram16_run box12269_7_gram16_left_eq box12269_7_gram16_right_eq box12269_7_gram17_checked box12269_7_gram24_checked

private def box12269_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram15_right.bind (run row12269Orientation.signs 8 0x32102130321021303210213032102130))).map Grid.toRows)
private def box12269_7_gram33_run0 : Option (Grid 12) := box12269_7_gram33_run0Rows.map Grid.ofRows
private theorem box12269_7_gram33_run0_eq : (box12269_7_gram15_right.bind (run row12269Orientation.signs 8 0x32102130321021303210213032102130)) = box12269_7_gram33_run0 := by decide +kernel

private theorem box12269_7_gram33_run : box12269_7_gram15_right.bind (run row12269Orientation.signs 8 0x32102130321021303210213032102130) = box12269_7_gram33_run0 :=
  box12269_7_gram33_run0_eq

private def box12269_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram33_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box12269_7_gram33_left : Option (Grid 12) := box12269_7_gram33_leftRows.map Grid.ofRows
private theorem box12269_7_gram33_left_eq : splitChild? row12269Orientation.signs box12269_7_gram33_run0 0 0 3 6 (67545793703079) false = box12269_7_gram33_left := by decide +kernel

private def box12269_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram33_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box12269_7_gram33_right : Option (Grid 12) := box12269_7_gram33_rightRows.map Grid.ofRows
private theorem box12269_7_gram33_right_eq : splitChild? row12269Orientation.signs box12269_7_gram33_run0 0 0 3 6 (67545793703079) true = box12269_7_gram33_right := by decide +kernel

private def box12269_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram33_left.bind (run row12269Orientation.signs 5 0xb1525120506365326032))).map Grid.toRows)
private def box12269_7_gram34_run0 : Option (Grid 12) := box12269_7_gram34_run0Rows.map Grid.ofRows
private theorem box12269_7_gram34_run0_eq : (box12269_7_gram33_left.bind (run row12269Orientation.signs 5 0xb1525120506365326032)) = box12269_7_gram34_run0 := by decide +kernel

private theorem box12269_7_gram34_run : box12269_7_gram33_left.bind (run row12269Orientation.signs 5 0xb1525120506365326032) = box12269_7_gram34_run0 :=
  box12269_7_gram34_run0_eq

private def box12269_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram34_run0 0 0 2 8 (-53924485936100) false).map Grid.toRows)
private def box12269_7_gram34_left : Option (Grid 12) := box12269_7_gram34_leftRows.map Grid.ofRows
private theorem box12269_7_gram34_left_eq : splitChild? row12269Orientation.signs box12269_7_gram34_run0 0 0 2 8 (-53924485936100) false = box12269_7_gram34_left := by decide +kernel

private def box12269_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram34_run0 0 0 2 8 (-53924485936100) true).map Grid.toRows)
private def box12269_7_gram34_right : Option (Grid 12) := box12269_7_gram34_rightRows.map Grid.ofRows
private theorem box12269_7_gram34_right_eq : splitChild? row12269Orientation.signs box12269_7_gram34_run0 0 0 2 8 (-53924485936100) true = box12269_7_gram34_right := by decide +kernel

private def box12269_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram34_left.bind (run row12269Orientation.signs 10 0x618286b2b632b382b321b021b685b285b1828132))).map Grid.toRows)
private def box12269_7_gram35_run0 : Option (Grid 12) := box12269_7_gram35_run0Rows.map Grid.ofRows
private theorem box12269_7_gram35_run0_eq : (box12269_7_gram34_left.bind (run row12269Orientation.signs 10 0x618286b2b632b382b321b021b685b285b1828132)) = box12269_7_gram35_run0 := by decide +kernel

private theorem box12269_7_gram35_run : box12269_7_gram34_left.bind (run row12269Orientation.signs 10 0x618286b2b632b382b321b021b685b285b1828132) = box12269_7_gram35_run0 :=
  box12269_7_gram35_run0_eq

private def box12269_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram35_run0 0 0 3 6 (44346197587929) false).map Grid.toRows)
private def box12269_7_gram35_left : Option (Grid 12) := box12269_7_gram35_leftRows.map Grid.ofRows
private theorem box12269_7_gram35_left_eq : splitChild? row12269Orientation.signs box12269_7_gram35_run0 0 0 3 6 (44346197587929) false = box12269_7_gram35_left := by decide +kernel

private def box12269_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram35_run0 0 0 3 6 (44346197587929) true).map Grid.toRows)
private def box12269_7_gram35_right : Option (Grid 12) := box12269_7_gram35_rightRows.map Grid.ofRows
private theorem box12269_7_gram35_right_eq : splitChild? row12269Orientation.signs box12269_7_gram35_run0 0 0 3 6 (44346197587929) true = box12269_7_gram35_right := by decide +kernel

private def box12269_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram35_left.bind (run row12269Orientation.signs 7 0xa276a076a6719276726370636132))).map Grid.toRows)
private def box12269_7_gram36_run0 : Option (Grid 12) := box12269_7_gram36_run0Rows.map Grid.ofRows
private theorem box12269_7_gram36_run0_eq : (box12269_7_gram35_left.bind (run row12269Orientation.signs 7 0xa276a076a6719276726370636132)) = box12269_7_gram36_run0 := by decide +kernel

private theorem box12269_7_gram36_run : box12269_7_gram35_left.bind (run row12269Orientation.signs 7 0xa276a076a6719276726370636132) = box12269_7_gram36_run0 :=
  box12269_7_gram36_run0_eq

private def box12269_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram36_run0 0 0 2 8 (-70313428167760) false).map Grid.toRows)
private def box12269_7_gram36_left : Option (Grid 12) := box12269_7_gram36_leftRows.map Grid.ofRows
private theorem box12269_7_gram36_left_eq : splitChild? row12269Orientation.signs box12269_7_gram36_run0 0 0 2 8 (-70313428167760) false = box12269_7_gram36_left := by decide +kernel

private def box12269_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram36_run0 0 0 2 8 (-70313428167760) true).map Grid.toRows)
private def box12269_7_gram36_right : Option (Grid 12) := box12269_7_gram36_rightRows.map Grid.ofRows
private theorem box12269_7_gram36_right_eq : splitChild? row12269Orientation.signs box12269_7_gram36_run0 0 0 2 8 (-70313428167760) true = box12269_7_gram36_right := by decide +kernel

private def box12269_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram36_left.bind (run row12269Orientation.signs 15 0xa194a9b2a1b2a2b1a2b09286b285a194a0b2b1829182b082863281328032))).map Grid.toRows)
private def box12269_7_gram37_run0 : Option (Grid 12) := box12269_7_gram37_run0Rows.map Grid.ofRows
private theorem box12269_7_gram37_run0_eq : (box12269_7_gram36_left.bind (run row12269Orientation.signs 15 0xa194a9b2a1b2a2b1a2b09286b285a194a0b2b1829182b082863281328032)) = box12269_7_gram37_run0 := by decide +kernel

private theorem box12269_7_gram37_run : box12269_7_gram36_left.bind (run row12269Orientation.signs 15 0xa194a9b2a1b2a2b1a2b09286b285a194a0b2b1829182b082863281328032) = box12269_7_gram37_run0 :=
  box12269_7_gram37_run0_eq

def box12269_7_gram37 : Tree 12 := .close 15 0xa194a9b2a1b2a2b1a2b09286b285a194a0b2b1829182b082863281328032
private theorem box12269_7_gram37_checked : box12269_7_gram37.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box12269_7_gram37_run (by decide +kernel)

private def box12269_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram36_right.bind (run row12269Orientation.signs 9 0x72969286978387638263726393b263828632))).map Grid.toRows)
private def box12269_7_gram38_run0 : Option (Grid 12) := box12269_7_gram38_run0Rows.map Grid.ofRows
private theorem box12269_7_gram38_run0_eq : (box12269_7_gram36_right.bind (run row12269Orientation.signs 9 0x72969286978387638263726393b263828632)) = box12269_7_gram38_run0 := by decide +kernel

private theorem box12269_7_gram38_run : box12269_7_gram36_right.bind (run row12269Orientation.signs 9 0x72969286978387638263726393b263828632) = box12269_7_gram38_run0 :=
  box12269_7_gram38_run0_eq

def box12269_7_gram38 : Tree 12 := .close 9 0x72969286978387638263726393b263828632
private theorem box12269_7_gram38_checked : box12269_7_gram38.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram38_run (by decide +kernel)

def box12269_7_gram36 : Tree 12 := .split 7 0xa276a076a6719276726370636132 2 8 (-70313428167760) box12269_7_gram37 box12269_7_gram38
private theorem box12269_7_gram36_checked : box12269_7_gram36.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram36_run box12269_7_gram36_left_eq box12269_7_gram36_right_eq box12269_7_gram37_checked box12269_7_gram38_checked

private def box12269_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram35_right.bind (run row12269Orientation.signs 8 0x63baa3b7b6a7b732a671b3867263b632))).map Grid.toRows)
private def box12269_7_gram39_run0 : Option (Grid 12) := box12269_7_gram39_run0Rows.map Grid.ofRows
private theorem box12269_7_gram39_run0_eq : (box12269_7_gram35_right.bind (run row12269Orientation.signs 8 0x63baa3b7b6a7b732a671b3867263b632)) = box12269_7_gram39_run0 := by decide +kernel

private theorem box12269_7_gram39_run : box12269_7_gram35_right.bind (run row12269Orientation.signs 8 0x63baa3b7b6a7b732a671b3867263b632) = box12269_7_gram39_run0 :=
  box12269_7_gram39_run0_eq

def box12269_7_gram39 : Tree 12 := .close 8 0x63baa3b7b6a7b732a671b3867263b632
private theorem box12269_7_gram39_checked : box12269_7_gram39.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram39_run (by decide +kernel)

def box12269_7_gram35 : Tree 12 := .split 10 0x618286b2b632b382b321b021b685b285b1828132 3 6 (44346197587929) box12269_7_gram36 box12269_7_gram39
private theorem box12269_7_gram35_checked : box12269_7_gram35.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram35_run box12269_7_gram35_left_eq box12269_7_gram35_right_eq box12269_7_gram36_checked box12269_7_gram39_checked

private def box12269_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram34_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_7_gram40_run0 : Option (Grid 12) := box12269_7_gram40_run0Rows.map Grid.ofRows
private theorem box12269_7_gram40_run0_eq : (box12269_7_gram34_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_7_gram40_run0 := by decide +kernel

private theorem box12269_7_gram40_run : box12269_7_gram34_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_7_gram40_run0 :=
  box12269_7_gram40_run0_eq

def box12269_7_gram40 : Tree 12 := .close 2 0x86528632
private theorem box12269_7_gram40_checked : box12269_7_gram40.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram40_run (by decide +kernel)

def box12269_7_gram34 : Tree 12 := .split 5 0xb1525120506365326032 2 8 (-53924485936100) box12269_7_gram35 box12269_7_gram40
private theorem box12269_7_gram34_checked : box12269_7_gram34.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram34_run box12269_7_gram34_left_eq box12269_7_gram34_right_eq box12269_7_gram35_checked box12269_7_gram40_checked

private def box12269_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram33_right.bind (run row12269Orientation.signs 2 0x81636132))).map Grid.toRows)
private def box12269_7_gram41_run0 : Option (Grid 12) := box12269_7_gram41_run0Rows.map Grid.ofRows
private theorem box12269_7_gram41_run0_eq : (box12269_7_gram33_right.bind (run row12269Orientation.signs 2 0x81636132)) = box12269_7_gram41_run0 := by decide +kernel

private theorem box12269_7_gram41_run : box12269_7_gram33_right.bind (run row12269Orientation.signs 2 0x81636132) = box12269_7_gram41_run0 :=
  box12269_7_gram41_run0_eq

private def box12269_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram41_run0 0 0 2 8 (-54634595373192) false).map Grid.toRows)
private def box12269_7_gram41_left : Option (Grid 12) := box12269_7_gram41_leftRows.map Grid.ofRows
private theorem box12269_7_gram41_left_eq : splitChild? row12269Orientation.signs box12269_7_gram41_run0 0 0 2 8 (-54634595373192) false = box12269_7_gram41_left := by decide +kernel

private def box12269_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram41_run0 0 0 2 8 (-54634595373192) true).map Grid.toRows)
private def box12269_7_gram41_right : Option (Grid 12) := box12269_7_gram41_rightRows.map Grid.ofRows
private theorem box12269_7_gram41_right_eq : splitChild? row12269Orientation.signs box12269_7_gram41_run0 0 0 2 8 (-54634595373192) true = box12269_7_gram41_right := by decide +kernel

private def box12269_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram41_left.bind (run row12269Orientation.signs 4 0x8621618386328132))).map Grid.toRows)
private def box12269_7_gram42_run0 : Option (Grid 12) := box12269_7_gram42_run0Rows.map Grid.ofRows
private theorem box12269_7_gram42_run0_eq : (box12269_7_gram41_left.bind (run row12269Orientation.signs 4 0x8621618386328132)) = box12269_7_gram42_run0 := by decide +kernel

private theorem box12269_7_gram42_run : box12269_7_gram41_left.bind (run row12269Orientation.signs 4 0x8621618386328132) = box12269_7_gram42_run0 :=
  box12269_7_gram42_run0_eq

def box12269_7_gram42 : Tree 12 := .close 4 0x8621618386328132
private theorem box12269_7_gram42_checked : box12269_7_gram42.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box12269_7_gram42_run (by decide +kernel)

private def box12269_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram41_right.bind (run row12269Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12269_7_gram43_run0 : Option (Grid 12) := box12269_7_gram43_run0Rows.map Grid.ofRows
private theorem box12269_7_gram43_run0_eq : (box12269_7_gram41_right.bind (run row12269Orientation.signs 3 0x816286328132)) = box12269_7_gram43_run0 := by decide +kernel

private theorem box12269_7_gram43_run : box12269_7_gram41_right.bind (run row12269Orientation.signs 3 0x816286328132) = box12269_7_gram43_run0 :=
  box12269_7_gram43_run0_eq

def box12269_7_gram43 : Tree 12 := .close 3 0x816286328132
private theorem box12269_7_gram43_checked : box12269_7_gram43.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram43_run (by decide +kernel)

def box12269_7_gram41 : Tree 12 := .split 2 0x81636132 2 8 (-54634595373192) box12269_7_gram42 box12269_7_gram43
private theorem box12269_7_gram41_checked : box12269_7_gram41.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box12269_7_gram41_run box12269_7_gram41_left_eq box12269_7_gram41_right_eq box12269_7_gram42_checked box12269_7_gram43_checked

def box12269_7_gram33 : Tree 12 := .split 8 0x32102130321021303210213032102130 3 6 (67545793703079) box12269_7_gram34 box12269_7_gram41
private theorem box12269_7_gram33_checked : box12269_7_gram33.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box12269_7_gram33_run box12269_7_gram33_left_eq box12269_7_gram33_right_eq box12269_7_gram34_checked box12269_7_gram41_checked

def box12269_7_gram15 : Tree 12 := .split 1 0xb285 2 3 (86702369746827) box12269_7_gram16 box12269_7_gram33
private theorem box12269_7_gram15_checked : box12269_7_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_7_gram15_run box12269_7_gram15_left_eq box12269_7_gram15_right_eq box12269_7_gram16_checked box12269_7_gram33_checked

def box12269_7_gram1 : Tree 12 := .split 1 0x6173 2 8 (-86702370399419) box12269_7_gram2 box12269_7_gram15
private theorem box12269_7_gram1_checked : box12269_7_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram1_run box12269_7_gram1_left_eq box12269_7_gram1_right_eq box12269_7_gram2_checked box12269_7_gram15_checked

private def box12269_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_7_gram44_run0 : Option (Grid 12) := box12269_7_gram44_run0Rows.map Grid.ofRows
private theorem box12269_7_gram44_run0_eq : (box12269_7_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_7_gram44_run0 := by decide +kernel

private theorem box12269_7_gram44_run : box12269_7_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_7_gram44_run0 :=
  box12269_7_gram44_run0_eq

private def box12269_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram44_run0 0 0 2 8 (-86702370399419) false).map Grid.toRows)
private def box12269_7_gram44_left : Option (Grid 12) := box12269_7_gram44_leftRows.map Grid.ofRows
private theorem box12269_7_gram44_left_eq : splitChild? row12269Orientation.signs box12269_7_gram44_run0 0 0 2 8 (-86702370399419) false = box12269_7_gram44_left := by decide +kernel

private def box12269_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram44_run0 0 0 2 8 (-86702370399419) true).map Grid.toRows)
private def box12269_7_gram44_right : Option (Grid 12) := box12269_7_gram44_rightRows.map Grid.ofRows
private theorem box12269_7_gram44_right_eq : splitChild? row12269Orientation.signs box12269_7_gram44_run0 0 0 2 8 (-86702370399419) true = box12269_7_gram44_right := by decide +kernel

private def box12269_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram44_left.bind (run row12269Orientation.signs 9 0x82b5b285b65282b5b285658232b882b5b285))).map Grid.toRows)
private def box12269_7_gram45_run0 : Option (Grid 12) := box12269_7_gram45_run0Rows.map Grid.ofRows
private theorem box12269_7_gram45_run0_eq : (box12269_7_gram44_left.bind (run row12269Orientation.signs 9 0x82b5b285b65282b5b285658232b882b5b285)) = box12269_7_gram45_run0 := by decide +kernel

private theorem box12269_7_gram45_run : box12269_7_gram44_left.bind (run row12269Orientation.signs 9 0x82b5b285b65282b5b285658232b882b5b285) = box12269_7_gram45_run0 :=
  box12269_7_gram45_run0_eq

private def box12269_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram45_run0 0 0 2 3 (79986677560656) false).map Grid.toRows)
private def box12269_7_gram45_left : Option (Grid 12) := box12269_7_gram45_leftRows.map Grid.ofRows
private theorem box12269_7_gram45_left_eq : splitChild? row12269Orientation.signs box12269_7_gram45_run0 0 0 2 3 (79986677560656) false = box12269_7_gram45_left := by decide +kernel

private def box12269_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram45_run0 0 0 2 3 (79986677560656) true).map Grid.toRows)
private def box12269_7_gram45_right : Option (Grid 12) := box12269_7_gram45_rightRows.map Grid.ofRows
private theorem box12269_7_gram45_right_eq : splitChild? row12269Orientation.signs box12269_7_gram45_run0 0 0 2 3 (79986677560656) true = box12269_7_gram45_right := by decide +kernel

private def box12269_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram45_left.bind (run row12269Orientation.signs 11 0x906393b263b2b63263b832b8b386b683b682b3828632))).map Grid.toRows)
private def box12269_7_gram46_run0 : Option (Grid 12) := box12269_7_gram46_run0Rows.map Grid.ofRows
private theorem box12269_7_gram46_run0_eq : (box12269_7_gram45_left.bind (run row12269Orientation.signs 11 0x906393b263b2b63263b832b8b386b683b682b3828632)) = box12269_7_gram46_run0 := by decide +kernel

private theorem box12269_7_gram46_run : box12269_7_gram45_left.bind (run row12269Orientation.signs 11 0x906393b263b2b63263b832b8b386b683b682b3828632) = box12269_7_gram46_run0 :=
  box12269_7_gram46_run0_eq

def box12269_7_gram46 : Tree 12 := .close 11 0x906393b263b2b63263b832b8b386b683b682b3828632
private theorem box12269_7_gram46_checked : box12269_7_gram46.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box12269_7_gram46_run (by decide +kernel)

private def box12269_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram45_right.bind (run row12269Orientation.signs 13 0x327672b1b182816286326132213061203210b183b38281322130))).map Grid.toRows)
private def box12269_7_gram47_run0 : Option (Grid 12) := box12269_7_gram47_run0Rows.map Grid.ofRows
private theorem box12269_7_gram47_run0_eq : (box12269_7_gram45_right.bind (run row12269Orientation.signs 13 0x327672b1b182816286326132213061203210b183b38281322130)) = box12269_7_gram47_run0 := by decide +kernel

private theorem box12269_7_gram47_run : box12269_7_gram45_right.bind (run row12269Orientation.signs 13 0x327672b1b182816286326132213061203210b183b38281322130) = box12269_7_gram47_run0 :=
  box12269_7_gram47_run0_eq

def box12269_7_gram47 : Tree 12 := .close 13 0x327672b1b182816286326132213061203210b183b38281322130
private theorem box12269_7_gram47_checked : box12269_7_gram47.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram47_run (by decide +kernel)

def box12269_7_gram45 : Tree 12 := .split 9 0x82b5b285b65282b5b285658232b882b5b285 2 3 (79986677560656) box12269_7_gram46 box12269_7_gram47
private theorem box12269_7_gram45_checked : box12269_7_gram45.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram45_run box12269_7_gram45_left_eq box12269_7_gram45_right_eq box12269_7_gram46_checked box12269_7_gram47_checked

private theorem box12269_7_gram48_run : box12269_7_gram44_right.bind (run row12269Orientation.signs 0 0x0) = box12269_7_gram44_right :=
  run_from_zero row12269Orientation.signs 0 box12269_7_gram44_right

private def box12269_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram44_right 0 0 2 3 (86702369746827) false).map Grid.toRows)
private def box12269_7_gram48_left : Option (Grid 12) := box12269_7_gram48_leftRows.map Grid.ofRows
private theorem box12269_7_gram48_left_eq : splitChild? row12269Orientation.signs box12269_7_gram44_right 0 0 2 3 (86702369746827) false = box12269_7_gram48_left := by decide +kernel

private def box12269_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram44_right 0 0 2 3 (86702369746827) true).map Grid.toRows)
private def box12269_7_gram48_right : Option (Grid 12) := box12269_7_gram48_rightRows.map Grid.ofRows
private theorem box12269_7_gram48_right_eq : splitChild? row12269Orientation.signs box12269_7_gram44_right 0 0 2 3 (86702369746827) true = box12269_7_gram48_right := by decide +kernel

private def box12269_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram48_left.bind (run row12269Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12269_7_gram49_run0 : Option (Grid 12) := box12269_7_gram49_run0Rows.map Grid.ofRows
private theorem box12269_7_gram49_run0_eq : (box12269_7_gram48_left.bind (run row12269Orientation.signs 1 0x6032)) = box12269_7_gram49_run0 := by decide +kernel

private theorem box12269_7_gram49_run : box12269_7_gram48_left.bind (run row12269Orientation.signs 1 0x6032) = box12269_7_gram49_run0 :=
  box12269_7_gram49_run0_eq

private def box12269_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram49_run0 0 0 3 6 (160344178163677) false).map Grid.toRows)
private def box12269_7_gram49_left : Option (Grid 12) := box12269_7_gram49_leftRows.map Grid.ofRows
private theorem box12269_7_gram49_left_eq : splitChild? row12269Orientation.signs box12269_7_gram49_run0 0 0 3 6 (160344178163677) false = box12269_7_gram49_left := by decide +kernel

private def box12269_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram49_run0 0 0 3 6 (160344178163677) true).map Grid.toRows)
private def box12269_7_gram49_right : Option (Grid 12) := box12269_7_gram49_rightRows.map Grid.ofRows
private theorem box12269_7_gram49_right_eq : splitChild? row12269Orientation.signs box12269_7_gram49_run0 0 0 3 6 (160344178163677) true = box12269_7_gram49_right := by decide +kernel

private def box12269_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram49_left.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_7_gram50_run0 : Option (Grid 12) := box12269_7_gram50_run0Rows.map Grid.ofRows
private theorem box12269_7_gram50_run0_eq : (box12269_7_gram49_left.bind (run row12269Orientation.signs 1 0x6130)) = box12269_7_gram50_run0 := by decide +kernel

private theorem box12269_7_gram50_run : box12269_7_gram49_left.bind (run row12269Orientation.signs 1 0x6130) = box12269_7_gram50_run0 :=
  box12269_7_gram50_run0_eq

private def box12269_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram50_run0 0 0 2 8 (-53924485936100) false).map Grid.toRows)
private def box12269_7_gram50_left : Option (Grid 12) := box12269_7_gram50_leftRows.map Grid.ofRows
private theorem box12269_7_gram50_left_eq : splitChild? row12269Orientation.signs box12269_7_gram50_run0 0 0 2 8 (-53924485936100) false = box12269_7_gram50_left := by decide +kernel

private def box12269_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram50_run0 0 0 2 8 (-53924485936100) true).map Grid.toRows)
private def box12269_7_gram50_right : Option (Grid 12) := box12269_7_gram50_rightRows.map Grid.ofRows
private theorem box12269_7_gram50_right_eq : splitChild? row12269Orientation.signs box12269_7_gram50_run0 0 0 2 8 (-53924485936100) true = box12269_7_gram50_right := by decide +kernel

private def box12269_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram50_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_7_gram51_run0 : Option (Grid 12) := box12269_7_gram51_run0Rows.map Grid.ofRows
private theorem box12269_7_gram51_run0_eq : (box12269_7_gram50_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_7_gram51_run0 := by decide +kernel

private theorem box12269_7_gram51_run : box12269_7_gram50_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_7_gram51_run0 :=
  box12269_7_gram51_run0_eq

private def box12269_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram51_run0 0 0 2 3 (53924485609803) false).map Grid.toRows)
private def box12269_7_gram51_left : Option (Grid 12) := box12269_7_gram51_leftRows.map Grid.ofRows
private theorem box12269_7_gram51_left_eq : splitChild? row12269Orientation.signs box12269_7_gram51_run0 0 0 2 3 (53924485609803) false = box12269_7_gram51_left := by decide +kernel

private def box12269_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_7_gram51_run0 0 0 2 3 (53924485609803) true).map Grid.toRows)
private def box12269_7_gram51_right : Option (Grid 12) := box12269_7_gram51_rightRows.map Grid.ofRows
private theorem box12269_7_gram51_right_eq : splitChild? row12269Orientation.signs box12269_7_gram51_run0 0 0 2 3 (53924485609803) true = box12269_7_gram51_right := by decide +kernel

private def box12269_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram51_left.bind (run row12269Orientation.signs 3 0x906393b2b382))).map Grid.toRows)
private def box12269_7_gram52_run0 : Option (Grid 12) := box12269_7_gram52_run0Rows.map Grid.ofRows
private theorem box12269_7_gram52_run0_eq : (box12269_7_gram51_left.bind (run row12269Orientation.signs 3 0x906393b2b382)) = box12269_7_gram52_run0 := by decide +kernel

private theorem box12269_7_gram52_run : box12269_7_gram51_left.bind (run row12269Orientation.signs 3 0x906393b2b382) = box12269_7_gram52_run0 :=
  box12269_7_gram52_run0_eq

def box12269_7_gram52 : Tree 12 := .close 3 0x906393b2b382
private theorem box12269_7_gram52_checked : box12269_7_gram52.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box12269_7_gram52_run (by decide +kernel)

private def box12269_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram51_right.bind (run row12269Orientation.signs 5 0x21838162863261322130))).map Grid.toRows)
private def box12269_7_gram53_run0 : Option (Grid 12) := box12269_7_gram53_run0Rows.map Grid.ofRows
private theorem box12269_7_gram53_run0_eq : (box12269_7_gram51_right.bind (run row12269Orientation.signs 5 0x21838162863261322130)) = box12269_7_gram53_run0 := by decide +kernel

private theorem box12269_7_gram53_run : box12269_7_gram51_right.bind (run row12269Orientation.signs 5 0x21838162863261322130) = box12269_7_gram53_run0 :=
  box12269_7_gram53_run0_eq

def box12269_7_gram53 : Tree 12 := .close 5 0x21838162863261322130
private theorem box12269_7_gram53_checked : box12269_7_gram53.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram53_run (by decide +kernel)

def box12269_7_gram51 : Tree 12 := .split 1 0xb285 2 3 (53924485609803) box12269_7_gram52 box12269_7_gram53
private theorem box12269_7_gram51_checked : box12269_7_gram51.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram50_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram51_run box12269_7_gram51_left_eq box12269_7_gram51_right_eq box12269_7_gram52_checked box12269_7_gram53_checked

private def box12269_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram50_right.bind (run row12269Orientation.signs 2 0x80638620))).map Grid.toRows)
private def box12269_7_gram54_run0 : Option (Grid 12) := box12269_7_gram54_run0Rows.map Grid.ofRows
private theorem box12269_7_gram54_run0_eq : (box12269_7_gram50_right.bind (run row12269Orientation.signs 2 0x80638620)) = box12269_7_gram54_run0 := by decide +kernel

private theorem box12269_7_gram54_run : box12269_7_gram50_right.bind (run row12269Orientation.signs 2 0x80638620) = box12269_7_gram54_run0 :=
  box12269_7_gram54_run0_eq

def box12269_7_gram54 : Tree 12 := .close 2 0x80638620
private theorem box12269_7_gram54_checked : box12269_7_gram54.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram54_run (by decide +kernel)

def box12269_7_gram50 : Tree 12 := .split 1 0x6130 2 8 (-53924485936100) box12269_7_gram51 box12269_7_gram54
private theorem box12269_7_gram50_checked : box12269_7_gram50.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram50_run box12269_7_gram50_left_eq box12269_7_gram50_right_eq box12269_7_gram51_checked box12269_7_gram54_checked

private def box12269_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram49_right.bind (run row12269Orientation.signs 6 0x863086206082806260328630))).map Grid.toRows)
private def box12269_7_gram55_run0 : Option (Grid 12) := box12269_7_gram55_run0Rows.map Grid.ofRows
private theorem box12269_7_gram55_run0_eq : (box12269_7_gram49_right.bind (run row12269Orientation.signs 6 0x863086206082806260328630)) = box12269_7_gram55_run0 := by decide +kernel

private theorem box12269_7_gram55_run : box12269_7_gram49_right.bind (run row12269Orientation.signs 6 0x863086206082806260328630) = box12269_7_gram55_run0 :=
  box12269_7_gram55_run0_eq

def box12269_7_gram55 : Tree 12 := .close 6 0x863086206082806260328630
private theorem box12269_7_gram55_checked : box12269_7_gram55.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram55_run (by decide +kernel)

def box12269_7_gram49 : Tree 12 := .split 1 0x6032 3 6 (160344178163677) box12269_7_gram50 box12269_7_gram55
private theorem box12269_7_gram49_checked : box12269_7_gram49.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box12269_7_gram49_run box12269_7_gram49_left_eq box12269_7_gram49_right_eq box12269_7_gram50_checked box12269_7_gram55_checked

private def box12269_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_7_gram48_right.bind (run row12269Orientation.signs 15 0x816361828632813282313210816286326132213061203210213032102130))).map Grid.toRows)
private def box12269_7_gram56_run0 : Option (Grid 12) := box12269_7_gram56_run0Rows.map Grid.ofRows
private theorem box12269_7_gram56_run0_eq : (box12269_7_gram48_right.bind (run row12269Orientation.signs 15 0x816361828632813282313210816286326132213061203210213032102130)) = box12269_7_gram56_run0 := by decide +kernel

private theorem box12269_7_gram56_run : box12269_7_gram48_right.bind (run row12269Orientation.signs 15 0x816361828632813282313210816286326132213061203210213032102130) = box12269_7_gram56_run0 :=
  box12269_7_gram56_run0_eq

def box12269_7_gram56 : Tree 12 := .close 15 0x816361828632813282313210816286326132213061203210213032102130
private theorem box12269_7_gram56_checked : box12269_7_gram56.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box12269_7_gram56_run (by decide +kernel)

def box12269_7_gram48 : Tree 12 := .split 0 0x0 2 3 (86702369746827) box12269_7_gram49 box12269_7_gram56
private theorem box12269_7_gram48_checked : box12269_7_gram48.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box12269_7_gram48_run box12269_7_gram48_left_eq box12269_7_gram48_right_eq box12269_7_gram49_checked box12269_7_gram56_checked

def box12269_7_gram44 : Tree 12 := .split 1 0x8673 2 8 (-86702370399419) box12269_7_gram45 box12269_7_gram48
private theorem box12269_7_gram44_checked : box12269_7_gram44.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_7_gram44_run box12269_7_gram44_left_eq box12269_7_gram44_right_eq box12269_7_gram45_checked box12269_7_gram48_checked

def box12269_7_gram0 : Tree 12 := .split 0 0x0 3 6 (113944985933378) box12269_7_gram1 box12269_7_gram44
private theorem box12269_7_gram0_checked : box12269_7_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_7_start = true :=
  Tree.checkToFrom_split_eq box12269_7_gram0_run box12269_7_gram0_left_eq box12269_7_gram0_right_eq box12269_7_gram1_checked box12269_7_gram44_checked

def box12269_7 : CoherenceTree 12 := .box box12269_7_gram0

theorem box12269_7_checked : box12269_7.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12269_7_gram0)
    box12269_7_start_eq box12269_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
