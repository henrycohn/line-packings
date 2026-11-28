module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12269_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12269_5_start : Option (Grid 12) := box12269_5_startRows.map Grid.ofRows
private theorem box12269_5_start_eq : (some (angleStart row12269Pattern row12269Cuts (205635062673177, 206004498580110))) = box12269_5_start := by decide +kernel

private def box12269_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_start.bind (run row12269Orientation.signs 2 0x32104031))).map Grid.toRows)
private def box12269_5_gram0_run0 : Option (Grid 12) := box12269_5_gram0_run0Rows.map Grid.ofRows
private theorem box12269_5_gram0_run0_eq : (box12269_5_start.bind (run row12269Orientation.signs 2 0x32104031)) = box12269_5_gram0_run0 := by decide +kernel

private theorem box12269_5_gram0_run : box12269_5_start.bind (run row12269Orientation.signs 2 0x32104031) = box12269_5_gram0_run0 :=
  box12269_5_gram0_run0_eq

private def box12269_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram0_run0 0 0 3 6 (112494026408898) false).map Grid.toRows)
private def box12269_5_gram0_left : Option (Grid 12) := box12269_5_gram0_leftRows.map Grid.ofRows
private theorem box12269_5_gram0_left_eq : splitChild? row12269Orientation.signs box12269_5_gram0_run0 0 0 3 6 (112494026408898) false = box12269_5_gram0_left := by decide +kernel

private def box12269_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram0_run0 0 0 3 6 (112494026408898) true).map Grid.toRows)
private def box12269_5_gram0_right : Option (Grid 12) := box12269_5_gram0_rightRows.map Grid.ofRows
private theorem box12269_5_gram0_right_eq : splitChild? row12269Orientation.signs box12269_5_gram0_run0 0 0 3 6 (112494026408898) true = box12269_5_gram0_right := by decide +kernel

private theorem box12269_5_gram1_run : box12269_5_gram0_left.bind (run row12269Orientation.signs 0 0x0) = box12269_5_gram0_left :=
  run_from_zero row12269Orientation.signs 0 box12269_5_gram0_left

private def box12269_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram0_left 0 0 2 8 (-85077630362261) false).map Grid.toRows)
private def box12269_5_gram1_left : Option (Grid 12) := box12269_5_gram1_leftRows.map Grid.ofRows
private theorem box12269_5_gram1_left_eq : splitChild? row12269Orientation.signs box12269_5_gram0_left 0 0 2 8 (-85077630362261) false = box12269_5_gram1_left := by decide +kernel

private def box12269_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram0_left 0 0 2 8 (-85077630362261) true).map Grid.toRows)
private def box12269_5_gram1_right : Option (Grid 12) := box12269_5_gram1_rightRows.map Grid.ofRows
private theorem box12269_5_gram1_right_eq : splitChild? row12269Orientation.signs box12269_5_gram0_left 0 0 2 8 (-85077630362261) true = box12269_5_gram1_right := by decide +kernel

private def box12269_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram1_left.bind (run row12269Orientation.signs 12 0xb652b285b682658282b5b28582b5b28582b5b28582b5b285))).map Grid.toRows)
private def box12269_5_gram2_run0 : Option (Grid 12) := box12269_5_gram2_run0Rows.map Grid.ofRows
private theorem box12269_5_gram2_run0_eq : (box12269_5_gram1_left.bind (run row12269Orientation.signs 12 0xb652b285b682658282b5b28582b5b28582b5b28582b5b285)) = box12269_5_gram2_run0 := by decide +kernel

private theorem box12269_5_gram2_run : box12269_5_gram1_left.bind (run row12269Orientation.signs 12 0xb652b285b682658282b5b28582b5b28582b5b28582b5b285) = box12269_5_gram2_run0 :=
  box12269_5_gram2_run0_eq

private def box12269_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram2_run0 0 0 2 3 (80275037237660) false).map Grid.toRows)
private def box12269_5_gram2_left : Option (Grid 12) := box12269_5_gram2_leftRows.map Grid.ofRows
private theorem box12269_5_gram2_left_eq : splitChild? row12269Orientation.signs box12269_5_gram2_run0 0 0 2 3 (80275037237660) false = box12269_5_gram2_left := by decide +kernel

private def box12269_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram2_run0 0 0 2 3 (80275037237660) true).map Grid.toRows)
private def box12269_5_gram2_right : Option (Grid 12) := box12269_5_gram2_rightRows.map Grid.ofRows
private theorem box12269_5_gram2_right_eq : splitChild? row12269Orientation.signs box12269_5_gram2_run0 0 0 2 3 (80275037237660) true = box12269_5_gram2_right := by decide +kernel

private def box12269_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram2_left.bind (run row12269Orientation.signs 2 0xb183b382))).map Grid.toRows)
private def box12269_5_gram3_run0 : Option (Grid 12) := box12269_5_gram3_run0Rows.map Grid.ofRows
private theorem box12269_5_gram3_run0_eq : (box12269_5_gram2_left.bind (run row12269Orientation.signs 2 0xb183b382)) = box12269_5_gram3_run0 := by decide +kernel

private theorem box12269_5_gram3_run : box12269_5_gram2_left.bind (run row12269Orientation.signs 2 0xb183b382) = box12269_5_gram3_run0 :=
  box12269_5_gram3_run0_eq

private def box12269_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram3_run0 0 0 3 6 (65738790323292) false).map Grid.toRows)
private def box12269_5_gram3_left : Option (Grid 12) := box12269_5_gram3_leftRows.map Grid.ofRows
private theorem box12269_5_gram3_left_eq : splitChild? row12269Orientation.signs box12269_5_gram3_run0 0 0 3 6 (65738790323292) false = box12269_5_gram3_left := by decide +kernel

private def box12269_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram3_run0 0 0 3 6 (65738790323292) true).map Grid.toRows)
private def box12269_5_gram3_right : Option (Grid 12) := box12269_5_gram3_rightRows.map Grid.ofRows
private theorem box12269_5_gram3_right_eq : splitChild? row12269Orientation.signs box12269_5_gram3_run0 0 0 3 6 (65738790323292) true = box12269_5_gram3_right := by decide +kernel

private def box12269_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram3_left.bind (run row12269Orientation.signs 21 0x64b96130b63292b6b386328686b2b382b632328686b281b2b382b632b13260322130b386328686b2b632))).map Grid.toRows)
private def box12269_5_gram4_run0 : Option (Grid 12) := box12269_5_gram4_run0Rows.map Grid.ofRows
private theorem box12269_5_gram4_run0_eq : (box12269_5_gram3_left.bind (run row12269Orientation.signs 21 0x64b96130b63292b6b386328686b2b382b632328686b281b2b382b632b13260322130b386328686b2b632)) = box12269_5_gram4_run0 := by decide +kernel

private theorem box12269_5_gram4_run : box12269_5_gram3_left.bind (run row12269Orientation.signs 21 0x64b96130b63292b6b386328686b2b382b632328686b281b2b382b632b13260322130b386328686b2b632) = box12269_5_gram4_run0 :=
  box12269_5_gram4_run0_eq

private def box12269_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram4_run0 0 0 2 3 (51183911341070) false).map Grid.toRows)
private def box12269_5_gram4_left : Option (Grid 12) := box12269_5_gram4_leftRows.map Grid.ofRows
private theorem box12269_5_gram4_left_eq : splitChild? row12269Orientation.signs box12269_5_gram4_run0 0 0 2 3 (51183911341070) false = box12269_5_gram4_left := by decide +kernel

private def box12269_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram4_run0 0 0 2 3 (51183911341070) true).map Grid.toRows)
private def box12269_5_gram4_right : Option (Grid 12) := box12269_5_gram4_rightRows.map Grid.ofRows
private theorem box12269_5_gram4_right_eq : splitChild? row12269Orientation.signs box12269_5_gram4_run0 0 0 2 3 (51183911341070) true = box12269_5_gram4_right := by decide +kernel

private def box12269_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram4_left.bind (run row12269Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12269_5_gram5_run0 : Option (Grid 12) := box12269_5_gram5_run0Rows.map Grid.ofRows
private theorem box12269_5_gram5_run0_eq : (box12269_5_gram4_left.bind (run row12269Orientation.signs 1 0x8632)) = box12269_5_gram5_run0 := by decide +kernel

private theorem box12269_5_gram5_run : box12269_5_gram4_left.bind (run row12269Orientation.signs 1 0x8632) = box12269_5_gram5_run0 :=
  box12269_5_gram5_run0_eq

def box12269_5_gram5 : Tree 12 := .close 1 0x8632
private theorem box12269_5_gram5_checked : box12269_5_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box12269_5_gram5_run (by decide +kernel)

private def box12269_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram4_right.bind (run row12269Orientation.signs 12 0x8194918284616194816391b2638261828632b13281322130))).map Grid.toRows)
private def box12269_5_gram6_run0 : Option (Grid 12) := box12269_5_gram6_run0Rows.map Grid.ofRows
private theorem box12269_5_gram6_run0_eq : (box12269_5_gram4_right.bind (run row12269Orientation.signs 12 0x8194918284616194816391b2638261828632b13281322130)) = box12269_5_gram6_run0 := by decide +kernel

private theorem box12269_5_gram6_run : box12269_5_gram4_right.bind (run row12269Orientation.signs 12 0x8194918284616194816391b2638261828632b13281322130) = box12269_5_gram6_run0 :=
  box12269_5_gram6_run0_eq

def box12269_5_gram6 : Tree 12 := .close 12 0x8194918284616194816391b2638261828632b13281322130
private theorem box12269_5_gram6_checked : box12269_5_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram6_run (by decide +kernel)

def box12269_5_gram4 : Tree 12 := .split 21 0x64b96130b63292b6b386328686b2b382b632328686b281b2b382b632b13260322130b386328686b2b632 2 3 (51183911341070) box12269_5_gram5 box12269_5_gram6
private theorem box12269_5_gram4_checked : box12269_5_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram4_run box12269_5_gram4_left_eq box12269_5_gram4_right_eq box12269_5_gram5_checked box12269_5_gram6_checked

private def box12269_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram3_right.bind (run row12269Orientation.signs 7 0x863263b832b8b38686b2b6328632))).map Grid.toRows)
private def box12269_5_gram7_run0 : Option (Grid 12) := box12269_5_gram7_run0Rows.map Grid.ofRows
private theorem box12269_5_gram7_run0_eq : (box12269_5_gram3_right.bind (run row12269Orientation.signs 7 0x863263b832b8b38686b2b6328632)) = box12269_5_gram7_run0 := by decide +kernel

private theorem box12269_5_gram7_run : box12269_5_gram3_right.bind (run row12269Orientation.signs 7 0x863263b832b8b38686b2b6328632) = box12269_5_gram7_run0 :=
  box12269_5_gram7_run0_eq

def box12269_5_gram7 : Tree 12 := .close 7 0x863263b832b8b38686b2b6328632
private theorem box12269_5_gram7_checked : box12269_5_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram7_run (by decide +kernel)

def box12269_5_gram3 : Tree 12 := .split 2 0xb183b382 3 6 (65738790323292) box12269_5_gram4 box12269_5_gram7
private theorem box12269_5_gram3_checked : box12269_5_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram3_run box12269_5_gram3_left_eq box12269_5_gram3_right_eq box12269_5_gram4_checked box12269_5_gram7_checked

private def box12269_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram2_right.bind (run row12269Orientation.signs 31 0x72b13210b6a7b182b65265328132a671b721213032102130b1203210b182b08281326132b02121303210b1828132213061203210b183b382813260322130))).map Grid.toRows)
private def box12269_5_gram8_run0 : Option (Grid 12) := box12269_5_gram8_run0Rows.map Grid.ofRows
private theorem box12269_5_gram8_run0_eq : (box12269_5_gram2_right.bind (run row12269Orientation.signs 31 0x72b13210b6a7b182b65265328132a671b721213032102130b1203210b182b08281326132b02121303210b1828132213061203210b183b382813260322130)) = box12269_5_gram8_run0 := by decide +kernel

private theorem box12269_5_gram8_run : box12269_5_gram2_right.bind (run row12269Orientation.signs 31 0x72b13210b6a7b182b65265328132a671b721213032102130b1203210b182b08281326132b02121303210b1828132213061203210b183b382813260322130) = box12269_5_gram8_run0 :=
  box12269_5_gram8_run0_eq

private def box12269_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram8_run0 0 0 3 6 (65738790323292) false).map Grid.toRows)
private def box12269_5_gram8_left : Option (Grid 12) := box12269_5_gram8_leftRows.map Grid.ofRows
private theorem box12269_5_gram8_left_eq : splitChild? row12269Orientation.signs box12269_5_gram8_run0 0 0 3 6 (65738790323292) false = box12269_5_gram8_left := by decide +kernel

private def box12269_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram8_run0 0 0 3 6 (65738790323292) true).map Grid.toRows)
private def box12269_5_gram8_right : Option (Grid 12) := box12269_5_gram8_rightRows.map Grid.ofRows
private theorem box12269_5_gram8_right_eq : splitChild? row12269Orientation.signs box12269_5_gram8_run0 0 0 3 6 (65738790323292) true = box12269_5_gram8_right := by decide +kernel

private def box12269_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram8_left.bind (run row12269Orientation.signs 5 0xb6a7a671b72172636132))).map Grid.toRows)
private def box12269_5_gram9_run0 : Option (Grid 12) := box12269_5_gram9_run0Rows.map Grid.ofRows
private theorem box12269_5_gram9_run0_eq : (box12269_5_gram8_left.bind (run row12269Orientation.signs 5 0xb6a7a671b72172636132)) = box12269_5_gram9_run0 := by decide +kernel

private theorem box12269_5_gram9_run : box12269_5_gram8_left.bind (run row12269Orientation.signs 5 0xb6a7a671b72172636132) = box12269_5_gram9_run0 :=
  box12269_5_gram9_run0_eq

private def box12269_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram9_run0 0 0 3 6 (42361172280489) false).map Grid.toRows)
private def box12269_5_gram9_left : Option (Grid 12) := box12269_5_gram9_leftRows.map Grid.ofRows
private theorem box12269_5_gram9_left_eq : splitChild? row12269Orientation.signs box12269_5_gram9_run0 0 0 3 6 (42361172280489) false = box12269_5_gram9_left := by decide +kernel

private def box12269_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram9_run0 0 0 3 6 (42361172280489) true).map Grid.toRows)
private def box12269_5_gram9_right : Option (Grid 12) := box12269_5_gram9_rightRows.map Grid.ofRows
private theorem box12269_5_gram9_right_eq : splitChild? row12269Orientation.signs box12269_5_gram9_run0 0 0 3 6 (42361172280489) true = box12269_5_gram9_right := by decide +kernel

private def box12269_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram9_left.bind (run row12269Orientation.signs 31 0xb98292b1b92192b6b19691b2b982b13292b1b6a792b6b762b362b132a671b6a7a1b2b762b362b132a671b6a7a1b2b762b362b6a7a276a671b72172636132))).map Grid.toRows)
private def box12269_5_gram10_run0 : Option (Grid 12) := box12269_5_gram10_run0Rows.map Grid.ofRows
private theorem box12269_5_gram10_run0_eq : (box12269_5_gram9_left.bind (run row12269Orientation.signs 31 0xb98292b1b92192b6b19691b2b982b13292b1b6a792b6b762b362b132a671b6a7a1b2b762b362b132a671b6a7a1b2b762b362b6a7a276a671b72172636132)) = box12269_5_gram10_run0 := by decide +kernel

private theorem box12269_5_gram10_run : box12269_5_gram9_left.bind (run row12269Orientation.signs 31 0xb98292b1b92192b6b19691b2b982b13292b1b6a792b6b762b362b132a671b6a7a1b2b762b362b132a671b6a7a1b2b762b362b6a7a276a671b72172636132) = box12269_5_gram10_run0 :=
  box12269_5_gram10_run0_eq

def box12269_5_gram10 : Tree 12 := .close 31 0xb98292b1b92192b6b19691b2b982b13292b1b6a792b6b762b362b132a671b6a7a1b2b762b362b132a671b6a7a1b2b762b362b6a7a276a671b72172636132
private theorem box12269_5_gram10_checked : box12269_5_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box12269_5_gram10_run (by decide +kernel)

private def box12269_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram9_right.bind (run row12269Orientation.signs 29 0xb96292b1b6a792b69286b18386b281b2b1a2b362a671a271b721b6a7a276a194a1b291b2b132713292b1a671a271b721a276b1837263b3626132))).map Grid.toRows)
private def box12269_5_gram11_run0 : Option (Grid 12) := box12269_5_gram11_run0Rows.map Grid.ofRows
private theorem box12269_5_gram11_run0_eq : (box12269_5_gram9_right.bind (run row12269Orientation.signs 29 0xb96292b1b6a792b69286b18386b281b2b1a2b362a671a271b721b6a7a276a194a1b291b2b132713292b1a671a271b721a276b1837263b3626132)) = box12269_5_gram11_run0 := by decide +kernel

private theorem box12269_5_gram11_run : box12269_5_gram9_right.bind (run row12269Orientation.signs 29 0xb96292b1b6a792b69286b18386b281b2b1a2b362a671a271b721b6a7a276a194a1b291b2b132713292b1a671a271b721a276b1837263b3626132) = box12269_5_gram11_run0 :=
  box12269_5_gram11_run0_eq

def box12269_5_gram11 : Tree 12 := .close 29 0xb96292b1b6a792b69286b18386b281b2b1a2b362a671a271b721b6a7a276a194a1b291b2b132713292b1a671a271b721a276b1837263b3626132
private theorem box12269_5_gram11_checked : box12269_5_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram11_run (by decide +kernel)

def box12269_5_gram9 : Tree 12 := .split 5 0xb6a7a671b72172636132 3 6 (42361172280489) box12269_5_gram10 box12269_5_gram11
private theorem box12269_5_gram9_checked : box12269_5_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram9_run box12269_5_gram9_left_eq box12269_5_gram9_right_eq box12269_5_gram10_checked box12269_5_gram11_checked

private def box12269_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram8_right.bind (run row12269Orientation.signs 17 0xb76363b2b372b362b63272b1b721b321b6a7b172b1327132a671b7217263b3626132))).map Grid.toRows)
private def box12269_5_gram12_run0 : Option (Grid 12) := box12269_5_gram12_run0Rows.map Grid.ofRows
private theorem box12269_5_gram12_run0_eq : (box12269_5_gram8_right.bind (run row12269Orientation.signs 17 0xb76363b2b372b362b63272b1b721b321b6a7b172b1327132a671b7217263b3626132)) = box12269_5_gram12_run0 := by decide +kernel

private theorem box12269_5_gram12_run : box12269_5_gram8_right.bind (run row12269Orientation.signs 17 0xb76363b2b372b362b63272b1b721b321b6a7b172b1327132a671b7217263b3626132) = box12269_5_gram12_run0 :=
  box12269_5_gram12_run0_eq

def box12269_5_gram12 : Tree 12 := .close 17 0xb76363b2b372b362b63272b1b721b321b6a7b172b1327132a671b7217263b3626132
private theorem box12269_5_gram12_checked : box12269_5_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram12_run (by decide +kernel)

def box12269_5_gram8 : Tree 12 := .split 31 0x72b13210b6a7b182b65265328132a671b721213032102130b1203210b182b08281326132b02121303210b1828132213061203210b183b382813260322130 3 6 (65738790323292) box12269_5_gram9 box12269_5_gram12
private theorem box12269_5_gram8_checked : box12269_5_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12269_5_gram8_run box12269_5_gram8_left_eq box12269_5_gram8_right_eq box12269_5_gram9_checked box12269_5_gram12_checked

def box12269_5_gram2 : Tree 12 := .split 12 0xb652b285b682658282b5b28582b5b28582b5b28582b5b285 2 3 (80275037237660) box12269_5_gram3 box12269_5_gram8
private theorem box12269_5_gram2_checked : box12269_5_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram2_run box12269_5_gram2_left_eq box12269_5_gram2_right_eq box12269_5_gram3_checked box12269_5_gram8_checked

private def box12269_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram1_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_5_gram13_run0 : Option (Grid 12) := box12269_5_gram13_run0Rows.map Grid.ofRows
private theorem box12269_5_gram13_run0_eq : (box12269_5_gram1_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_5_gram13_run0 := by decide +kernel

private theorem box12269_5_gram13_run : box12269_5_gram1_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_5_gram13_run0 :=
  box12269_5_gram13_run0_eq

private def box12269_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram13_run0 0 0 2 3 (85077629732278) false).map Grid.toRows)
private def box12269_5_gram13_left : Option (Grid 12) := box12269_5_gram13_leftRows.map Grid.ofRows
private theorem box12269_5_gram13_left_eq : splitChild? row12269Orientation.signs box12269_5_gram13_run0 0 0 2 3 (85077629732278) false = box12269_5_gram13_left := by decide +kernel

private def box12269_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram13_run0 0 0 2 3 (85077629732278) true).map Grid.toRows)
private def box12269_5_gram13_right : Option (Grid 12) := box12269_5_gram13_rightRows.map Grid.ofRows
private theorem box12269_5_gram13_right_eq : splitChild? row12269Orientation.signs box12269_5_gram13_run0 0 0 2 3 (85077629732278) true = box12269_5_gram13_right := by decide +kernel

private def box12269_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram13_left.bind (run row12269Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12269_5_gram14_run0 : Option (Grid 12) := box12269_5_gram14_run0Rows.map Grid.ofRows
private theorem box12269_5_gram14_run0_eq : (box12269_5_gram13_left.bind (run row12269Orientation.signs 1 0x2130)) = box12269_5_gram14_run0 := by decide +kernel

private theorem box12269_5_gram14_run : box12269_5_gram13_left.bind (run row12269Orientation.signs 1 0x2130) = box12269_5_gram14_run0 :=
  box12269_5_gram14_run0_eq

private def box12269_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram14_run0 0 0 3 6 (65738790323292) false).map Grid.toRows)
private def box12269_5_gram14_left : Option (Grid 12) := box12269_5_gram14_leftRows.map Grid.ofRows
private theorem box12269_5_gram14_left_eq : splitChild? row12269Orientation.signs box12269_5_gram14_run0 0 0 3 6 (65738790323292) false = box12269_5_gram14_left := by decide +kernel

private def box12269_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram14_run0 0 0 3 6 (65738790323292) true).map Grid.toRows)
private def box12269_5_gram14_right : Option (Grid 12) := box12269_5_gram14_rightRows.map Grid.ofRows
private theorem box12269_5_gram14_right_eq : splitChild? row12269Orientation.signs box12269_5_gram14_run0 0 0 3 6 (65738790323292) true = box12269_5_gram14_right := by decide +kernel

private def box12269_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram14_left.bind (run row12269Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12269_5_gram15_run0 : Option (Grid 12) := box12269_5_gram15_run0Rows.map Grid.ofRows
private theorem box12269_5_gram15_run0_eq : (box12269_5_gram14_left.bind (run row12269Orientation.signs 1 0x6532)) = box12269_5_gram15_run0 := by decide +kernel

private theorem box12269_5_gram15_run : box12269_5_gram14_left.bind (run row12269Orientation.signs 1 0x6532) = box12269_5_gram15_run0 :=
  box12269_5_gram15_run0_eq

private def box12269_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram15_run0 0 0 2 8 (-52030592299974) false).map Grid.toRows)
private def box12269_5_gram15_left : Option (Grid 12) := box12269_5_gram15_leftRows.map Grid.ofRows
private theorem box12269_5_gram15_left_eq : splitChild? row12269Orientation.signs box12269_5_gram15_run0 0 0 2 8 (-52030592299974) false = box12269_5_gram15_left := by decide +kernel

private def box12269_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram15_run0 0 0 2 8 (-52030592299974) true).map Grid.toRows)
private def box12269_5_gram15_right : Option (Grid 12) := box12269_5_gram15_rightRows.map Grid.ofRows
private theorem box12269_5_gram15_right_eq : splitChild? row12269Orientation.signs box12269_5_gram15_run0 0 0 2 8 (-52030592299974) true = box12269_5_gram15_right := by decide +kernel

private def box12269_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram15_left.bind (run row12269Orientation.signs 7 0x6130608286526032b685b2856582))).map Grid.toRows)
private def box12269_5_gram16_run0 : Option (Grid 12) := box12269_5_gram16_run0Rows.map Grid.ofRows
private theorem box12269_5_gram16_run0_eq : (box12269_5_gram15_left.bind (run row12269Orientation.signs 7 0x6130608286526032b685b2856582)) = box12269_5_gram16_run0 := by decide +kernel

private theorem box12269_5_gram16_run : box12269_5_gram15_left.bind (run row12269Orientation.signs 7 0x6130608286526032b685b2856582) = box12269_5_gram16_run0 :=
  box12269_5_gram16_run0_eq

private def box12269_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram16_run0 0 0 2 3 (55495907601792) false).map Grid.toRows)
private def box12269_5_gram16_left : Option (Grid 12) := box12269_5_gram16_leftRows.map Grid.ofRows
private theorem box12269_5_gram16_left_eq : splitChild? row12269Orientation.signs box12269_5_gram16_run0 0 0 2 3 (55495907601792) false = box12269_5_gram16_left := by decide +kernel

private def box12269_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram16_run0 0 0 2 3 (55495907601792) true).map Grid.toRows)
private def box12269_5_gram16_right : Option (Grid 12) := box12269_5_gram16_rightRows.map Grid.ofRows
private theorem box12269_5_gram16_right_eq : splitChild? row12269Orientation.signs box12269_5_gram16_run0 0 0 2 3 (55495907601792) true = box12269_5_gram16_right := by decide +kernel

private def box12269_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram16_left.bind (run row12269Orientation.signs 2 0x86326320))).map Grid.toRows)
private def box12269_5_gram17_run0 : Option (Grid 12) := box12269_5_gram17_run0Rows.map Grid.ofRows
private theorem box12269_5_gram17_run0_eq : (box12269_5_gram16_left.bind (run row12269Orientation.signs 2 0x86326320)) = box12269_5_gram17_run0 := by decide +kernel

private theorem box12269_5_gram17_run : box12269_5_gram16_left.bind (run row12269Orientation.signs 2 0x86326320) = box12269_5_gram17_run0 :=
  box12269_5_gram17_run0_eq

def box12269_5_gram17 : Tree 12 := .close 2 0x86326320
private theorem box12269_5_gram17_checked : box12269_5_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box12269_5_gram17_run (by decide +kernel)

private def box12269_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram16_right.bind (run row12269Orientation.signs 32 0x806484b3b463b382638260828632648140818431432143baa3b64296b386a3769276b6839283826372638163806386b2638261828652b632653297818721421064b993b853b8b38692b36183b653b382653281322130))).map Grid.toRows)
private def box12269_5_gram18_run0 : Option (Grid 12) := box12269_5_gram18_run0Rows.map Grid.ofRows
private theorem box12269_5_gram18_run0_eq : (box12269_5_gram16_right.bind (run row12269Orientation.signs 32 0x806484b3b463b382638260828632648140818431432143baa3b64296b386a3769276b6839283826372638163806386b2638261828652b632653297818721421064b993b853b8b38692b36183b653b382653281322130)) = box12269_5_gram18_run0 := by decide +kernel

private def box12269_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram18_run0.bind (run row12269Orientation.signs 11 0x806484b3b463b3826382608286326481408184314321))).map Grid.toRows)
private def box12269_5_gram18_run32 : Option (Grid 12) := box12269_5_gram18_run32Rows.map Grid.ofRows
private theorem box12269_5_gram18_run32_eq : (box12269_5_gram18_run0.bind (run row12269Orientation.signs 11 0x806484b3b463b3826382608286326481408184314321)) = box12269_5_gram18_run32 := by decide +kernel

private theorem box12269_5_gram18_run : box12269_5_gram16_right.bind (run row12269Orientation.signs 43 0x806484b3b463b382638260828632648140818431432143baa3b64296b386a3769276b6839283826372638163806386b2638261828652b632653297818721421064b993b853b8b38692b36183b653b382653281322130) = box12269_5_gram18_run32 :=
  run_from_eq row12269Orientation.signs 32 11 0x806484b3b463b382638260828632648140818431432143baa3b64296b386a3769276b6839283826372638163806386b2638261828652b632653297818721421064b993b853b8b38692b36183b653b382653281322130 box12269_5_gram18_run0_eq (box12269_5_gram18_run32_eq)

def box12269_5_gram18 : Tree 12 := .close 43 0x806484b3b463b382638260828632648140818431432143baa3b64296b386a3769276b6839283826372638163806386b2638261828652b632653297818721421064b993b853b8b38692b36183b653b382653281322130
private theorem box12269_5_gram18_checked : box12269_5_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram18_run (by decide +kernel)

def box12269_5_gram16 : Tree 12 := .split 7 0x6130608286526032b685b2856582 2 3 (55495907601792) box12269_5_gram17 box12269_5_gram18
private theorem box12269_5_gram16_checked : box12269_5_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram16_run box12269_5_gram16_left_eq box12269_5_gram16_right_eq box12269_5_gram17_checked box12269_5_gram18_checked

private def box12269_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram15_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_5_gram19_run0 : Option (Grid 12) := box12269_5_gram19_run0Rows.map Grid.ofRows
private theorem box12269_5_gram19_run0_eq : (box12269_5_gram15_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_5_gram19_run0 := by decide +kernel

private theorem box12269_5_gram19_run : box12269_5_gram15_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_5_gram19_run0 :=
  box12269_5_gram19_run0_eq

def box12269_5_gram19 : Tree 12 := .close 2 0x86528632
private theorem box12269_5_gram19_checked : box12269_5_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram19_run (by decide +kernel)

def box12269_5_gram15 : Tree 12 := .split 1 0x6532 2 8 (-52030592299974) box12269_5_gram16 box12269_5_gram19
private theorem box12269_5_gram15_checked : box12269_5_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram15_run box12269_5_gram15_left_eq box12269_5_gram15_right_eq box12269_5_gram16_checked box12269_5_gram19_checked

private def box12269_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram14_right.bind (run row12269Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12269_5_gram20_run0 : Option (Grid 12) := box12269_5_gram20_run0Rows.map Grid.ofRows
private theorem box12269_5_gram20_run0_eq : (box12269_5_gram14_right.bind (run row12269Orientation.signs 3 0x613072636032)) = box12269_5_gram20_run0 := by decide +kernel

private theorem box12269_5_gram20_run : box12269_5_gram14_right.bind (run row12269Orientation.signs 3 0x613072636032) = box12269_5_gram20_run0 :=
  box12269_5_gram20_run0_eq

private def box12269_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram20_run0 0 0 2 8 (-52030592299974) false).map Grid.toRows)
private def box12269_5_gram20_left : Option (Grid 12) := box12269_5_gram20_leftRows.map Grid.ofRows
private theorem box12269_5_gram20_left_eq : splitChild? row12269Orientation.signs box12269_5_gram20_run0 0 0 2 8 (-52030592299974) false = box12269_5_gram20_left := by decide +kernel

private def box12269_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram20_run0 0 0 2 8 (-52030592299974) true).map Grid.toRows)
private def box12269_5_gram20_right : Option (Grid 12) := box12269_5_gram20_rightRows.map Grid.ofRows
private theorem box12269_5_gram20_right_eq : splitChild? row12269Orientation.signs box12269_5_gram20_run0 0 0 2 8 (-52030592299974) true = box12269_5_gram20_right := by decide +kernel

private def box12269_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram20_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_5_gram21_run0 : Option (Grid 12) := box12269_5_gram21_run0Rows.map Grid.ofRows
private theorem box12269_5_gram21_run0_eq : (box12269_5_gram20_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_5_gram21_run0 := by decide +kernel

private theorem box12269_5_gram21_run : box12269_5_gram20_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_5_gram21_run0 :=
  box12269_5_gram21_run0_eq

private def box12269_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram21_run0 0 0 2 3 (52030591984982) false).map Grid.toRows)
private def box12269_5_gram21_left : Option (Grid 12) := box12269_5_gram21_leftRows.map Grid.ofRows
private theorem box12269_5_gram21_left_eq : splitChild? row12269Orientation.signs box12269_5_gram21_run0 0 0 2 3 (52030591984982) false = box12269_5_gram21_left := by decide +kernel

private def box12269_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram21_run0 0 0 2 3 (52030591984982) true).map Grid.toRows)
private def box12269_5_gram21_right : Option (Grid 12) := box12269_5_gram21_rightRows.map Grid.ofRows
private theorem box12269_5_gram21_right_eq : splitChild? row12269Orientation.signs box12269_5_gram21_run0 0 0 2 3 (52030591984982) true = box12269_5_gram21_right := by decide +kernel

private def box12269_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram21_left.bind (run row12269Orientation.signs 5 0x829692b3b38293628632))).map Grid.toRows)
private def box12269_5_gram22_run0 : Option (Grid 12) := box12269_5_gram22_run0Rows.map Grid.ofRows
private theorem box12269_5_gram22_run0_eq : (box12269_5_gram21_left.bind (run row12269Orientation.signs 5 0x829692b3b38293628632)) = box12269_5_gram22_run0 := by decide +kernel

private theorem box12269_5_gram22_run : box12269_5_gram21_left.bind (run row12269Orientation.signs 5 0x829692b3b38293628632) = box12269_5_gram22_run0 :=
  box12269_5_gram22_run0_eq

def box12269_5_gram22 : Tree 12 := .close 5 0x829692b3b38293628632
private theorem box12269_5_gram22_checked : box12269_5_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box12269_5_gram22_run (by decide +kernel)

private def box12269_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram21_right.bind (run row12269Orientation.signs 8 0x86216183816361828632813261322130))).map Grid.toRows)
private def box12269_5_gram23_run0 : Option (Grid 12) := box12269_5_gram23_run0Rows.map Grid.ofRows
private theorem box12269_5_gram23_run0_eq : (box12269_5_gram21_right.bind (run row12269Orientation.signs 8 0x86216183816361828632813261322130)) = box12269_5_gram23_run0 := by decide +kernel

private theorem box12269_5_gram23_run : box12269_5_gram21_right.bind (run row12269Orientation.signs 8 0x86216183816361828632813261322130) = box12269_5_gram23_run0 :=
  box12269_5_gram23_run0_eq

def box12269_5_gram23 : Tree 12 := .close 8 0x86216183816361828632813261322130
private theorem box12269_5_gram23_checked : box12269_5_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram23_run (by decide +kernel)

def box12269_5_gram21 : Tree 12 := .split 1 0xb285 2 3 (52030591984982) box12269_5_gram22 box12269_5_gram23
private theorem box12269_5_gram21_checked : box12269_5_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram21_run box12269_5_gram21_left_eq box12269_5_gram21_right_eq box12269_5_gram22_checked box12269_5_gram23_checked

private def box12269_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram20_right.bind (run row12269Orientation.signs 10 0x3210326521838172536287326532658287628620))).map Grid.toRows)
private def box12269_5_gram24_run0 : Option (Grid 12) := box12269_5_gram24_run0Rows.map Grid.ofRows
private theorem box12269_5_gram24_run0_eq : (box12269_5_gram20_right.bind (run row12269Orientation.signs 10 0x3210326521838172536287326532658287628620)) = box12269_5_gram24_run0 := by decide +kernel

private theorem box12269_5_gram24_run : box12269_5_gram20_right.bind (run row12269Orientation.signs 10 0x3210326521838172536287326532658287628620) = box12269_5_gram24_run0 :=
  box12269_5_gram24_run0_eq

def box12269_5_gram24 : Tree 12 := .close 10 0x3210326521838172536287326532658287628620
private theorem box12269_5_gram24_checked : box12269_5_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram24_run (by decide +kernel)

def box12269_5_gram20 : Tree 12 := .split 3 0x613072636032 2 8 (-52030592299974) box12269_5_gram21 box12269_5_gram24
private theorem box12269_5_gram20_checked : box12269_5_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box12269_5_gram20_run box12269_5_gram20_left_eq box12269_5_gram20_right_eq box12269_5_gram21_checked box12269_5_gram24_checked

def box12269_5_gram14 : Tree 12 := .split 1 0x2130 3 6 (65738790323292) box12269_5_gram15 box12269_5_gram20
private theorem box12269_5_gram14_checked : box12269_5_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram14_run box12269_5_gram14_left_eq box12269_5_gram14_right_eq box12269_5_gram15_checked box12269_5_gram20_checked

private def box12269_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram13_right.bind (run row12269Orientation.signs 15 0x81323210b183213032108132613260322130321061302130321060322130))).map Grid.toRows)
private def box12269_5_gram25_run0 : Option (Grid 12) := box12269_5_gram25_run0Rows.map Grid.ofRows
private theorem box12269_5_gram25_run0_eq : (box12269_5_gram13_right.bind (run row12269Orientation.signs 15 0x81323210b183213032108132613260322130321061302130321060322130)) = box12269_5_gram25_run0 := by decide +kernel

private theorem box12269_5_gram25_run : box12269_5_gram13_right.bind (run row12269Orientation.signs 15 0x81323210b183213032108132613260322130321061302130321060322130) = box12269_5_gram25_run0 :=
  box12269_5_gram25_run0_eq

private def box12269_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram25_run0 0 0 3 6 (65738790323292) false).map Grid.toRows)
private def box12269_5_gram25_left : Option (Grid 12) := box12269_5_gram25_leftRows.map Grid.ofRows
private theorem box12269_5_gram25_left_eq : splitChild? row12269Orientation.signs box12269_5_gram25_run0 0 0 3 6 (65738790323292) false = box12269_5_gram25_left := by decide +kernel

private def box12269_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram25_run0 0 0 3 6 (65738790323292) true).map Grid.toRows)
private def box12269_5_gram25_right : Option (Grid 12) := box12269_5_gram25_rightRows.map Grid.ofRows
private theorem box12269_5_gram25_right_eq : splitChild? row12269Orientation.signs box12269_5_gram25_run0 0 0 3 6 (65738790323292) true = box12269_5_gram25_right := by decide +kernel

private def box12269_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram25_left.bind (run row12269Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12269_5_gram26_run0 : Option (Grid 12) := box12269_5_gram26_run0Rows.map Grid.ofRows
private theorem box12269_5_gram26_run0_eq : (box12269_5_gram25_left.bind (run row12269Orientation.signs 1 0x6532)) = box12269_5_gram26_run0 := by decide +kernel

private theorem box12269_5_gram26_run : box12269_5_gram25_left.bind (run row12269Orientation.signs 1 0x6532) = box12269_5_gram26_run0 :=
  box12269_5_gram26_run0_eq

private def box12269_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram26_run0 0 0 2 8 (-52030592299974) false).map Grid.toRows)
private def box12269_5_gram26_left : Option (Grid 12) := box12269_5_gram26_leftRows.map Grid.ofRows
private theorem box12269_5_gram26_left_eq : splitChild? row12269Orientation.signs box12269_5_gram26_run0 0 0 2 8 (-52030592299974) false = box12269_5_gram26_left := by decide +kernel

private def box12269_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram26_run0 0 0 2 8 (-52030592299974) true).map Grid.toRows)
private def box12269_5_gram26_right : Option (Grid 12) := box12269_5_gram26_rightRows.map Grid.ofRows
private theorem box12269_5_gram26_right_eq : splitChild? row12269Orientation.signs box12269_5_gram26_run0 0 0 2 8 (-52030592299974) true = box12269_5_gram26_right := by decide +kernel

private def box12269_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram26_left.bind (run row12269Orientation.signs 32 0x658386b263b25362653265b853b8b6a7a6b3b762b362a3b7b6a7b762b6a7b762a671b6a77263638261828632a6718621619491b26182b732b13264b9b38686b2b632b382b321b685b285b1828132))).map Grid.toRows)
private def box12269_5_gram27_run0 : Option (Grid 12) := box12269_5_gram27_run0Rows.map Grid.ofRows
private theorem box12269_5_gram27_run0_eq : (box12269_5_gram26_left.bind (run row12269Orientation.signs 32 0x658386b263b25362653265b853b8b6a7a6b3b762b362a3b7b6a7b762b6a7b762a671b6a77263638261828632a6718621619491b26182b732b13264b9b38686b2b632b382b321b685b285b1828132)) = box12269_5_gram27_run0 := by decide +kernel

private def box12269_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram27_run0.bind (run row12269Orientation.signs 7 0x658386b263b25362653265b853b8))).map Grid.toRows)
private def box12269_5_gram27_run32 : Option (Grid 12) := box12269_5_gram27_run32Rows.map Grid.ofRows
private theorem box12269_5_gram27_run32_eq : (box12269_5_gram27_run0.bind (run row12269Orientation.signs 7 0x658386b263b25362653265b853b8)) = box12269_5_gram27_run32 := by decide +kernel

private theorem box12269_5_gram27_run : box12269_5_gram26_left.bind (run row12269Orientation.signs 39 0x658386b263b25362653265b853b8b6a7a6b3b762b362a3b7b6a7b762b6a7b762a671b6a77263638261828632a6718621619491b26182b732b13264b9b38686b2b632b382b321b685b285b1828132) = box12269_5_gram27_run32 :=
  run_from_eq row12269Orientation.signs 32 7 0x658386b263b25362653265b853b8b6a7a6b3b762b362a3b7b6a7b762b6a7b762a671b6a77263638261828632a6718621619491b26182b732b13264b9b38686b2b632b382b321b685b285b1828132 box12269_5_gram27_run0_eq (box12269_5_gram27_run32_eq)

def box12269_5_gram27 : Tree 12 := .close 39 0x658386b263b25362653265b853b8b6a7a6b3b762b362a3b7b6a7b762b6a7b762a671b6a77263638261828632a6718621619491b26182b732b13264b9b38686b2b632b382b321b685b285b1828132
private theorem box12269_5_gram27_checked : box12269_5_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box12269_5_gram27_run (by decide +kernel)

private def box12269_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram26_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_5_gram28_run0 : Option (Grid 12) := box12269_5_gram28_run0Rows.map Grid.ofRows
private theorem box12269_5_gram28_run0_eq : (box12269_5_gram26_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_5_gram28_run0 := by decide +kernel

private theorem box12269_5_gram28_run : box12269_5_gram26_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_5_gram28_run0 :=
  box12269_5_gram28_run0_eq

def box12269_5_gram28 : Tree 12 := .close 2 0x86528632
private theorem box12269_5_gram28_checked : box12269_5_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram28_run (by decide +kernel)

def box12269_5_gram26 : Tree 12 := .split 1 0x6532 2 8 (-52030592299974) box12269_5_gram27 box12269_5_gram28
private theorem box12269_5_gram26_checked : box12269_5_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram26_run box12269_5_gram26_left_eq box12269_5_gram26_right_eq box12269_5_gram27_checked box12269_5_gram28_checked

private def box12269_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram25_right.bind (run row12269Orientation.signs 8 0x86216183618281628632613286316130))).map Grid.toRows)
private def box12269_5_gram29_run0 : Option (Grid 12) := box12269_5_gram29_run0Rows.map Grid.ofRows
private theorem box12269_5_gram29_run0_eq : (box12269_5_gram25_right.bind (run row12269Orientation.signs 8 0x86216183618281628632613286316130)) = box12269_5_gram29_run0 := by decide +kernel

private theorem box12269_5_gram29_run : box12269_5_gram25_right.bind (run row12269Orientation.signs 8 0x86216183618281628632613286316130) = box12269_5_gram29_run0 :=
  box12269_5_gram29_run0_eq

def box12269_5_gram29 : Tree 12 := .close 8 0x86216183618281628632613286316130
private theorem box12269_5_gram29_checked : box12269_5_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram29_run (by decide +kernel)

def box12269_5_gram25 : Tree 12 := .split 15 0x81323210b183213032108132613260322130321061302130321060322130 3 6 (65738790323292) box12269_5_gram26 box12269_5_gram29
private theorem box12269_5_gram25_checked : box12269_5_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box12269_5_gram25_run box12269_5_gram25_left_eq box12269_5_gram25_right_eq box12269_5_gram26_checked box12269_5_gram29_checked

def box12269_5_gram13 : Tree 12 := .split 1 0xb285 2 3 (85077629732278) box12269_5_gram14 box12269_5_gram25
private theorem box12269_5_gram13_checked : box12269_5_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_5_gram13_run box12269_5_gram13_left_eq box12269_5_gram13_right_eq box12269_5_gram14_checked box12269_5_gram25_checked

def box12269_5_gram1 : Tree 12 := .split 0 0x0 2 8 (-85077630362261) box12269_5_gram2 box12269_5_gram13
private theorem box12269_5_gram1_checked : box12269_5_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram1_run box12269_5_gram1_left_eq box12269_5_gram1_right_eq box12269_5_gram2_checked box12269_5_gram13_checked

private def box12269_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_5_gram30_run0 : Option (Grid 12) := box12269_5_gram30_run0Rows.map Grid.ofRows
private theorem box12269_5_gram30_run0_eq : (box12269_5_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_5_gram30_run0 := by decide +kernel

private theorem box12269_5_gram30_run : box12269_5_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_5_gram30_run0 :=
  box12269_5_gram30_run0_eq

private def box12269_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram30_run0 0 0 2 8 (-85077630362261) false).map Grid.toRows)
private def box12269_5_gram30_left : Option (Grid 12) := box12269_5_gram30_leftRows.map Grid.ofRows
private theorem box12269_5_gram30_left_eq : splitChild? row12269Orientation.signs box12269_5_gram30_run0 0 0 2 8 (-85077630362261) false = box12269_5_gram30_left := by decide +kernel

private def box12269_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram30_run0 0 0 2 8 (-85077630362261) true).map Grid.toRows)
private def box12269_5_gram30_right : Option (Grid 12) := box12269_5_gram30_rightRows.map Grid.ofRows
private theorem box12269_5_gram30_right_eq : splitChild? row12269Orientation.signs box12269_5_gram30_run0 0 0 2 8 (-85077630362261) true = box12269_5_gram30_right := by decide +kernel

private def box12269_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram30_left.bind (run row12269Orientation.signs 8 0x82b5b285b65282b5b285658282b5b285))).map Grid.toRows)
private def box12269_5_gram31_run0 : Option (Grid 12) := box12269_5_gram31_run0Rows.map Grid.ofRows
private theorem box12269_5_gram31_run0_eq : (box12269_5_gram30_left.bind (run row12269Orientation.signs 8 0x82b5b285b65282b5b285658282b5b285)) = box12269_5_gram31_run0 := by decide +kernel

private theorem box12269_5_gram31_run : box12269_5_gram30_left.bind (run row12269Orientation.signs 8 0x82b5b285b65282b5b285658282b5b285) = box12269_5_gram31_run0 :=
  box12269_5_gram31_run0_eq

private def box12269_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram31_run0 0 0 2 3 (80275037237660) false).map Grid.toRows)
private def box12269_5_gram31_left : Option (Grid 12) := box12269_5_gram31_leftRows.map Grid.ofRows
private theorem box12269_5_gram31_left_eq : splitChild? row12269Orientation.signs box12269_5_gram31_run0 0 0 2 3 (80275037237660) false = box12269_5_gram31_left := by decide +kernel

private def box12269_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram31_run0 0 0 2 3 (80275037237660) true).map Grid.toRows)
private def box12269_5_gram31_right : Option (Grid 12) := box12269_5_gram31_rightRows.map Grid.ofRows
private theorem box12269_5_gram31_right_eq : splitChild? row12269Orientation.signs box12269_5_gram31_run0 0 0 2 3 (80275037237660) true = box12269_5_gram31_right := by decide +kernel

private def box12269_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram31_left.bind (run row12269Orientation.signs 13 0x906393b263b2b63263b832b8b38692b3b683b682b38293628632))).map Grid.toRows)
private def box12269_5_gram32_run0 : Option (Grid 12) := box12269_5_gram32_run0Rows.map Grid.ofRows
private theorem box12269_5_gram32_run0_eq : (box12269_5_gram31_left.bind (run row12269Orientation.signs 13 0x906393b263b2b63263b832b8b38692b3b683b682b38293628632)) = box12269_5_gram32_run0 := by decide +kernel

private theorem box12269_5_gram32_run : box12269_5_gram31_left.bind (run row12269Orientation.signs 13 0x906393b263b2b63263b832b8b38692b3b683b682b38293628632) = box12269_5_gram32_run0 :=
  box12269_5_gram32_run0_eq

def box12269_5_gram32 : Tree 12 := .close 13 0x906393b263b2b63263b832b8b38692b3b683b682b38293628632
private theorem box12269_5_gram32_checked : box12269_5_gram32.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box12269_5_gram32_run (by decide +kernel)

private def box12269_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram31_right.bind (run row12269Orientation.signs 13 0x327672b1b182816286326132213061203210b183b38281322130))).map Grid.toRows)
private def box12269_5_gram33_run0 : Option (Grid 12) := box12269_5_gram33_run0Rows.map Grid.ofRows
private theorem box12269_5_gram33_run0_eq : (box12269_5_gram31_right.bind (run row12269Orientation.signs 13 0x327672b1b182816286326132213061203210b183b38281322130)) = box12269_5_gram33_run0 := by decide +kernel

private theorem box12269_5_gram33_run : box12269_5_gram31_right.bind (run row12269Orientation.signs 13 0x327672b1b182816286326132213061203210b183b38281322130) = box12269_5_gram33_run0 :=
  box12269_5_gram33_run0_eq

def box12269_5_gram33 : Tree 12 := .close 13 0x327672b1b182816286326132213061203210b183b38281322130
private theorem box12269_5_gram33_checked : box12269_5_gram33.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram33_run (by decide +kernel)

def box12269_5_gram31 : Tree 12 := .split 8 0x82b5b285b65282b5b285658282b5b285 2 3 (80275037237660) box12269_5_gram32 box12269_5_gram33
private theorem box12269_5_gram31_checked : box12269_5_gram31.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram31_run box12269_5_gram31_left_eq box12269_5_gram31_right_eq box12269_5_gram32_checked box12269_5_gram33_checked

private theorem box12269_5_gram34_run : box12269_5_gram30_right.bind (run row12269Orientation.signs 0 0x0) = box12269_5_gram30_right :=
  run_from_zero row12269Orientation.signs 0 box12269_5_gram30_right

private def box12269_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram30_right 0 0 2 3 (85077629732278) false).map Grid.toRows)
private def box12269_5_gram34_left : Option (Grid 12) := box12269_5_gram34_leftRows.map Grid.ofRows
private theorem box12269_5_gram34_left_eq : splitChild? row12269Orientation.signs box12269_5_gram30_right 0 0 2 3 (85077629732278) false = box12269_5_gram34_left := by decide +kernel

private def box12269_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram30_right 0 0 2 3 (85077629732278) true).map Grid.toRows)
private def box12269_5_gram34_right : Option (Grid 12) := box12269_5_gram34_rightRows.map Grid.ofRows
private theorem box12269_5_gram34_right_eq : splitChild? row12269Orientation.signs box12269_5_gram30_right 0 0 2 3 (85077629732278) true = box12269_5_gram34_right := by decide +kernel

private def box12269_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram34_left.bind (run row12269Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12269_5_gram35_run0 : Option (Grid 12) := box12269_5_gram35_run0Rows.map Grid.ofRows
private theorem box12269_5_gram35_run0_eq : (box12269_5_gram34_left.bind (run row12269Orientation.signs 1 0x6032)) = box12269_5_gram35_run0 := by decide +kernel

private theorem box12269_5_gram35_run : box12269_5_gram34_left.bind (run row12269Orientation.signs 1 0x6032) = box12269_5_gram35_run0 :=
  box12269_5_gram35_run0_eq

private def box12269_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram35_run0 0 0 3 6 (159249262494504) false).map Grid.toRows)
private def box12269_5_gram35_left : Option (Grid 12) := box12269_5_gram35_leftRows.map Grid.ofRows
private theorem box12269_5_gram35_left_eq : splitChild? row12269Orientation.signs box12269_5_gram35_run0 0 0 3 6 (159249262494504) false = box12269_5_gram35_left := by decide +kernel

private def box12269_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram35_run0 0 0 3 6 (159249262494504) true).map Grid.toRows)
private def box12269_5_gram35_right : Option (Grid 12) := box12269_5_gram35_rightRows.map Grid.ofRows
private theorem box12269_5_gram35_right_eq : splitChild? row12269Orientation.signs box12269_5_gram35_run0 0 0 3 6 (159249262494504) true = box12269_5_gram35_right := by decide +kernel

private def box12269_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram35_left.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_5_gram36_run0 : Option (Grid 12) := box12269_5_gram36_run0Rows.map Grid.ofRows
private theorem box12269_5_gram36_run0_eq : (box12269_5_gram35_left.bind (run row12269Orientation.signs 1 0x6130)) = box12269_5_gram36_run0 := by decide +kernel

private theorem box12269_5_gram36_run : box12269_5_gram35_left.bind (run row12269Orientation.signs 1 0x6130) = box12269_5_gram36_run0 :=
  box12269_5_gram36_run0_eq

private def box12269_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram36_run0 0 0 2 8 (-52030592299974) false).map Grid.toRows)
private def box12269_5_gram36_left : Option (Grid 12) := box12269_5_gram36_leftRows.map Grid.ofRows
private theorem box12269_5_gram36_left_eq : splitChild? row12269Orientation.signs box12269_5_gram36_run0 0 0 2 8 (-52030592299974) false = box12269_5_gram36_left := by decide +kernel

private def box12269_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram36_run0 0 0 2 8 (-52030592299974) true).map Grid.toRows)
private def box12269_5_gram36_right : Option (Grid 12) := box12269_5_gram36_rightRows.map Grid.ofRows
private theorem box12269_5_gram36_right_eq : splitChild? row12269Orientation.signs box12269_5_gram36_run0 0 0 2 8 (-52030592299974) true = box12269_5_gram36_right := by decide +kernel

private def box12269_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram36_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_5_gram37_run0 : Option (Grid 12) := box12269_5_gram37_run0Rows.map Grid.ofRows
private theorem box12269_5_gram37_run0_eq : (box12269_5_gram36_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_5_gram37_run0 := by decide +kernel

private theorem box12269_5_gram37_run : box12269_5_gram36_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_5_gram37_run0 :=
  box12269_5_gram37_run0_eq

private def box12269_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram37_run0 0 0 2 3 (52030591984982) false).map Grid.toRows)
private def box12269_5_gram37_left : Option (Grid 12) := box12269_5_gram37_leftRows.map Grid.ofRows
private theorem box12269_5_gram37_left_eq : splitChild? row12269Orientation.signs box12269_5_gram37_run0 0 0 2 3 (52030591984982) false = box12269_5_gram37_left := by decide +kernel

private def box12269_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_5_gram37_run0 0 0 2 3 (52030591984982) true).map Grid.toRows)
private def box12269_5_gram37_right : Option (Grid 12) := box12269_5_gram37_rightRows.map Grid.ofRows
private theorem box12269_5_gram37_right_eq : splitChild? row12269Orientation.signs box12269_5_gram37_run0 0 0 2 3 (52030591984982) true = box12269_5_gram37_right := by decide +kernel

private def box12269_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram37_left.bind (run row12269Orientation.signs 3 0x906393b2b382))).map Grid.toRows)
private def box12269_5_gram38_run0 : Option (Grid 12) := box12269_5_gram38_run0Rows.map Grid.ofRows
private theorem box12269_5_gram38_run0_eq : (box12269_5_gram37_left.bind (run row12269Orientation.signs 3 0x906393b2b382)) = box12269_5_gram38_run0 := by decide +kernel

private theorem box12269_5_gram38_run : box12269_5_gram37_left.bind (run row12269Orientation.signs 3 0x906393b2b382) = box12269_5_gram38_run0 :=
  box12269_5_gram38_run0_eq

def box12269_5_gram38 : Tree 12 := .close 3 0x906393b2b382
private theorem box12269_5_gram38_checked : box12269_5_gram38.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box12269_5_gram38_run (by decide +kernel)

private def box12269_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram37_right.bind (run row12269Orientation.signs 5 0x81628632813261322130))).map Grid.toRows)
private def box12269_5_gram39_run0 : Option (Grid 12) := box12269_5_gram39_run0Rows.map Grid.ofRows
private theorem box12269_5_gram39_run0_eq : (box12269_5_gram37_right.bind (run row12269Orientation.signs 5 0x81628632813261322130)) = box12269_5_gram39_run0 := by decide +kernel

private theorem box12269_5_gram39_run : box12269_5_gram37_right.bind (run row12269Orientation.signs 5 0x81628632813261322130) = box12269_5_gram39_run0 :=
  box12269_5_gram39_run0_eq

def box12269_5_gram39 : Tree 12 := .close 5 0x81628632813261322130
private theorem box12269_5_gram39_checked : box12269_5_gram39.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram39_run (by decide +kernel)

def box12269_5_gram37 : Tree 12 := .split 1 0xb285 2 3 (52030591984982) box12269_5_gram38 box12269_5_gram39
private theorem box12269_5_gram37_checked : box12269_5_gram37.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram37_run box12269_5_gram37_left_eq box12269_5_gram37_right_eq box12269_5_gram38_checked box12269_5_gram39_checked

private def box12269_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram36_right.bind (run row12269Orientation.signs 2 0x80638620))).map Grid.toRows)
private def box12269_5_gram40_run0 : Option (Grid 12) := box12269_5_gram40_run0Rows.map Grid.ofRows
private theorem box12269_5_gram40_run0_eq : (box12269_5_gram36_right.bind (run row12269Orientation.signs 2 0x80638620)) = box12269_5_gram40_run0 := by decide +kernel

private theorem box12269_5_gram40_run : box12269_5_gram36_right.bind (run row12269Orientation.signs 2 0x80638620) = box12269_5_gram40_run0 :=
  box12269_5_gram40_run0_eq

def box12269_5_gram40 : Tree 12 := .close 2 0x80638620
private theorem box12269_5_gram40_checked : box12269_5_gram40.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram40_run (by decide +kernel)

def box12269_5_gram36 : Tree 12 := .split 1 0x6130 2 8 (-52030592299974) box12269_5_gram37 box12269_5_gram40
private theorem box12269_5_gram36_checked : box12269_5_gram36.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram36_run box12269_5_gram36_left_eq box12269_5_gram36_right_eq box12269_5_gram37_checked box12269_5_gram40_checked

private def box12269_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram35_right.bind (run row12269Orientation.signs 6 0x863086206082806286326032))).map Grid.toRows)
private def box12269_5_gram41_run0 : Option (Grid 12) := box12269_5_gram41_run0Rows.map Grid.ofRows
private theorem box12269_5_gram41_run0_eq : (box12269_5_gram35_right.bind (run row12269Orientation.signs 6 0x863086206082806286326032)) = box12269_5_gram41_run0 := by decide +kernel

private theorem box12269_5_gram41_run : box12269_5_gram35_right.bind (run row12269Orientation.signs 6 0x863086206082806286326032) = box12269_5_gram41_run0 :=
  box12269_5_gram41_run0_eq

def box12269_5_gram41 : Tree 12 := .close 6 0x863086206082806286326032
private theorem box12269_5_gram41_checked : box12269_5_gram41.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram41_run (by decide +kernel)

def box12269_5_gram35 : Tree 12 := .split 1 0x6032 3 6 (159249262494504) box12269_5_gram36 box12269_5_gram41
private theorem box12269_5_gram35_checked : box12269_5_gram35.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box12269_5_gram35_run box12269_5_gram35_left_eq box12269_5_gram35_right_eq box12269_5_gram36_checked box12269_5_gram41_checked

private def box12269_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_5_gram34_right.bind (run row12269Orientation.signs 14 0x82618231862161838162863281326132213061203210213032102130))).map Grid.toRows)
private def box12269_5_gram42_run0 : Option (Grid 12) := box12269_5_gram42_run0Rows.map Grid.ofRows
private theorem box12269_5_gram42_run0_eq : (box12269_5_gram34_right.bind (run row12269Orientation.signs 14 0x82618231862161838162863281326132213061203210213032102130)) = box12269_5_gram42_run0 := by decide +kernel

private theorem box12269_5_gram42_run : box12269_5_gram34_right.bind (run row12269Orientation.signs 14 0x82618231862161838162863281326132213061203210213032102130) = box12269_5_gram42_run0 :=
  box12269_5_gram42_run0_eq

def box12269_5_gram42 : Tree 12 := .close 14 0x82618231862161838162863281326132213061203210213032102130
private theorem box12269_5_gram42_checked : box12269_5_gram42.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box12269_5_gram42_run (by decide +kernel)

def box12269_5_gram34 : Tree 12 := .split 0 0x0 2 3 (85077629732278) box12269_5_gram35 box12269_5_gram42
private theorem box12269_5_gram34_checked : box12269_5_gram34.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box12269_5_gram34_run box12269_5_gram34_left_eq box12269_5_gram34_right_eq box12269_5_gram35_checked box12269_5_gram42_checked

def box12269_5_gram30 : Tree 12 := .split 1 0x8673 2 8 (-85077630362261) box12269_5_gram31 box12269_5_gram34
private theorem box12269_5_gram30_checked : box12269_5_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_5_gram30_run box12269_5_gram30_left_eq box12269_5_gram30_right_eq box12269_5_gram31_checked box12269_5_gram34_checked

def box12269_5_gram0 : Tree 12 := .split 2 0x32104031 3 6 (112494026408898) box12269_5_gram1 box12269_5_gram30
private theorem box12269_5_gram0_checked : box12269_5_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_5_start = true :=
  Tree.checkToFrom_split_eq box12269_5_gram0_run box12269_5_gram0_left_eq box12269_5_gram0_right_eq box12269_5_gram1_checked box12269_5_gram30_checked

def box12269_5 : CoherenceTree 12 := .box box12269_5_gram0

theorem box12269_5_checked : box12269_5.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12269_5_gram0)
    box12269_5_start_eq box12269_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
