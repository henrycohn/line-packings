module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12269_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12269_1_start : Option (Grid 12) := box12269_1_startRows.map Grid.ofRows
private theorem box12269_1_start_eq : (some (angleStart row12269Pattern row12269Cuts (204157319045446, 204526754952379))) = box12269_1_start := by decide +kernel

private theorem box12269_1_gram0_run : box12269_1_start.bind (run row12269Orientation.signs 0 0x0) = box12269_1_start :=
  run_from_zero row12269Orientation.signs 0 box12269_1_start

private def box12269_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_start 0 0 3 6 (109603744591009) false).map Grid.toRows)
private def box12269_1_gram0_left : Option (Grid 12) := box12269_1_gram0_leftRows.map Grid.ofRows
private theorem box12269_1_gram0_left_eq : splitChild? row12269Orientation.signs box12269_1_start 0 0 3 6 (109603744591009) false = box12269_1_gram0_left := by decide +kernel

private def box12269_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_start 0 0 3 6 (109603744591009) true).map Grid.toRows)
private def box12269_1_gram0_right : Option (Grid 12) := box12269_1_gram0_rightRows.map Grid.ofRows
private theorem box12269_1_gram0_right_eq : splitChild? row12269Orientation.signs box12269_1_start 0 0 3 6 (109603744591009) true = box12269_1_gram0_right := by decide +kernel

private theorem box12269_1_gram1_run : box12269_1_gram0_left.bind (run row12269Orientation.signs 0 0x0) = box12269_1_gram0_left :=
  run_from_zero row12269Orientation.signs 0 box12269_1_gram0_left

private def box12269_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram0_left 0 0 2 8 (-81845625570824) false).map Grid.toRows)
private def box12269_1_gram1_left : Option (Grid 12) := box12269_1_gram1_leftRows.map Grid.ofRows
private theorem box12269_1_gram1_left_eq : splitChild? row12269Orientation.signs box12269_1_gram0_left 0 0 2 8 (-81845625570824) false = box12269_1_gram1_left := by decide +kernel

private def box12269_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram0_left 0 0 2 8 (-81845625570824) true).map Grid.toRows)
private def box12269_1_gram1_right : Option (Grid 12) := box12269_1_gram1_rightRows.map Grid.ofRows
private theorem box12269_1_gram1_right_eq : splitChild? row12269Orientation.signs box12269_1_gram0_left 0 0 2 8 (-81845625570824) true = box12269_1_gram1_right := by decide +kernel

private def box12269_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram1_left.bind (run row12269Orientation.signs 12 0x32b882b5b285b65282b5b28582b5b28582b5b28582b5b285))).map Grid.toRows)
private def box12269_1_gram2_run0 : Option (Grid 12) := box12269_1_gram2_run0Rows.map Grid.ofRows
private theorem box12269_1_gram2_run0_eq : (box12269_1_gram1_left.bind (run row12269Orientation.signs 12 0x32b882b5b285b65282b5b28582b5b28582b5b28582b5b285)) = box12269_1_gram2_run0 := by decide +kernel

private theorem box12269_1_gram2_run : box12269_1_gram1_left.bind (run row12269Orientation.signs 12 0x32b882b5b285b65282b5b28582b5b28582b5b28582b5b285) = box12269_1_gram2_run0 :=
  box12269_1_gram2_run0_eq

private def box12269_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram2_run0 0 0 2 3 (80824486953859) false).map Grid.toRows)
private def box12269_1_gram2_left : Option (Grid 12) := box12269_1_gram2_leftRows.map Grid.ofRows
private theorem box12269_1_gram2_left_eq : splitChild? row12269Orientation.signs box12269_1_gram2_run0 0 0 2 3 (80824486953859) false = box12269_1_gram2_left := by decide +kernel

private def box12269_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram2_run0 0 0 2 3 (80824486953859) true).map Grid.toRows)
private def box12269_1_gram2_right : Option (Grid 12) := box12269_1_gram2_rightRows.map Grid.ofRows
private theorem box12269_1_gram2_right_eq : splitChild? row12269Orientation.signs box12269_1_gram2_run0 0 0 2 3 (80824486953859) true = box12269_1_gram2_right := by decide +kernel

private def box12269_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram2_left.bind (run row12269Orientation.signs 8 0x6082b12086b2b082b632b083b3822130))).map Grid.toRows)
private def box12269_1_gram3_run0 : Option (Grid 12) := box12269_1_gram3_run0Rows.map Grid.ofRows
private theorem box12269_1_gram3_run0_eq : (box12269_1_gram2_left.bind (run row12269Orientation.signs 8 0x6082b12086b2b082b632b083b3822130)) = box12269_1_gram3_run0 := by decide +kernel

private theorem box12269_1_gram3_run : box12269_1_gram2_left.bind (run row12269Orientation.signs 8 0x6082b12086b2b082b632b083b3822130) = box12269_1_gram3_run0 :=
  box12269_1_gram3_run0_eq

private def box12269_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram3_run0 0 0 3 6 (60419232000733) false).map Grid.toRows)
private def box12269_1_gram3_left : Option (Grid 12) := box12269_1_gram3_leftRows.map Grid.ofRows
private theorem box12269_1_gram3_left_eq : splitChild? row12269Orientation.signs box12269_1_gram3_run0 0 0 3 6 (60419232000733) false = box12269_1_gram3_left := by decide +kernel

private def box12269_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram3_run0 0 0 3 6 (60419232000733) true).map Grid.toRows)
private def box12269_1_gram3_right : Option (Grid 12) := box12269_1_gram3_rightRows.map Grid.ofRows
private theorem box12269_1_gram3_right_eq : splitChild? row12269Orientation.signs box12269_1_gram3_run0 0 0 3 6 (60419232000733) true = box12269_1_gram3_right := by decide +kernel

private def box12269_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram3_left.bind (run row12269Orientation.signs 27 0x63baa3b7b6a7b386b382b732b632a67161807296b3869286328681638063b3826382b632863281322130328686b281b2b632b1326130))).map Grid.toRows)
private def box12269_1_gram4_run0 : Option (Grid 12) := box12269_1_gram4_run0Rows.map Grid.ofRows
private theorem box12269_1_gram4_run0_eq : (box12269_1_gram3_left.bind (run row12269Orientation.signs 27 0x63baa3b7b6a7b386b382b732b632a67161807296b3869286328681638063b3826382b632863281322130328686b281b2b632b1326130)) = box12269_1_gram4_run0 := by decide +kernel

private theorem box12269_1_gram4_run : box12269_1_gram3_left.bind (run row12269Orientation.signs 27 0x63baa3b7b6a7b386b382b732b632a67161807296b3869286328681638063b3826382b632863281322130328686b281b2b632b1326130) = box12269_1_gram4_run0 :=
  box12269_1_gram4_run0_eq

def box12269_1_gram4 : Tree 12 := .close 27 0x63baa3b7b6a7b386b382b732b632a67161807296b3869286328681638063b3826382b632863281322130328686b281b2b632b1326130
private theorem box12269_1_gram4_checked : box12269_1_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box12269_1_gram4_run (by decide +kernel)

private def box12269_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram3_right.bind (run row12269Orientation.signs 4 0x63b2b68286323260))).map Grid.toRows)
private def box12269_1_gram5_run0 : Option (Grid 12) := box12269_1_gram5_run0Rows.map Grid.ofRows
private theorem box12269_1_gram5_run0_eq : (box12269_1_gram3_right.bind (run row12269Orientation.signs 4 0x63b2b68286323260)) = box12269_1_gram5_run0 := by decide +kernel

private theorem box12269_1_gram5_run : box12269_1_gram3_right.bind (run row12269Orientation.signs 4 0x63b2b68286323260) = box12269_1_gram5_run0 :=
  box12269_1_gram5_run0_eq

def box12269_1_gram5 : Tree 12 := .close 4 0x63b2b68286323260
private theorem box12269_1_gram5_checked : box12269_1_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box12269_1_gram5_run (by decide +kernel)

def box12269_1_gram3 : Tree 12 := .split 8 0x6082b12086b2b082b632b083b3822130 3 6 (60419232000733) box12269_1_gram4 box12269_1_gram5
private theorem box12269_1_gram3_checked : box12269_1_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_1_gram3_run box12269_1_gram3_left_eq box12269_1_gram3_right_eq box12269_1_gram4_checked box12269_1_gram5_checked

private def box12269_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram2_right.bind (run row12269Orientation.signs 32 0x61a4a194a6b363b2a1b291b261b2b182b632813292812130321064b9b6a7a276a2b572b3a65363b2b382b63265328132a5b1b7212130321053b8a3b7b6a7a19472b391b2b382b18251828132513292b1a671b72121303210726351b2b18281326132213061203210b183b382813260322130))).map Grid.toRows)
private def box12269_1_gram6_run0 : Option (Grid 12) := box12269_1_gram6_run0Rows.map Grid.ofRows
private theorem box12269_1_gram6_run0_eq : (box12269_1_gram2_right.bind (run row12269Orientation.signs 32 0x61a4a194a6b363b2a1b291b261b2b182b632813292812130321064b9b6a7a276a2b572b3a65363b2b382b63265328132a5b1b7212130321053b8a3b7b6a7a19472b391b2b382b18251828132513292b1a671b72121303210726351b2b18281326132213061203210b183b382813260322130)) = box12269_1_gram6_run0 := by decide +kernel

private def box12269_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram6_run0.bind (run row12269Orientation.signs 25 0x61a4a194a6b363b2a1b291b261b2b182b632813292812130321064b9b6a7a276a2b572b3a65363b2b382b63265328132a5b1))).map Grid.toRows)
private def box12269_1_gram6_run32 : Option (Grid 12) := box12269_1_gram6_run32Rows.map Grid.ofRows
private theorem box12269_1_gram6_run32_eq : (box12269_1_gram6_run0.bind (run row12269Orientation.signs 25 0x61a4a194a6b363b2a1b291b261b2b182b632813292812130321064b9b6a7a276a2b572b3a65363b2b382b63265328132a5b1)) = box12269_1_gram6_run32 := by decide +kernel

private theorem box12269_1_gram6_run : box12269_1_gram2_right.bind (run row12269Orientation.signs 57 0x61a4a194a6b363b2a1b291b261b2b182b632813292812130321064b9b6a7a276a2b572b3a65363b2b382b63265328132a5b1b7212130321053b8a3b7b6a7a19472b391b2b382b18251828132513292b1a671b72121303210726351b2b18281326132213061203210b183b382813260322130) = box12269_1_gram6_run32 :=
  run_from_eq row12269Orientation.signs 32 25 0x61a4a194a6b363b2a1b291b261b2b182b632813292812130321064b9b6a7a276a2b572b3a65363b2b382b63265328132a5b1b7212130321053b8a3b7b6a7a19472b391b2b382b18251828132513292b1a671b72121303210726351b2b18281326132213061203210b183b382813260322130 box12269_1_gram6_run0_eq (box12269_1_gram6_run32_eq)

def box12269_1_gram6 : Tree 12 := .close 57 0x61a4a194a6b363b2a1b291b261b2b182b632813292812130321064b9b6a7a276a2b572b3a65363b2b382b63265328132a5b1b7212130321053b8a3b7b6a7a19472b391b2b382b18251828132513292b1a671b72121303210726351b2b18281326132213061203210b183b382813260322130
private theorem box12269_1_gram6_checked : box12269_1_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box12269_1_gram6_run (by decide +kernel)

def box12269_1_gram2 : Tree 12 := .split 12 0x32b882b5b285b65282b5b28582b5b28582b5b28582b5b285 2 3 (80824486953859) box12269_1_gram3 box12269_1_gram6
private theorem box12269_1_gram2_checked : box12269_1_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_1_gram2_run box12269_1_gram2_left_eq box12269_1_gram2_right_eq box12269_1_gram3_checked box12269_1_gram6_checked

private def box12269_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram1_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_1_gram7_run0 : Option (Grid 12) := box12269_1_gram7_run0Rows.map Grid.ofRows
private theorem box12269_1_gram7_run0_eq : (box12269_1_gram1_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_1_gram7_run0 := by decide +kernel

private theorem box12269_1_gram7_run : box12269_1_gram1_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_1_gram7_run0 :=
  box12269_1_gram7_run0_eq

private def box12269_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram7_run0 0 0 2 3 (81845624984238) false).map Grid.toRows)
private def box12269_1_gram7_left : Option (Grid 12) := box12269_1_gram7_leftRows.map Grid.ofRows
private theorem box12269_1_gram7_left_eq : splitChild? row12269Orientation.signs box12269_1_gram7_run0 0 0 2 3 (81845624984238) false = box12269_1_gram7_left := by decide +kernel

private def box12269_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram7_run0 0 0 2 3 (81845624984238) true).map Grid.toRows)
private def box12269_1_gram7_right : Option (Grid 12) := box12269_1_gram7_rightRows.map Grid.ofRows
private theorem box12269_1_gram7_right_eq : splitChild? row12269Orientation.signs box12269_1_gram7_run0 0 0 2 3 (81845624984238) true = box12269_1_gram7_right := by decide +kernel

private def box12269_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram7_left.bind (run row12269Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12269_1_gram8_run0 : Option (Grid 12) := box12269_1_gram8_run0Rows.map Grid.ofRows
private theorem box12269_1_gram8_run0_eq : (box12269_1_gram7_left.bind (run row12269Orientation.signs 1 0x2130)) = box12269_1_gram8_run0 := by decide +kernel

private theorem box12269_1_gram8_run : box12269_1_gram7_left.bind (run row12269Orientation.signs 1 0x2130) = box12269_1_gram8_run0 :=
  box12269_1_gram8_run0_eq

private def box12269_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram8_run0 0 0 3 6 (62142239410324) false).map Grid.toRows)
private def box12269_1_gram8_left : Option (Grid 12) := box12269_1_gram8_leftRows.map Grid.ofRows
private theorem box12269_1_gram8_left_eq : splitChild? row12269Orientation.signs box12269_1_gram8_run0 0 0 3 6 (62142239410324) false = box12269_1_gram8_left := by decide +kernel

private def box12269_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram8_run0 0 0 3 6 (62142239410324) true).map Grid.toRows)
private def box12269_1_gram8_right : Option (Grid 12) := box12269_1_gram8_rightRows.map Grid.ofRows
private theorem box12269_1_gram8_right_eq : splitChild? row12269Orientation.signs box12269_1_gram8_run0 0 0 3 6 (62142239410324) true = box12269_1_gram8_right := by decide +kernel

private def box12269_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram8_left.bind (run row12269Orientation.signs 20 0xb3a7a3b6b386b683a673b763b65363828652653253b8b386b653b3823286b685b285826386526532))).map Grid.toRows)
private def box12269_1_gram9_run0 : Option (Grid 12) := box12269_1_gram9_run0Rows.map Grid.ofRows
private theorem box12269_1_gram9_run0_eq : (box12269_1_gram8_left.bind (run row12269Orientation.signs 20 0xb3a7a3b6b386b683a673b763b65363828652653253b8b386b653b3823286b685b285826386526532)) = box12269_1_gram9_run0 := by decide +kernel

private theorem box12269_1_gram9_run : box12269_1_gram8_left.bind (run row12269Orientation.signs 20 0xb3a7a3b6b386b683a673b763b65363828652653253b8b386b653b3823286b685b285826386526532) = box12269_1_gram9_run0 :=
  box12269_1_gram9_run0_eq

def box12269_1_gram9 : Tree 12 := .close 20 0xb3a7a3b6b386b683a673b763b65363828652653253b8b386b653b3823286b685b285826386526532
private theorem box12269_1_gram9_checked : box12269_1_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box12269_1_gram9_run (by decide +kernel)

private def box12269_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram8_right.bind (run row12269Orientation.signs 2 0x72636032))).map Grid.toRows)
private def box12269_1_gram10_run0 : Option (Grid 12) := box12269_1_gram10_run0Rows.map Grid.ofRows
private theorem box12269_1_gram10_run0_eq : (box12269_1_gram8_right.bind (run row12269Orientation.signs 2 0x72636032)) = box12269_1_gram10_run0 := by decide +kernel

private theorem box12269_1_gram10_run : box12269_1_gram8_right.bind (run row12269Orientation.signs 2 0x72636032) = box12269_1_gram10_run0 :=
  box12269_1_gram10_run0_eq

private def box12269_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram10_run0 0 0 2 8 (-48263179900232) false).map Grid.toRows)
private def box12269_1_gram10_left : Option (Grid 12) := box12269_1_gram10_leftRows.map Grid.ofRows
private theorem box12269_1_gram10_left_eq : splitChild? row12269Orientation.signs box12269_1_gram10_run0 0 0 2 8 (-48263179900232) false = box12269_1_gram10_left := by decide +kernel

private def box12269_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram10_run0 0 0 2 8 (-48263179900232) true).map Grid.toRows)
private def box12269_1_gram10_right : Option (Grid 12) := box12269_1_gram10_rightRows.map Grid.ofRows
private theorem box12269_1_gram10_right_eq : splitChild? row12269Orientation.signs box12269_1_gram10_run0 0 0 2 8 (-48263179900232) true = box12269_1_gram10_right := by decide +kernel

private def box12269_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram10_left.bind (run row12269Orientation.signs 9 0xb362b632b620b082b683b083b382b2858632))).map Grid.toRows)
private def box12269_1_gram11_run0 : Option (Grid 12) := box12269_1_gram11_run0Rows.map Grid.ofRows
private theorem box12269_1_gram11_run0_eq : (box12269_1_gram10_left.bind (run row12269Orientation.signs 9 0xb362b632b620b082b683b083b382b2858632)) = box12269_1_gram11_run0 := by decide +kernel

private theorem box12269_1_gram11_run : box12269_1_gram10_left.bind (run row12269Orientation.signs 9 0xb362b632b620b082b683b083b382b2858632) = box12269_1_gram11_run0 :=
  box12269_1_gram11_run0_eq

def box12269_1_gram11 : Tree 12 := .close 9 0xb362b632b620b082b683b083b382b2858632
private theorem box12269_1_gram11_checked : box12269_1_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box12269_1_gram11_run (by decide +kernel)

private def box12269_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram10_right.bind (run row12269Orientation.signs 8 0x83212130812032102183817287628620))).map Grid.toRows)
private def box12269_1_gram12_run0 : Option (Grid 12) := box12269_1_gram12_run0Rows.map Grid.ofRows
private theorem box12269_1_gram12_run0_eq : (box12269_1_gram10_right.bind (run row12269Orientation.signs 8 0x83212130812032102183817287628620)) = box12269_1_gram12_run0 := by decide +kernel

private theorem box12269_1_gram12_run : box12269_1_gram10_right.bind (run row12269Orientation.signs 8 0x83212130812032102183817287628620) = box12269_1_gram12_run0 :=
  box12269_1_gram12_run0_eq

def box12269_1_gram12 : Tree 12 := .close 8 0x83212130812032102183817287628620
private theorem box12269_1_gram12_checked : box12269_1_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box12269_1_gram12_run (by decide +kernel)

def box12269_1_gram10 : Tree 12 := .split 2 0x72636032 2 8 (-48263179900232) box12269_1_gram11 box12269_1_gram12
private theorem box12269_1_gram10_checked : box12269_1_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box12269_1_gram10_run box12269_1_gram10_left_eq box12269_1_gram10_right_eq box12269_1_gram11_checked box12269_1_gram12_checked

def box12269_1_gram8 : Tree 12 := .split 1 0x2130 3 6 (62142239410324) box12269_1_gram9 box12269_1_gram10
private theorem box12269_1_gram8_checked : box12269_1_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box12269_1_gram8_run box12269_1_gram8_left_eq box12269_1_gram8_right_eq box12269_1_gram9_checked box12269_1_gram10_checked

private def box12269_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram7_right.bind (run row12269Orientation.signs 15 0xb685865265328132321021303210b1838132213032102130612032102130))).map Grid.toRows)
private def box12269_1_gram13_run0 : Option (Grid 12) := box12269_1_gram13_run0Rows.map Grid.ofRows
private theorem box12269_1_gram13_run0_eq : (box12269_1_gram7_right.bind (run row12269Orientation.signs 15 0xb685865265328132321021303210b1838132213032102130612032102130)) = box12269_1_gram13_run0 := by decide +kernel

private theorem box12269_1_gram13_run : box12269_1_gram7_right.bind (run row12269Orientation.signs 15 0xb685865265328132321021303210b1838132213032102130612032102130) = box12269_1_gram13_run0 :=
  box12269_1_gram13_run0_eq

private def box12269_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram13_run0 0 0 3 6 (58909341167402) false).map Grid.toRows)
private def box12269_1_gram13_left : Option (Grid 12) := box12269_1_gram13_leftRows.map Grid.ofRows
private theorem box12269_1_gram13_left_eq : splitChild? row12269Orientation.signs box12269_1_gram13_run0 0 0 3 6 (58909341167402) false = box12269_1_gram13_left := by decide +kernel

private def box12269_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram13_run0 0 0 3 6 (58909341167402) true).map Grid.toRows)
private def box12269_1_gram13_right : Option (Grid 12) := box12269_1_gram13_rightRows.map Grid.ofRows
private theorem box12269_1_gram13_right_eq : splitChild? row12269Orientation.signs box12269_1_gram13_run0 0 0 3 6 (58909341167402) true = box12269_1_gram13_right := by decide +kernel

private def box12269_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram13_left.bind (run row12269Orientation.signs 3 0xb253b321b182))).map Grid.toRows)
private def box12269_1_gram14_run0 : Option (Grid 12) := box12269_1_gram14_run0Rows.map Grid.ofRows
private theorem box12269_1_gram14_run0_eq : (box12269_1_gram13_left.bind (run row12269Orientation.signs 3 0xb253b321b182)) = box12269_1_gram14_run0 := by decide +kernel

private theorem box12269_1_gram14_run : box12269_1_gram13_left.bind (run row12269Orientation.signs 3 0xb253b321b182) = box12269_1_gram14_run0 :=
  box12269_1_gram14_run0_eq

private def box12269_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram14_run0 0 0 2 8 (-48346075411282) false).map Grid.toRows)
private def box12269_1_gram14_left : Option (Grid 12) := box12269_1_gram14_leftRows.map Grid.ofRows
private theorem box12269_1_gram14_left_eq : splitChild? row12269Orientation.signs box12269_1_gram14_run0 0 0 2 8 (-48346075411282) false = box12269_1_gram14_left := by decide +kernel

private def box12269_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram14_run0 0 0 2 8 (-48346075411282) true).map Grid.toRows)
private def box12269_1_gram14_right : Option (Grid 12) := box12269_1_gram14_rightRows.map Grid.ofRows
private theorem box12269_1_gram14_right_eq : splitChild? row12269Orientation.signs box12269_1_gram14_run0 0 0 2 8 (-48346075411282) true = box12269_1_gram14_right := by decide +kernel

private def box12269_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram14_left.bind (run row12269Orientation.signs 16 0xb3a7a3b663b2b632b6a7b386b382b732b632a671b386b285b653b38261828132))).map Grid.toRows)
private def box12269_1_gram15_run0 : Option (Grid 12) := box12269_1_gram15_run0Rows.map Grid.ofRows
private theorem box12269_1_gram15_run0_eq : (box12269_1_gram14_left.bind (run row12269Orientation.signs 16 0xb3a7a3b663b2b632b6a7b386b382b732b632a671b386b285b653b38261828132)) = box12269_1_gram15_run0 := by decide +kernel

private theorem box12269_1_gram15_run : box12269_1_gram14_left.bind (run row12269Orientation.signs 16 0xb3a7a3b663b2b632b6a7b386b382b732b632a671b386b285b653b38261828132) = box12269_1_gram15_run0 :=
  box12269_1_gram15_run0_eq

def box12269_1_gram15 : Tree 12 := .close 16 0xb3a7a3b663b2b632b6a7b386b382b732b632a671b386b285b653b38261828132
private theorem box12269_1_gram15_checked : box12269_1_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box12269_1_gram15_run (by decide +kernel)

private def box12269_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram14_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_1_gram16_run0 : Option (Grid 12) := box12269_1_gram16_run0Rows.map Grid.ofRows
private theorem box12269_1_gram16_run0_eq : (box12269_1_gram14_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_1_gram16_run0 := by decide +kernel

private theorem box12269_1_gram16_run : box12269_1_gram14_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_1_gram16_run0 :=
  box12269_1_gram16_run0_eq

def box12269_1_gram16 : Tree 12 := .close 2 0x86528632
private theorem box12269_1_gram16_checked : box12269_1_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box12269_1_gram16_run (by decide +kernel)

def box12269_1_gram14 : Tree 12 := .split 3 0xb253b321b182 2 8 (-48346075411282) box12269_1_gram15 box12269_1_gram16
private theorem box12269_1_gram14_checked : box12269_1_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box12269_1_gram14_run box12269_1_gram14_left_eq box12269_1_gram14_right_eq box12269_1_gram15_checked box12269_1_gram16_checked

private def box12269_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram13_right.bind (run row12269Orientation.signs 5 0x81628652863265326132))).map Grid.toRows)
private def box12269_1_gram17_run0 : Option (Grid 12) := box12269_1_gram17_run0Rows.map Grid.ofRows
private theorem box12269_1_gram17_run0_eq : (box12269_1_gram13_right.bind (run row12269Orientation.signs 5 0x81628652863265326132)) = box12269_1_gram17_run0 := by decide +kernel

private theorem box12269_1_gram17_run : box12269_1_gram13_right.bind (run row12269Orientation.signs 5 0x81628652863265326132) = box12269_1_gram17_run0 :=
  box12269_1_gram17_run0_eq

def box12269_1_gram17 : Tree 12 := .close 5 0x81628652863265326132
private theorem box12269_1_gram17_checked : box12269_1_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box12269_1_gram17_run (by decide +kernel)

def box12269_1_gram13 : Tree 12 := .split 15 0xb685865265328132321021303210b1838132213032102130612032102130 3 6 (58909341167402) box12269_1_gram14 box12269_1_gram17
private theorem box12269_1_gram13_checked : box12269_1_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box12269_1_gram13_run box12269_1_gram13_left_eq box12269_1_gram13_right_eq box12269_1_gram14_checked box12269_1_gram17_checked

def box12269_1_gram7 : Tree 12 := .split 1 0xb285 2 3 (81845624984238) box12269_1_gram8 box12269_1_gram13
private theorem box12269_1_gram7_checked : box12269_1_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_1_gram7_run box12269_1_gram7_left_eq box12269_1_gram7_right_eq box12269_1_gram8_checked box12269_1_gram13_checked

def box12269_1_gram1 : Tree 12 := .split 0 0x0 2 8 (-81845625570824) box12269_1_gram2 box12269_1_gram7
private theorem box12269_1_gram1_checked : box12269_1_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_1_gram1_run box12269_1_gram1_left_eq box12269_1_gram1_right_eq box12269_1_gram2_checked box12269_1_gram7_checked

private def box12269_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_1_gram18_run0 : Option (Grid 12) := box12269_1_gram18_run0Rows.map Grid.ofRows
private theorem box12269_1_gram18_run0_eq : (box12269_1_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_1_gram18_run0 := by decide +kernel

private theorem box12269_1_gram18_run : box12269_1_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_1_gram18_run0 :=
  box12269_1_gram18_run0_eq

private def box12269_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram18_run0 0 0 2 8 (-81845625570824) false).map Grid.toRows)
private def box12269_1_gram18_left : Option (Grid 12) := box12269_1_gram18_leftRows.map Grid.ofRows
private theorem box12269_1_gram18_left_eq : splitChild? row12269Orientation.signs box12269_1_gram18_run0 0 0 2 8 (-81845625570824) false = box12269_1_gram18_left := by decide +kernel

private def box12269_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram18_run0 0 0 2 8 (-81845625570824) true).map Grid.toRows)
private def box12269_1_gram18_right : Option (Grid 12) := box12269_1_gram18_rightRows.map Grid.ofRows
private theorem box12269_1_gram18_right_eq : splitChild? row12269Orientation.signs box12269_1_gram18_run0 0 0 2 8 (-81845625570824) true = box12269_1_gram18_right := by decide +kernel

private def box12269_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram18_left.bind (run row12269Orientation.signs 9 0x82b5b285b65232b882b5b285658282b5b285))).map Grid.toRows)
private def box12269_1_gram19_run0 : Option (Grid 12) := box12269_1_gram19_run0Rows.map Grid.ofRows
private theorem box12269_1_gram19_run0_eq : (box12269_1_gram18_left.bind (run row12269Orientation.signs 9 0x82b5b285b65232b882b5b285658282b5b285)) = box12269_1_gram19_run0 := by decide +kernel

private theorem box12269_1_gram19_run : box12269_1_gram18_left.bind (run row12269Orientation.signs 9 0x82b5b285b65232b882b5b285658282b5b285) = box12269_1_gram19_run0 :=
  box12269_1_gram19_run0_eq

private def box12269_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram19_run0 0 0 2 3 (80824486953859) false).map Grid.toRows)
private def box12269_1_gram19_left : Option (Grid 12) := box12269_1_gram19_leftRows.map Grid.ofRows
private theorem box12269_1_gram19_left_eq : splitChild? row12269Orientation.signs box12269_1_gram19_run0 0 0 2 3 (80824486953859) false = box12269_1_gram19_left := by decide +kernel

private def box12269_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram19_run0 0 0 2 3 (80824486953859) true).map Grid.toRows)
private def box12269_1_gram19_right : Option (Grid 12) := box12269_1_gram19_rightRows.map Grid.ofRows
private theorem box12269_1_gram19_right_eq : splitChild? row12269Orientation.signs box12269_1_gram19_run0 0 0 2 3 (80824486953859) true = box12269_1_gram19_right := by decide +kernel

private def box12269_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram19_left.bind (run row12269Orientation.signs 13 0x906363b2b63263b83298b38692b3b68393b2b682b38293628632))).map Grid.toRows)
private def box12269_1_gram20_run0 : Option (Grid 12) := box12269_1_gram20_run0Rows.map Grid.ofRows
private theorem box12269_1_gram20_run0_eq : (box12269_1_gram19_left.bind (run row12269Orientation.signs 13 0x906363b2b63263b83298b38692b3b68393b2b682b38293628632)) = box12269_1_gram20_run0 := by decide +kernel

private theorem box12269_1_gram20_run : box12269_1_gram19_left.bind (run row12269Orientation.signs 13 0x906363b2b63263b83298b38692b3b68393b2b682b38293628632) = box12269_1_gram20_run0 :=
  box12269_1_gram20_run0_eq

def box12269_1_gram20 : Tree 12 := .close 13 0x906363b2b63263b83298b38692b3b68393b2b682b38293628632
private theorem box12269_1_gram20_checked : box12269_1_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box12269_1_gram20_run (by decide +kernel)

private def box12269_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram19_right.bind (run row12269Orientation.signs 13 0x8162865265328132613221306120321065828632213032102130))).map Grid.toRows)
private def box12269_1_gram21_run0 : Option (Grid 12) := box12269_1_gram21_run0Rows.map Grid.ofRows
private theorem box12269_1_gram21_run0_eq : (box12269_1_gram19_right.bind (run row12269Orientation.signs 13 0x8162865265328132613221306120321065828632213032102130)) = box12269_1_gram21_run0 := by decide +kernel

private theorem box12269_1_gram21_run : box12269_1_gram19_right.bind (run row12269Orientation.signs 13 0x8162865265328132613221306120321065828632213032102130) = box12269_1_gram21_run0 :=
  box12269_1_gram21_run0_eq

def box12269_1_gram21 : Tree 12 := .close 13 0x8162865265328132613221306120321065828632213032102130
private theorem box12269_1_gram21_checked : box12269_1_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box12269_1_gram21_run (by decide +kernel)

def box12269_1_gram19 : Tree 12 := .split 9 0x82b5b285b65232b882b5b285658282b5b285 2 3 (80824486953859) box12269_1_gram20 box12269_1_gram21
private theorem box12269_1_gram19_checked : box12269_1_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box12269_1_gram19_run box12269_1_gram19_left_eq box12269_1_gram19_right_eq box12269_1_gram20_checked box12269_1_gram21_checked

private def box12269_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram18_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_1_gram22_run0 : Option (Grid 12) := box12269_1_gram22_run0Rows.map Grid.ofRows
private theorem box12269_1_gram22_run0_eq : (box12269_1_gram18_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_1_gram22_run0 := by decide +kernel

private theorem box12269_1_gram22_run : box12269_1_gram18_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_1_gram22_run0 :=
  box12269_1_gram22_run0_eq

private def box12269_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram22_run0 0 0 2 3 (81845624984238) false).map Grid.toRows)
private def box12269_1_gram22_left : Option (Grid 12) := box12269_1_gram22_leftRows.map Grid.ofRows
private theorem box12269_1_gram22_left_eq : splitChild? row12269Orientation.signs box12269_1_gram22_run0 0 0 2 3 (81845624984238) false = box12269_1_gram22_left := by decide +kernel

private def box12269_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_1_gram22_run0 0 0 2 3 (81845624984238) true).map Grid.toRows)
private def box12269_1_gram22_right : Option (Grid 12) := box12269_1_gram22_rightRows.map Grid.ofRows
private theorem box12269_1_gram22_right_eq : splitChild? row12269Orientation.signs box12269_1_gram22_run0 0 0 2 3 (81845624984238) true = box12269_1_gram22_right := by decide +kernel

private def box12269_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram22_left.bind (run row12269Orientation.signs 23 0x8062605286326532827172616130213032b8658360838763b3929382638293625062862092866083862086326032))).map Grid.toRows)
private def box12269_1_gram23_run0 : Option (Grid 12) := box12269_1_gram23_run0Rows.map Grid.ofRows
private theorem box12269_1_gram23_run0_eq : (box12269_1_gram22_left.bind (run row12269Orientation.signs 23 0x8062605286326532827172616130213032b8658360838763b3929382638293625062862092866083862086326032)) = box12269_1_gram23_run0 := by decide +kernel

private theorem box12269_1_gram23_run : box12269_1_gram22_left.bind (run row12269Orientation.signs 23 0x8062605286326532827172616130213032b8658360838763b3929382638293625062862092866083862086326032) = box12269_1_gram23_run0 :=
  box12269_1_gram23_run0_eq

def box12269_1_gram23 : Tree 12 := .close 23 0x8062605286326532827172616130213032b8658360838763b3929382638293625062862092866083862086326032
private theorem box12269_1_gram23_checked : box12269_1_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box12269_1_gram23_run (by decide +kernel)

private def box12269_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_1_gram22_right.bind (run row12269Orientation.signs 16 0x8631862163212130321061838162863281326132213061203210213032102130))).map Grid.toRows)
private def box12269_1_gram24_run0 : Option (Grid 12) := box12269_1_gram24_run0Rows.map Grid.ofRows
private theorem box12269_1_gram24_run0_eq : (box12269_1_gram22_right.bind (run row12269Orientation.signs 16 0x8631862163212130321061838162863281326132213061203210213032102130)) = box12269_1_gram24_run0 := by decide +kernel

private theorem box12269_1_gram24_run : box12269_1_gram22_right.bind (run row12269Orientation.signs 16 0x8631862163212130321061838162863281326132213061203210213032102130) = box12269_1_gram24_run0 :=
  box12269_1_gram24_run0_eq

def box12269_1_gram24 : Tree 12 := .close 16 0x8631862163212130321061838162863281326132213061203210213032102130
private theorem box12269_1_gram24_checked : box12269_1_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box12269_1_gram24_run (by decide +kernel)

def box12269_1_gram22 : Tree 12 := .split 1 0xb285 2 3 (81845624984238) box12269_1_gram23 box12269_1_gram24
private theorem box12269_1_gram22_checked : box12269_1_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box12269_1_gram22_run box12269_1_gram22_left_eq box12269_1_gram22_right_eq box12269_1_gram23_checked box12269_1_gram24_checked

def box12269_1_gram18 : Tree 12 := .split 1 0x8673 2 8 (-81845625570824) box12269_1_gram19 box12269_1_gram22
private theorem box12269_1_gram18_checked : box12269_1_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_1_gram18_run box12269_1_gram18_left_eq box12269_1_gram18_right_eq box12269_1_gram19_checked box12269_1_gram22_checked

def box12269_1_gram0 : Tree 12 := .split 0 0x0 3 6 (109603744591009) box12269_1_gram1 box12269_1_gram18
private theorem box12269_1_gram0_checked : box12269_1_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_1_start = true :=
  Tree.checkToFrom_split_eq box12269_1_gram0_run box12269_1_gram0_left_eq box12269_1_gram0_right_eq box12269_1_gram1_checked box12269_1_gram18_checked

def box12269_1 : CoherenceTree 12 := .box box12269_1_gram0

theorem box12269_1_checked : box12269_1.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12269_1_gram0)
    box12269_1_start_eq box12269_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
