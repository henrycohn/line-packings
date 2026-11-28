module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box18838_3_start : Option (Grid 12) := box18838_3_startRows.map Grid.ofRows
private theorem box18838_3_start_eq : (some (angleStart row18838Pattern row18838Cuts (204896190859312, 205265626766245))) = box18838_3_start := by decide +kernel

private def box18838_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_start.bind (run row18838Orientation.signs 17 0x21532130321021536152653221303210215321303210b6a8a3862153753132602130))).map Grid.toRows)
private def box18838_3_gram0_run0 : Option (Grid 12) := box18838_3_gram0_run0Rows.map Grid.ofRows
private theorem box18838_3_gram0_run0_eq : (box18838_3_start.bind (run row18838Orientation.signs 17 0x21532130321021536152653221303210215321303210b6a8a3862153753132602130)) = box18838_3_gram0_run0 := by decide +kernel

private theorem box18838_3_gram0_run : box18838_3_start.bind (run row18838Orientation.signs 17 0x21532130321021536152653221303210215321303210b6a8a3862153753132602130) = box18838_3_gram0_run0 :=
  box18838_3_gram0_run0_eq

private def box18838_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_3_gram0_run0 0 0 8 9 (111046945961443) false).map Grid.toRows)
private def box18838_3_gram0_left : Option (Grid 12) := box18838_3_gram0_leftRows.map Grid.ofRows
private theorem box18838_3_gram0_left_eq : splitChild? row18838Orientation.signs box18838_3_gram0_run0 0 0 8 9 (111046945961443) false = box18838_3_gram0_left := by decide +kernel

private def box18838_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_3_gram0_run0 0 0 8 9 (111046945961443) true).map Grid.toRows)
private def box18838_3_gram0_right : Option (Grid 12) := box18838_3_gram0_rightRows.map Grid.ofRows
private theorem box18838_3_gram0_right_eq : splitChild? row18838Orientation.signs box18838_3_gram0_run0 0 0 8 9 (111046945961443) true = box18838_3_gram0_right := by decide +kernel

private def box18838_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram0_left.bind (run row18838Orientation.signs 18 0xa3656532613221303210b563215321303210765321532130321064982153653221303210))).map Grid.toRows)
private def box18838_3_gram1_run0 : Option (Grid 12) := box18838_3_gram1_run0Rows.map Grid.ofRows
private theorem box18838_3_gram1_run0_eq : (box18838_3_gram0_left.bind (run row18838Orientation.signs 18 0xa3656532613221303210b563215321303210765321532130321064982153653221303210)) = box18838_3_gram1_run0 := by decide +kernel

private theorem box18838_3_gram1_run : box18838_3_gram0_left.bind (run row18838Orientation.signs 18 0xa3656532613221303210b563215321303210765321532130321064982153653221303210) = box18838_3_gram1_run0 :=
  box18838_3_gram1_run0_eq

private def box18838_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_3_gram1_run0 0 0 7 8 (113378073571005) false).map Grid.toRows)
private def box18838_3_gram1_left : Option (Grid 12) := box18838_3_gram1_leftRows.map Grid.ofRows
private theorem box18838_3_gram1_left_eq : splitChild? row18838Orientation.signs box18838_3_gram1_run0 0 0 7 8 (113378073571005) false = box18838_3_gram1_left := by decide +kernel

private def box18838_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_3_gram1_run0 0 0 7 8 (113378073571005) true).map Grid.toRows)
private def box18838_3_gram1_right : Option (Grid 12) := box18838_3_gram1_rightRows.map Grid.ofRows
private theorem box18838_3_gram1_right_eq : splitChild? row18838Orientation.signs box18838_3_gram1_run0 0 0 7 8 (113378073571005) true = box18838_3_gram1_right := by decide +kernel

private def box18838_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram1_left.bind (run row18838Orientation.signs 2 0xb3878173))).map Grid.toRows)
private def box18838_3_gram2_run0 : Option (Grid 12) := box18838_3_gram2_run0Rows.map Grid.ofRows
private theorem box18838_3_gram2_run0_eq : (box18838_3_gram1_left.bind (run row18838Orientation.signs 2 0xb3878173)) = box18838_3_gram2_run0 := by decide +kernel

private theorem box18838_3_gram2_run : box18838_3_gram1_left.bind (run row18838Orientation.signs 2 0xb3878173) = box18838_3_gram2_run0 :=
  box18838_3_gram2_run0_eq

private def box18838_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_3_gram2_run0 0 0 8 9 (63937605559042) false).map Grid.toRows)
private def box18838_3_gram2_left : Option (Grid 12) := box18838_3_gram2_leftRows.map Grid.ofRows
private theorem box18838_3_gram2_left_eq : splitChild? row18838Orientation.signs box18838_3_gram2_run0 0 0 8 9 (63937605559042) false = box18838_3_gram2_left := by decide +kernel

private def box18838_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_3_gram2_run0 0 0 8 9 (63937605559042) true).map Grid.toRows)
private def box18838_3_gram2_right : Option (Grid 12) := box18838_3_gram2_rightRows.map Grid.ofRows
private theorem box18838_3_gram2_right_eq : splitChild? row18838Orientation.signs box18838_3_gram2_run0 0 0 8 9 (63937605559042) true = box18838_3_gram2_right := by decide +kernel

private def box18838_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram2_left.bind (run row18838Orientation.signs 28 0xa673a653769163212130321071a9a3b7a365a16561849164216365326132a761213032106498a16591846184986421636498618498646498))).map Grid.toRows)
private def box18838_3_gram3_run0 : Option (Grid 12) := box18838_3_gram3_run0Rows.map Grid.ofRows
private theorem box18838_3_gram3_run0_eq : (box18838_3_gram2_left.bind (run row18838Orientation.signs 28 0xa673a653769163212130321071a9a3b7a365a16561849164216365326132a761213032106498a16591846184986421636498618498646498)) = box18838_3_gram3_run0 := by decide +kernel

private theorem box18838_3_gram3_run : box18838_3_gram2_left.bind (run row18838Orientation.signs 28 0xa673a653769163212130321071a9a3b7a365a16561849164216365326132a761213032106498a16591846184986421636498618498646498) = box18838_3_gram3_run0 :=
  box18838_3_gram3_run0_eq

def box18838_3_gram3 : Tree 12 := .close 28 0xa673a653769163212130321071a9a3b7a365a16561849164216365326132a761213032106498a16591846184986421636498618498646498
private theorem box18838_3_gram3_checked : box18838_3_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_3_gram3_run (by decide +kernel)

private theorem box18838_3_gram4_run : box18838_3_gram2_right.bind (run row18838Orientation.signs 0 0x0) = box18838_3_gram2_right :=
  run_from_zero row18838Orientation.signs 0 box18838_3_gram2_right

private def box18838_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_3_gram2_right 0 0 7 8 (67434296973385) false).map Grid.toRows)
private def box18838_3_gram4_left : Option (Grid 12) := box18838_3_gram4_leftRows.map Grid.ofRows
private theorem box18838_3_gram4_left_eq : splitChild? row18838Orientation.signs box18838_3_gram2_right 0 0 7 8 (67434296973385) false = box18838_3_gram4_left := by decide +kernel

private def box18838_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_3_gram2_right 0 0 7 8 (67434296973385) true).map Grid.toRows)
private def box18838_3_gram4_right : Option (Grid 12) := box18838_3_gram4_rightRows.map Grid.ofRows
private theorem box18838_3_gram4_right_eq : splitChild? row18838Orientation.signs box18838_3_gram2_right 0 0 7 8 (67434296973385) true = box18838_3_gram4_right := by decide +kernel

private def box18838_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram4_left.bind (run row18838Orientation.signs 2 0x81748173))).map Grid.toRows)
private def box18838_3_gram5_run0 : Option (Grid 12) := box18838_3_gram5_run0Rows.map Grid.ofRows
private theorem box18838_3_gram5_run0_eq : (box18838_3_gram4_left.bind (run row18838Orientation.signs 2 0x81748173)) = box18838_3_gram5_run0 := by decide +kernel

private theorem box18838_3_gram5_run : box18838_3_gram4_left.bind (run row18838Orientation.signs 2 0x81748173) = box18838_3_gram5_run0 :=
  box18838_3_gram5_run0_eq

def box18838_3_gram5 : Tree 12 := .close 2 0x81748173
private theorem box18838_3_gram5_checked : box18838_3_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_3_gram5_run (by decide +kernel)

private def box18838_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram4_right.bind (run row18838Orientation.signs 11 0xa6536532632121303210a3b72163a761a16561848174))).map Grid.toRows)
private def box18838_3_gram6_run0 : Option (Grid 12) := box18838_3_gram6_run0Rows.map Grid.ofRows
private theorem box18838_3_gram6_run0_eq : (box18838_3_gram4_right.bind (run row18838Orientation.signs 11 0xa6536532632121303210a3b72163a761a16561848174)) = box18838_3_gram6_run0 := by decide +kernel

private theorem box18838_3_gram6_run : box18838_3_gram4_right.bind (run row18838Orientation.signs 11 0xa6536532632121303210a3b72163a761a16561848174) = box18838_3_gram6_run0 :=
  box18838_3_gram6_run0_eq

def box18838_3_gram6 : Tree 12 := .close 11 0xa6536532632121303210a3b72163a761a16561848174
private theorem box18838_3_gram6_checked : box18838_3_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box18838_3_gram6_run (by decide +kernel)

def box18838_3_gram4 : Tree 12 := .split 0 0x0 7 8 (67434296973385) box18838_3_gram5 box18838_3_gram6
private theorem box18838_3_gram4_checked : box18838_3_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_3_gram4_run box18838_3_gram4_left_eq box18838_3_gram4_right_eq box18838_3_gram5_checked box18838_3_gram6_checked

def box18838_3_gram2 : Tree 12 := .split 2 0xb3878173 8 9 (63937605559042) box18838_3_gram3 box18838_3_gram4
private theorem box18838_3_gram2_checked : box18838_3_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_3_gram2_run box18838_3_gram2_left_eq box18838_3_gram2_right_eq box18838_3_gram3_checked box18838_3_gram4_checked

private def box18838_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram1_right.bind (run row18838Orientation.signs 4 0xa798768461848174))).map Grid.toRows)
private def box18838_3_gram7_run0 : Option (Grid 12) := box18838_3_gram7_run0Rows.map Grid.ofRows
private theorem box18838_3_gram7_run0_eq : (box18838_3_gram1_right.bind (run row18838Orientation.signs 4 0xa798768461848174)) = box18838_3_gram7_run0 := by decide +kernel

private theorem box18838_3_gram7_run : box18838_3_gram1_right.bind (run row18838Orientation.signs 4 0xa798768461848174) = box18838_3_gram7_run0 :=
  box18838_3_gram7_run0_eq

private def box18838_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_3_gram7_run0 0 0 8 9 (63937605559042) false).map Grid.toRows)
private def box18838_3_gram7_left : Option (Grid 12) := box18838_3_gram7_leftRows.map Grid.ofRows
private theorem box18838_3_gram7_left_eq : splitChild? row18838Orientation.signs box18838_3_gram7_run0 0 0 8 9 (63937605559042) false = box18838_3_gram7_left := by decide +kernel

private def box18838_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_3_gram7_run0 0 0 8 9 (63937605559042) true).map Grid.toRows)
private def box18838_3_gram7_right : Option (Grid 12) := box18838_3_gram7_rightRows.map Grid.ofRows
private theorem box18838_3_gram7_right_eq : splitChild? row18838Orientation.signs box18838_3_gram7_run0 0 0 8 9 (63937605559042) true = box18838_3_gram7_right := by decide +kernel

private def box18838_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram7_left.bind (run row18838Orientation.signs 32 0xa873a361a8b7a3b7a176a16561748764a7837653653261322130321076986498a8b7a3b775a6b365986487642163a76175bab6a8a79876986498a8b7a176a16576846174986487646498))).map Grid.toRows)
private def box18838_3_gram8_run0 : Option (Grid 12) := box18838_3_gram8_run0Rows.map Grid.ofRows
private theorem box18838_3_gram8_run0_eq : (box18838_3_gram7_left.bind (run row18838Orientation.signs 32 0xa873a361a8b7a3b7a176a16561748764a7837653653261322130321076986498a8b7a3b775a6b365986487642163a76175bab6a8a79876986498a8b7a176a16576846174986487646498)) = box18838_3_gram8_run0 := by decide +kernel

private def box18838_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram8_run0.bind (run row18838Orientation.signs 5 0xa873a361a8b7a3b7a176))).map Grid.toRows)
private def box18838_3_gram8_run32 : Option (Grid 12) := box18838_3_gram8_run32Rows.map Grid.ofRows
private theorem box18838_3_gram8_run32_eq : (box18838_3_gram8_run0.bind (run row18838Orientation.signs 5 0xa873a361a8b7a3b7a176)) = box18838_3_gram8_run32 := by decide +kernel

private theorem box18838_3_gram8_run : box18838_3_gram7_left.bind (run row18838Orientation.signs 37 0xa873a361a8b7a3b7a176a16561748764a7837653653261322130321076986498a8b7a3b775a6b365986487642163a76175bab6a8a79876986498a8b7a176a16576846174986487646498) = box18838_3_gram8_run32 :=
  run_from_eq row18838Orientation.signs 32 5 0xa873a361a8b7a3b7a176a16561748764a7837653653261322130321076986498a8b7a3b775a6b365986487642163a76175bab6a8a79876986498a8b7a176a16576846174986487646498 box18838_3_gram8_run0_eq (box18838_3_gram8_run32_eq)

def box18838_3_gram8 : Tree 12 := .close 37 0xa873a361a8b7a3b7a176a16561748764a7837653653261322130321076986498a8b7a3b775a6b365986487642163a76175bab6a8a79876986498a8b7a176a16576846174986487646498
private theorem box18838_3_gram8_checked : box18838_3_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box18838_3_gram8_run (by decide +kernel)

private def box18838_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram7_right.bind (run row18838Orientation.signs 32 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163a653765363a26532613221303210a8b7a3b785a675a653a621a6b365a365a165617476a365a3a7838763b563a263a163a6537653a25365323210b6a8a8b7a3b775a653a621a6b365a365a1656174a7838763b563a263a163a6537653a2536532613221303210b6a8a8b7a3b775a653a6b365a365a783b563216376536532b6a8a8b7a3b775a653a6b3656174a783b563a2637653b6a8a8b7a3b775a6b365a78375bab6a8a8b7a3b7b365a783b563b6a8a8b7a3b7b3656184b6a8a7986498a897))).map Grid.toRows)
private def box18838_3_gram9_run0 : Option (Grid 12) := box18838_3_gram9_run0Rows.map Grid.ofRows
private theorem box18838_3_gram9_run0_eq : (box18838_3_gram7_right.bind (run row18838Orientation.signs 32 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163a653765363a26532613221303210a8b7a3b785a675a653a621a6b365a365a165617476a365a3a7838763b563a263a163a6537653a25365323210b6a8a8b7a3b775a653a621a6b365a365a1656174a7838763b563a263a163a6537653a2536532613221303210b6a8a8b7a3b775a653a6b365a365a783b563216376536532b6a8a8b7a3b775a653a6b3656174a783b563a2637653b6a8a8b7a3b775a6b365a78375bab6a8a8b7a3b7b365a783b563b6a8a8b7a3b7b3656184b6a8a7986498a897)) = box18838_3_gram9_run0 := by decide +kernel

private def box18838_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram9_run0.bind (run row18838Orientation.signs 32 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163a653765363a26532613221303210a8b7a3b785a675a653a621a6b365a365a165617476a365a3a7838763b563a263a163a6537653a25365323210b6a8a8b7a3b775a653a621a6b365a365a1656174a7838763b563a263a163a6537653a2536532613221303210b6a8a8b7a3b775a653a6b365a365a783b563216376536532b6a8))).map Grid.toRows)
private def box18838_3_gram9_run32 : Option (Grid 12) := box18838_3_gram9_run32Rows.map Grid.ofRows
private theorem box18838_3_gram9_run32_eq : (box18838_3_gram9_run0.bind (run row18838Orientation.signs 32 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163a653765363a26532613221303210a8b7a3b785a675a653a621a6b365a365a165617476a365a3a7838763b563a263a163a6537653a25365323210b6a8a8b7a3b775a653a621a6b365a365a1656174a7838763b563a263a163a6537653a2536532613221303210b6a8a8b7a3b775a653a6b365a365a783b563216376536532b6a8)) = box18838_3_gram9_run32 := by decide +kernel

private def box18838_3_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram9_run32.bind (run row18838Orientation.signs 32 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163a653765363a26532613221303210a8b7a3b785a675a653a621a6b365a365a165617476a365a3a7838763b563a263a163a6537653a25365323210b6a8a8b7a3b7))).map Grid.toRows)
private def box18838_3_gram9_run64 : Option (Grid 12) := box18838_3_gram9_run64Rows.map Grid.ofRows
private theorem box18838_3_gram9_run64_eq : (box18838_3_gram9_run32.bind (run row18838Orientation.signs 32 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163a653765363a26532613221303210a8b7a3b785a675a653a621a6b365a365a165617476a365a3a7838763b563a263a163a6537653a25365323210b6a8a8b7a3b7)) = box18838_3_gram9_run64 := by decide +kernel

private def box18838_3_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram9_run64.bind (run row18838Orientation.signs 16 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163))).map Grid.toRows)
private def box18838_3_gram9_run96 : Option (Grid 12) := box18838_3_gram9_run96Rows.map Grid.ofRows
private theorem box18838_3_gram9_run96_eq : (box18838_3_gram9_run64.bind (run row18838Orientation.signs 16 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163)) = box18838_3_gram9_run96 := by decide +kernel

private theorem box18838_3_gram9_run : box18838_3_gram7_right.bind (run row18838Orientation.signs 112 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163a653765363a26532613221303210a8b7a3b785a675a653a621a6b365a365a165617476a365a3a7838763b563a263a163a6537653a25365323210b6a8a8b7a3b775a653a621a6b365a365a1656174a7838763b563a263a163a6537653a2536532613221303210b6a8a8b7a3b775a653a6b365a365a783b563216376536532b6a8a8b7a3b775a653a6b3656174a783b563a2637653b6a8a8b7a3b775a6b365a78375bab6a8a8b7a3b7b365a783b563b6a8a8b7a3b7b3656184b6a8a7986498a897) = box18838_3_gram9_run96 :=
  run_from_eq row18838Orientation.signs 32 80 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163a653765363a26532613221303210a8b7a3b785a675a653a621a6b365a365a165617476a365a3a7838763b563a263a163a6537653a25365323210b6a8a8b7a3b775a653a621a6b365a365a1656174a7838763b563a263a163a6537653a2536532613221303210b6a8a8b7a3b775a653a6b365a365a783b563216376536532b6a8a8b7a3b775a653a6b3656174a783b563a2637653b6a8a8b7a3b775a6b365a78375bab6a8a8b7a3b7b365a783b563b6a8a8b7a3b7b3656184b6a8a7986498a897 box18838_3_gram9_run0_eq (run_from_eq row18838Orientation.signs 32 48 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163a653765363a26532613221303210a8b7a3b785a675a653a621a6b365a365a165617476a365a3a7838763b563a263a163a6537653a25365323210b6a8a8b7a3b775a653a621a6b365a365a1656174a7838763b563a263a163a6537653a2536532613221303210b6a8a8b7a3b775a653a6b365a365a783b563216376536532b6a8 box18838_3_gram9_run32_eq (run_from_eq row18838Orientation.signs 32 16 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163a653765363a26532613221303210a8b7a3b785a675a653a621a6b365a365a165617476a365a3a7838763b563a263a163a6537653a25365323210b6a8a8b7a3b7 box18838_3_gram9_run64_eq (box18838_3_gram9_run96_eq)))

def box18838_3_gram9 : Tree 12 := .close 112 0xa196918681a561a5a1659184617476a385a365a3a7837683a87385738763a163a653765363a26532613221303210a8b7a3b785a675a653a621a6b365a365a165617476a365a3a7838763b563a263a163a6537653a25365323210b6a8a8b7a3b775a653a621a6b365a365a1656174a7838763b563a263a163a6537653a2536532613221303210b6a8a8b7a3b775a653a6b365a365a783b563216376536532b6a8a8b7a3b775a653a6b3656174a783b563a2637653b6a8a8b7a3b775a6b365a78375bab6a8a8b7a3b7b365a783b563b6a8a8b7a3b7b3656184b6a8a7986498a897
private theorem box18838_3_gram9_checked : box18838_3_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box18838_3_gram9_run (by decide +kernel)

def box18838_3_gram7 : Tree 12 := .split 4 0xa798768461848174 8 9 (63937605559042) box18838_3_gram8 box18838_3_gram9
private theorem box18838_3_gram7_checked : box18838_3_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_3_gram7_run box18838_3_gram7_left_eq box18838_3_gram7_right_eq box18838_3_gram8_checked box18838_3_gram9_checked

def box18838_3_gram1 : Tree 12 := .split 18 0xa3656532613221303210b563215321303210765321532130321064982153653221303210 7 8 (113378073571005) box18838_3_gram2 box18838_3_gram7
private theorem box18838_3_gram1_checked : box18838_3_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_3_gram1_run box18838_3_gram1_left_eq box18838_3_gram1_right_eq box18838_3_gram2_checked box18838_3_gram7_checked

private def box18838_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_3_gram0_right.bind (run row18838Orientation.signs 23 0x984181a991a8a19781966194918498746132874121303210a798a896819681946194918481632153613221303210))).map Grid.toRows)
private def box18838_3_gram10_run0 : Option (Grid 12) := box18838_3_gram10_run0Rows.map Grid.ofRows
private theorem box18838_3_gram10_run0_eq : (box18838_3_gram0_right.bind (run row18838Orientation.signs 23 0x984181a991a8a19781966194918498746132874121303210a798a896819681946194918481632153613221303210)) = box18838_3_gram10_run0 := by decide +kernel

private theorem box18838_3_gram10_run : box18838_3_gram0_right.bind (run row18838Orientation.signs 23 0x984181a991a8a19781966194918498746132874121303210a798a896819681946194918481632153613221303210) = box18838_3_gram10_run0 :=
  box18838_3_gram10_run0_eq

def box18838_3_gram10 : Tree 12 := .close 23 0x984181a991a8a19781966194918498746132874121303210a798a896819681946194918481632153613221303210
private theorem box18838_3_gram10_checked : box18838_3_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_3_gram10_run (by decide +kernel)

def box18838_3_gram0 : Tree 12 := .split 17 0x21532130321021536152653221303210215321303210b6a8a3862153753132602130 8 9 (111046945961443) box18838_3_gram1 box18838_3_gram10
private theorem box18838_3_gram0_checked : box18838_3_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_3_start = true :=
  Tree.checkToFrom_split_eq box18838_3_gram0_run box18838_3_gram0_left_eq box18838_3_gram0_right_eq box18838_3_gram1_checked box18838_3_gram10_checked

def box18838_3 : CoherenceTree 12 := .box box18838_3_gram0

theorem box18838_3_checked : box18838_3.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box18838_3_gram0)
    box18838_3_start_eq box18838_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
