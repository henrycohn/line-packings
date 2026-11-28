module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box18838_5_start : Option (Grid 12) := box18838_5_startRows.map Grid.ofRows
private theorem box18838_5_start_eq : (some (angleStart row18838Pattern row18838Cuts (205635062673177, 206004498580110))) = box18838_5_start := by decide +kernel

private def box18838_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_start.bind (run row18838Orientation.signs 18 0x2153213032102153615265322130321021303210215321303210a3862153326021303210))).map Grid.toRows)
private def box18838_5_gram0_run0 : Option (Grid 12) := box18838_5_gram0_run0Rows.map Grid.ofRows
private theorem box18838_5_gram0_run0_eq : (box18838_5_start.bind (run row18838Orientation.signs 18 0x2153213032102153615265322130321021303210215321303210a3862153326021303210)) = box18838_5_gram0_run0 := by decide +kernel

private theorem box18838_5_gram0_run : box18838_5_start.bind (run row18838Orientation.signs 18 0x2153213032102153615265322130321021303210215321303210a3862153326021303210) = box18838_5_gram0_run0 :=
  box18838_5_gram0_run0_eq

private def box18838_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_5_gram0_run0 0 0 8 9 (112494026408898) false).map Grid.toRows)
private def box18838_5_gram0_left : Option (Grid 12) := box18838_5_gram0_leftRows.map Grid.ofRows
private theorem box18838_5_gram0_left_eq : splitChild? row18838Orientation.signs box18838_5_gram0_run0 0 0 8 9 (112494026408898) false = box18838_5_gram0_left := by decide +kernel

private def box18838_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_5_gram0_run0 0 0 8 9 (112494026408898) true).map Grid.toRows)
private def box18838_5_gram0_right : Option (Grid 12) := box18838_5_gram0_rightRows.map Grid.ofRows
private theorem box18838_5_gram0_right_eq : splitChild? row18838Orientation.signs box18838_5_gram0_run0 0 0 8 9 (112494026408898) true = box18838_5_gram0_right := by decide +kernel

private def box18838_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram0_left.bind (run row18838Orientation.signs 12 0x6532613221303210a3652153653221303210215321303210))).map Grid.toRows)
private def box18838_5_gram1_run0 : Option (Grid 12) := box18838_5_gram1_run0Rows.map Grid.ofRows
private theorem box18838_5_gram1_run0_eq : (box18838_5_gram0_left.bind (run row18838Orientation.signs 12 0x6532613221303210a3652153653221303210215321303210)) = box18838_5_gram1_run0 := by decide +kernel

private theorem box18838_5_gram1_run : box18838_5_gram0_left.bind (run row18838Orientation.signs 12 0x6532613221303210a3652153653221303210215321303210) = box18838_5_gram1_run0 :=
  box18838_5_gram1_run0_eq

private def box18838_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_5_gram1_run0 0 0 7 8 (114756288986714) false).map Grid.toRows)
private def box18838_5_gram1_left : Option (Grid 12) := box18838_5_gram1_leftRows.map Grid.ofRows
private theorem box18838_5_gram1_left_eq : splitChild? row18838Orientation.signs box18838_5_gram1_run0 0 0 7 8 (114756288986714) false = box18838_5_gram1_left := by decide +kernel

private def box18838_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_5_gram1_run0 0 0 7 8 (114756288986714) true).map Grid.toRows)
private def box18838_5_gram1_right : Option (Grid 12) := box18838_5_gram1_rightRows.map Grid.ofRows
private theorem box18838_5_gram1_right_eq : splitChild? row18838Orientation.signs box18838_5_gram1_run0 0 0 7 8 (114756288986714) true = box18838_5_gram1_right := by decide +kernel

private def box18838_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram1_left.bind (run row18838Orientation.signs 1 0x8173))).map Grid.toRows)
private def box18838_5_gram2_run0 : Option (Grid 12) := box18838_5_gram2_run0Rows.map Grid.ofRows
private theorem box18838_5_gram2_run0_eq : (box18838_5_gram1_left.bind (run row18838Orientation.signs 1 0x8173)) = box18838_5_gram2_run0 := by decide +kernel

private theorem box18838_5_gram2_run : box18838_5_gram1_left.bind (run row18838Orientation.signs 1 0x8173) = box18838_5_gram2_run0 :=
  box18838_5_gram2_run0_eq

private def box18838_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_5_gram2_run0 0 0 8 9 (65738790323292) false).map Grid.toRows)
private def box18838_5_gram2_left : Option (Grid 12) := box18838_5_gram2_leftRows.map Grid.ofRows
private theorem box18838_5_gram2_left_eq : splitChild? row18838Orientation.signs box18838_5_gram2_run0 0 0 8 9 (65738790323292) false = box18838_5_gram2_left := by decide +kernel

private def box18838_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_5_gram2_run0 0 0 8 9 (65738790323292) true).map Grid.toRows)
private def box18838_5_gram2_right : Option (Grid 12) := box18838_5_gram2_rightRows.map Grid.ofRows
private theorem box18838_5_gram2_right_eq : splitChild? row18838Orientation.signs box18838_5_gram2_run0 0 0 8 9 (65738790323292) true = box18838_5_gram2_right := by decide +kernel

private def box18838_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram2_left.bind (run row18838Orientation.signs 28 0xa176a165618481748764816476918194916465326132a761213032107698649821632130321091846184986421636498a165618498646498))).map Grid.toRows)
private def box18838_5_gram3_run0 : Option (Grid 12) := box18838_5_gram3_run0Rows.map Grid.ofRows
private theorem box18838_5_gram3_run0_eq : (box18838_5_gram2_left.bind (run row18838Orientation.signs 28 0xa176a165618481748764816476918194916465326132a761213032107698649821632130321091846184986421636498a165618498646498)) = box18838_5_gram3_run0 := by decide +kernel

private theorem box18838_5_gram3_run : box18838_5_gram2_left.bind (run row18838Orientation.signs 28 0xa176a165618481748764816476918194916465326132a761213032107698649821632130321091846184986421636498a165618498646498) = box18838_5_gram3_run0 :=
  box18838_5_gram3_run0_eq

def box18838_5_gram3 : Tree 12 := .close 28 0xa176a165618481748764816476918194916465326132a761213032107698649821632130321091846184986421636498a165618498646498
private theorem box18838_5_gram3_checked : box18838_5_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_5_gram3_run (by decide +kernel)

private def box18838_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram2_right.bind (run row18838Orientation.signs 1 0x6498))).map Grid.toRows)
private def box18838_5_gram4_run0 : Option (Grid 12) := box18838_5_gram4_run0Rows.map Grid.ofRows
private theorem box18838_5_gram4_run0_eq : (box18838_5_gram2_right.bind (run row18838Orientation.signs 1 0x6498)) = box18838_5_gram4_run0 := by decide +kernel

private theorem box18838_5_gram4_run : box18838_5_gram2_right.bind (run row18838Orientation.signs 1 0x6498) = box18838_5_gram4_run0 :=
  box18838_5_gram4_run0_eq

private def box18838_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_5_gram4_run0 0 0 7 8 (69132184190016) false).map Grid.toRows)
private def box18838_5_gram4_left : Option (Grid 12) := box18838_5_gram4_leftRows.map Grid.ofRows
private theorem box18838_5_gram4_left_eq : splitChild? row18838Orientation.signs box18838_5_gram4_run0 0 0 7 8 (69132184190016) false = box18838_5_gram4_left := by decide +kernel

private def box18838_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_5_gram4_run0 0 0 7 8 (69132184190016) true).map Grid.toRows)
private def box18838_5_gram4_right : Option (Grid 12) := box18838_5_gram4_rightRows.map Grid.ofRows
private theorem box18838_5_gram4_right_eq : splitChild? row18838Orientation.signs box18838_5_gram4_run0 0 0 7 8 (69132184190016) true = box18838_5_gram4_right := by decide +kernel

private def box18838_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram4_left.bind (run row18838Orientation.signs 4 0x8197918481748173))).map Grid.toRows)
private def box18838_5_gram5_run0 : Option (Grid 12) := box18838_5_gram5_run0Rows.map Grid.ofRows
private theorem box18838_5_gram5_run0_eq : (box18838_5_gram4_left.bind (run row18838Orientation.signs 4 0x8197918481748173)) = box18838_5_gram5_run0 := by decide +kernel

private theorem box18838_5_gram5_run : box18838_5_gram4_left.bind (run row18838Orientation.signs 4 0x8197918481748173) = box18838_5_gram5_run0 :=
  box18838_5_gram5_run0_eq

def box18838_5_gram5 : Tree 12 := .close 4 0x8197918481748173
private theorem box18838_5_gram5_checked : box18838_5_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_5_gram5_run (by decide +kernel)

private def box18838_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram4_right.bind (run row18838Orientation.signs 24 0xa19791a6a16591846184a1638163a65365326132632121303210a3b72163213032102163a761b387a165768461848174))).map Grid.toRows)
private def box18838_5_gram6_run0 : Option (Grid 12) := box18838_5_gram6_run0Rows.map Grid.ofRows
private theorem box18838_5_gram6_run0_eq : (box18838_5_gram4_right.bind (run row18838Orientation.signs 24 0xa19791a6a16591846184a1638163a65365326132632121303210a3b72163213032102163a761b387a165768461848174)) = box18838_5_gram6_run0 := by decide +kernel

private theorem box18838_5_gram6_run : box18838_5_gram4_right.bind (run row18838Orientation.signs 24 0xa19791a6a16591846184a1638163a65365326132632121303210a3b72163213032102163a761b387a165768461848174) = box18838_5_gram6_run0 :=
  box18838_5_gram6_run0_eq

def box18838_5_gram6 : Tree 12 := .close 24 0xa19791a6a16591846184a1638163a65365326132632121303210a3b72163213032102163a761b387a165768461848174
private theorem box18838_5_gram6_checked : box18838_5_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box18838_5_gram6_run (by decide +kernel)

def box18838_5_gram4 : Tree 12 := .split 1 0x6498 7 8 (69132184190016) box18838_5_gram5 box18838_5_gram6
private theorem box18838_5_gram4_checked : box18838_5_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_5_gram4_run box18838_5_gram4_left_eq box18838_5_gram4_right_eq box18838_5_gram5_checked box18838_5_gram6_checked

def box18838_5_gram2 : Tree 12 := .split 1 0x8173 8 9 (65738790323292) box18838_5_gram3 box18838_5_gram4
private theorem box18838_5_gram2_checked : box18838_5_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_5_gram2_run box18838_5_gram2_left_eq box18838_5_gram2_right_eq box18838_5_gram3_checked box18838_5_gram4_checked

private def box18838_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram1_right.bind (run row18838Orientation.signs 2 0xa7988174))).map Grid.toRows)
private def box18838_5_gram7_run0 : Option (Grid 12) := box18838_5_gram7_run0Rows.map Grid.ofRows
private theorem box18838_5_gram7_run0_eq : (box18838_5_gram1_right.bind (run row18838Orientation.signs 2 0xa7988174)) = box18838_5_gram7_run0 := by decide +kernel

private theorem box18838_5_gram7_run : box18838_5_gram1_right.bind (run row18838Orientation.signs 2 0xa7988174) = box18838_5_gram7_run0 :=
  box18838_5_gram7_run0_eq

private def box18838_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_5_gram7_run0 0 0 8 9 (65738790323292) false).map Grid.toRows)
private def box18838_5_gram7_left : Option (Grid 12) := box18838_5_gram7_leftRows.map Grid.ofRows
private theorem box18838_5_gram7_left_eq : splitChild? row18838Orientation.signs box18838_5_gram7_run0 0 0 8 9 (65738790323292) false = box18838_5_gram7_left := by decide +kernel

private def box18838_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_5_gram7_run0 0 0 8 9 (65738790323292) true).map Grid.toRows)
private def box18838_5_gram7_right : Option (Grid 12) := box18838_5_gram7_rightRows.map Grid.ofRows
private theorem box18838_5_gram7_right_eq : splitChild? row18838Orientation.signs box18838_5_gram7_run0 0 0 8 9 (65738790323292) true = box18838_5_gram7_right := by decide +kernel

private def box18838_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram7_left.bind (run row18838Orientation.signs 32 0x84a6a896a496a4769864a873a653653232106498a3b7b387b365a365b67498648764a783b56321637653653221303210b6a876986498a8b7a3b7b38775a6b365617498648764a783b563216375bab6a876986498a8b7a3b7b387b365617498648764b563a761b6a876986498a8b7a176a16576846184986487646498))).map Grid.toRows)
private def box18838_5_gram8_run0 : Option (Grid 12) := box18838_5_gram8_run0Rows.map Grid.ofRows
private theorem box18838_5_gram8_run0_eq : (box18838_5_gram7_left.bind (run row18838Orientation.signs 32 0x84a6a896a496a4769864a873a653653232106498a3b7b387b365a365b67498648764a783b56321637653653221303210b6a876986498a8b7a3b7b38775a6b365617498648764a783b563216375bab6a876986498a8b7a3b7b387b365617498648764b563a761b6a876986498a8b7a176a16576846184986487646498)) = box18838_5_gram8_run0 := by decide +kernel

private def box18838_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram8_run0.bind (run row18838Orientation.signs 30 0x84a6a896a496a4769864a873a653653232106498a3b7b387b365a365b67498648764a783b56321637653653221303210b6a876986498a8b7a3b7b387))).map Grid.toRows)
private def box18838_5_gram8_run32 : Option (Grid 12) := box18838_5_gram8_run32Rows.map Grid.ofRows
private theorem box18838_5_gram8_run32_eq : (box18838_5_gram8_run0.bind (run row18838Orientation.signs 30 0x84a6a896a496a4769864a873a653653232106498a3b7b387b365a365b67498648764a783b56321637653653221303210b6a876986498a8b7a3b7b387)) = box18838_5_gram8_run32 := by decide +kernel

private theorem box18838_5_gram8_run : box18838_5_gram7_left.bind (run row18838Orientation.signs 62 0x84a6a896a496a4769864a873a653653232106498a3b7b387b365a365b67498648764a783b56321637653653221303210b6a876986498a8b7a3b7b38775a6b365617498648764a783b563216375bab6a876986498a8b7a3b7b387b365617498648764b563a761b6a876986498a8b7a176a16576846184986487646498) = box18838_5_gram8_run32 :=
  run_from_eq row18838Orientation.signs 32 30 0x84a6a896a496a4769864a873a653653232106498a3b7b387b365a365b67498648764a783b56321637653653221303210b6a876986498a8b7a3b7b38775a6b365617498648764a783b563216375bab6a876986498a8b7a3b7b387b365617498648764b563a761b6a876986498a8b7a176a16576846184986487646498 box18838_5_gram8_run0_eq (box18838_5_gram8_run32_eq)

def box18838_5_gram8 : Tree 12 := .close 62 0x84a6a896a496a4769864a873a653653232106498a3b7b387b365a365b67498648764a783b56321637653653221303210b6a876986498a8b7a3b7b38775a6b365617498648764a783b563216375bab6a876986498a8b7a3b7b387b365617498648764b563a761b6a876986498a8b7a176a16576846184986487646498
private theorem box18838_5_gram8_checked : box18838_5_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box18838_5_gram8_run (by decide +kernel)

private def box18838_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram7_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_5_gram9_run0 : Option (Grid 12) := box18838_5_gram9_run0Rows.map Grid.ofRows
private theorem box18838_5_gram9_run0_eq : (box18838_5_gram7_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_5_gram9_run0 := by decide +kernel

private theorem box18838_5_gram9_run : box18838_5_gram7_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_5_gram9_run0 :=
  box18838_5_gram9_run0_eq

private def box18838_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_5_gram9_run0 0 0 7 8 (160380393783412) false).map Grid.toRows)
private def box18838_5_gram9_left : Option (Grid 12) := box18838_5_gram9_leftRows.map Grid.ofRows
private theorem box18838_5_gram9_left_eq : splitChild? row18838Orientation.signs box18838_5_gram9_run0 0 0 7 8 (160380393783412) false = box18838_5_gram9_left := by decide +kernel

private def box18838_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_5_gram9_run0 0 0 7 8 (160380393783412) true).map Grid.toRows)
private def box18838_5_gram9_right : Option (Grid 12) := box18838_5_gram9_rightRows.map Grid.ofRows
private theorem box18838_5_gram9_right_eq : splitChild? row18838Orientation.signs box18838_5_gram9_run0 0 0 7 8 (160380393783412) true = box18838_5_gram9_right := by decide +kernel

private def box18838_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram9_left.bind (run row18838Orientation.signs 11 0xb3a8a8b7b3a7b3a5a783a873b563b6a8a8b7a3b7b387))).map Grid.toRows)
private def box18838_5_gram10_run0 : Option (Grid 12) := box18838_5_gram10_run0Rows.map Grid.ofRows
private theorem box18838_5_gram10_run0_eq : (box18838_5_gram9_left.bind (run row18838Orientation.signs 11 0xb3a8a8b7b3a7b3a5a783a873b563b6a8a8b7a3b7b387)) = box18838_5_gram10_run0 := by decide +kernel

private theorem box18838_5_gram10_run : box18838_5_gram9_left.bind (run row18838Orientation.signs 11 0xb3a8a8b7b3a7b3a5a783a873b563b6a8a8b7a3b7b387) = box18838_5_gram10_run0 :=
  box18838_5_gram10_run0_eq

def box18838_5_gram10 : Tree 12 := .close 11 0xb3a8a8b7b3a7b3a5a783a873b563b6a8a8b7a3b7b387
private theorem box18838_5_gram10_checked : box18838_5_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box18838_5_gram10_run (by decide +kernel)

private def box18838_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram9_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_5_gram11_run0 : Option (Grid 12) := box18838_5_gram11_run0Rows.map Grid.ofRows
private theorem box18838_5_gram11_run0_eq : (box18838_5_gram9_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_5_gram11_run0 := by decide +kernel

private theorem box18838_5_gram11_run : box18838_5_gram9_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_5_gram11_run0 :=
  box18838_5_gram11_run0_eq

def box18838_5_gram11 : Tree 12 := .close 1 0x9087
private theorem box18838_5_gram11_checked : box18838_5_gram11.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box18838_5_gram11_run (by decide +kernel)

def box18838_5_gram9 : Tree 12 := .split 1 0xa798 7 8 (160380393783412) box18838_5_gram10 box18838_5_gram11
private theorem box18838_5_gram9_checked : box18838_5_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box18838_5_gram9_run box18838_5_gram9_left_eq box18838_5_gram9_right_eq box18838_5_gram10_checked box18838_5_gram11_checked

def box18838_5_gram7 : Tree 12 := .split 2 0xa7988174 8 9 (65738790323292) box18838_5_gram8 box18838_5_gram9
private theorem box18838_5_gram7_checked : box18838_5_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_5_gram7_run box18838_5_gram7_left_eq box18838_5_gram7_right_eq box18838_5_gram8_checked box18838_5_gram9_checked

def box18838_5_gram1 : Tree 12 := .split 12 0x6532613221303210a3652153653221303210215321303210 7 8 (114756288986714) box18838_5_gram2 box18838_5_gram7
private theorem box18838_5_gram1_checked : box18838_5_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_5_gram1_run box18838_5_gram1_left_eq box18838_5_gram1_right_eq box18838_5_gram2_checked box18838_5_gram7_checked

private def box18838_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram0_right.bind (run row18838Orientation.signs 32 0xa198a1978196918661a5a19471946194918498a3653293213210a3b7a197b38781969286a36561949184823121303210a79881968794819461949184816321536532613221303210))).map Grid.toRows)
private def box18838_5_gram12_run0 : Option (Grid 12) := box18838_5_gram12_run0Rows.map Grid.ofRows
private theorem box18838_5_gram12_run0_eq : (box18838_5_gram0_right.bind (run row18838Orientation.signs 32 0xa198a1978196918661a5a19471946194918498a3653293213210a3b7a197b38781969286a36561949184823121303210a79881968794819461949184816321536532613221303210)) = box18838_5_gram12_run0 := by decide +kernel

private def box18838_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_5_gram12_run0.bind (run row18838Orientation.signs 4 0xa198a19781969186))).map Grid.toRows)
private def box18838_5_gram12_run32 : Option (Grid 12) := box18838_5_gram12_run32Rows.map Grid.ofRows
private theorem box18838_5_gram12_run32_eq : (box18838_5_gram12_run0.bind (run row18838Orientation.signs 4 0xa198a19781969186)) = box18838_5_gram12_run32 := by decide +kernel

private theorem box18838_5_gram12_run : box18838_5_gram0_right.bind (run row18838Orientation.signs 36 0xa198a1978196918661a5a19471946194918498a3653293213210a3b7a197b38781969286a36561949184823121303210a79881968794819461949184816321536532613221303210) = box18838_5_gram12_run32 :=
  run_from_eq row18838Orientation.signs 32 4 0xa198a1978196918661a5a19471946194918498a3653293213210a3b7a197b38781969286a36561949184823121303210a79881968794819461949184816321536532613221303210 box18838_5_gram12_run0_eq (box18838_5_gram12_run32_eq)

def box18838_5_gram12 : Tree 12 := .close 36 0xa198a1978196918661a5a19471946194918498a3653293213210a3b7a197b38781969286a36561949184823121303210a79881968794819461949184816321536532613221303210
private theorem box18838_5_gram12_checked : box18838_5_gram12.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_5_gram12_run (by decide +kernel)

def box18838_5_gram0 : Tree 12 := .split 18 0x2153213032102153615265322130321021303210215321303210a3862153326021303210 8 9 (112494026408898) box18838_5_gram1 box18838_5_gram12
private theorem box18838_5_gram0_checked : box18838_5_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_5_start = true :=
  Tree.checkToFrom_split_eq box18838_5_gram0_run box18838_5_gram0_left_eq box18838_5_gram0_right_eq box18838_5_gram1_checked box18838_5_gram12_checked

def box18838_5 : CoherenceTree 12 := .box box18838_5_gram0

theorem box18838_5_checked : box18838_5.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box18838_5_gram0)
    box18838_5_start_eq box18838_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
