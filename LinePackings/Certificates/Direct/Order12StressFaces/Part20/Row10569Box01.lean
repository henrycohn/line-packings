module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10569 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10569_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10569Pattern row10569Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box10569_1_start : Option (Grid 12) := box10569_1_startRows.map Grid.ofRows
private theorem box10569_1_start_eq : (some (angleStart row10569Pattern row10569Cuts (204157319045446, 204526754952379))) = box10569_1_start := by decide +kernel

private def box10569_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_start.bind (run row10569Orientation.signs 10 0xb0a62130321060a8a041213091a4a174a197a083))).map Grid.toRows)
private def box10569_1_gram0_run0 : Option (Grid 12) := box10569_1_gram0_run0Rows.map Grid.ofRows
private theorem box10569_1_gram0_run0_eq : (box10569_1_start.bind (run row10569Orientation.signs 10 0xb0a62130321060a8a041213091a4a174a197a083)) = box10569_1_gram0_run0 := by decide +kernel

private theorem box10569_1_gram0_run : box10569_1_start.bind (run row10569Orientation.signs 10 0xb0a62130321060a8a041213091a4a174a197a083) = box10569_1_gram0_run0 :=
  box10569_1_gram0_run0_eq

private def box10569_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram0_run0 0 0 4 11 (-109603744591010) false).map Grid.toRows)
private def box10569_1_gram0_left : Option (Grid 12) := box10569_1_gram0_leftRows.map Grid.ofRows
private theorem box10569_1_gram0_left_eq : splitChild? row10569Orientation.signs box10569_1_gram0_run0 0 0 4 11 (-109603744591010) false = box10569_1_gram0_left := by decide +kernel

private def box10569_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram0_run0 0 0 4 11 (-109603744591010) true).map Grid.toRows)
private def box10569_1_gram0_right : Option (Grid 12) := box10569_1_gram0_rightRows.map Grid.ofRows
private theorem box10569_1_gram0_right_eq : splitChild? row10569Orientation.signs box10569_1_gram0_run0 0 0 4 11 (-109603744591010) true = box10569_1_gram0_right := by decide +kernel

private def box10569_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram0_left.bind (run row10569Orientation.signs 15 0x431090a44031438043104031431040314380431040314380431040314380))).map Grid.toRows)
private def box10569_1_gram1_run0 : Option (Grid 12) := box10569_1_gram1_run0Rows.map Grid.ofRows
private theorem box10569_1_gram1_run0_eq : (box10569_1_gram0_left.bind (run row10569Orientation.signs 15 0x431090a44031438043104031431040314380431040314380431040314380)) = box10569_1_gram1_run0 := by decide +kernel

private theorem box10569_1_gram1_run : box10569_1_gram0_left.bind (run row10569Orientation.signs 15 0x431090a44031438043104031431040314380431040314380431040314380) = box10569_1_gram1_run0 :=
  box10569_1_gram1_run0_eq

private def box10569_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram1_run0 0 0 7 8 (78598373560194) false).map Grid.toRows)
private def box10569_1_gram1_left : Option (Grid 12) := box10569_1_gram1_leftRows.map Grid.ofRows
private theorem box10569_1_gram1_left_eq : splitChild? row10569Orientation.signs box10569_1_gram1_run0 0 0 7 8 (78598373560194) false = box10569_1_gram1_left := by decide +kernel

private def box10569_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram1_run0 0 0 7 8 (78598373560194) true).map Grid.toRows)
private def box10569_1_gram1_right : Option (Grid 12) := box10569_1_gram1_rightRows.map Grid.ofRows
private theorem box10569_1_gram1_right_eq : splitChild? row10569Orientation.signs box10569_1_gram1_run0 0 0 7 8 (78598373560194) true = box10569_1_gram1_right := by decide +kernel

private def box10569_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram1_left.bind (run row10569Orientation.signs 6 0x874343818731718481748173))).map Grid.toRows)
private def box10569_1_gram2_run0 : Option (Grid 12) := box10569_1_gram2_run0Rows.map Grid.ofRows
private theorem box10569_1_gram2_run0_eq : (box10569_1_gram1_left.bind (run row10569Orientation.signs 6 0x874343818731718481748173)) = box10569_1_gram2_run0 := by decide +kernel

private theorem box10569_1_gram2_run : box10569_1_gram1_left.bind (run row10569Orientation.signs 6 0x874343818731718481748173) = box10569_1_gram2_run0 :=
  box10569_1_gram2_run0_eq

def box10569_1_gram2 : Tree 12 := .close 6 0x874343818731718481748173
private theorem box10569_1_gram2_checked : box10569_1_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_1_gram2_run (by decide +kernel)

private def box10569_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram1_right.bind (run row10569Orientation.signs 3 0x87a3a3878174))).map Grid.toRows)
private def box10569_1_gram3_run0 : Option (Grid 12) := box10569_1_gram3_run0Rows.map Grid.ofRows
private theorem box10569_1_gram3_run0_eq : (box10569_1_gram1_right.bind (run row10569Orientation.signs 3 0x87a3a3878174)) = box10569_1_gram3_run0 := by decide +kernel

private theorem box10569_1_gram3_run : box10569_1_gram1_right.bind (run row10569Orientation.signs 3 0x87a3a3878174) = box10569_1_gram3_run0 :=
  box10569_1_gram3_run0_eq

private def box10569_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram3_run0 0 0 4 11 (-157065249771695) false).map Grid.toRows)
private def box10569_1_gram3_left : Option (Grid 12) := box10569_1_gram3_leftRows.map Grid.ofRows
private theorem box10569_1_gram3_left_eq : splitChild? row10569Orientation.signs box10569_1_gram3_run0 0 0 4 11 (-157065249771695) false = box10569_1_gram3_left := by decide +kernel

private def box10569_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram3_run0 0 0 4 11 (-157065249771695) true).map Grid.toRows)
private def box10569_1_gram3_right : Option (Grid 12) := box10569_1_gram3_rightRows.map Grid.ofRows
private theorem box10569_1_gram3_right_eq : splitChild? row10569Orientation.signs box10569_1_gram3_run0 0 0 4 11 (-157065249771695) true = box10569_1_gram3_right := by decide +kernel

private def box10569_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram3_left.bind (run row10569Orientation.signs 20 0x81bab184903181ba93a7b096b18487a386a0a380b0a860a8a0866320b17486bab7a4ba94b984b084))).map Grid.toRows)
private def box10569_1_gram4_run0 : Option (Grid 12) := box10569_1_gram4_run0Rows.map Grid.ofRows
private theorem box10569_1_gram4_run0_eq : (box10569_1_gram3_left.bind (run row10569Orientation.signs 20 0x81bab184903181ba93a7b096b18487a386a0a380b0a860a8a0866320b17486bab7a4ba94b984b084)) = box10569_1_gram4_run0 := by decide +kernel

private theorem box10569_1_gram4_run : box10569_1_gram3_left.bind (run row10569Orientation.signs 20 0x81bab184903181ba93a7b096b18487a386a0a380b0a860a8a0866320b17486bab7a4ba94b984b084) = box10569_1_gram4_run0 :=
  box10569_1_gram4_run0_eq

private def box10569_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram4_run0 0 0 7 8 (107805045922477) false).map Grid.toRows)
private def box10569_1_gram4_left : Option (Grid 12) := box10569_1_gram4_leftRows.map Grid.ofRows
private theorem box10569_1_gram4_left_eq : splitChild? row10569Orientation.signs box10569_1_gram4_run0 0 0 7 8 (107805045922477) false = box10569_1_gram4_left := by decide +kernel

private def box10569_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram4_run0 0 0 7 8 (107805045922477) true).map Grid.toRows)
private def box10569_1_gram4_right : Option (Grid 12) := box10569_1_gram4_rightRows.map Grid.ofRows
private theorem box10569_1_gram4_right_eq : splitChild? row10569Orientation.signs box10569_1_gram4_run0 0 0 7 8 (107805045922477) true = box10569_1_gram4_right := by decide +kernel

private def box10569_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874))).map Grid.toRows)
private def box10569_1_gram5_run0 : Option (Grid 12) := box10569_1_gram5_run0Rows.map Grid.ofRows
private theorem box10569_1_gram5_run0_eq : (box10569_1_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874)) = box10569_1_gram5_run0 := by decide +kernel

private theorem box10569_1_gram5_run : box10569_1_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874) = box10569_1_gram5_run0 :=
  box10569_1_gram5_run0_eq

def box10569_1_gram5 : Tree 12 := .close 4 0xba87ba84b784a874
private theorem box10569_1_gram5_checked : box10569_1_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box10569_1_gram5_run (by decide +kernel)

private def box10569_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram4_right.bind (run row10569Orientation.signs 22 0xb062b291b9619260613063bab9a8b3a863a8b0a890a860a898a7a387a0b6ba84b184a874987481747183a873))).map Grid.toRows)
private def box10569_1_gram6_run0 : Option (Grid 12) := box10569_1_gram6_run0Rows.map Grid.ofRows
private theorem box10569_1_gram6_run0_eq : (box10569_1_gram4_right.bind (run row10569Orientation.signs 22 0xb062b291b9619260613063bab9a8b3a863a8b0a890a860a898a7a387a0b6ba84b184a874987481747183a873)) = box10569_1_gram6_run0 := by decide +kernel

private theorem box10569_1_gram6_run : box10569_1_gram4_right.bind (run row10569Orientation.signs 22 0xb062b291b9619260613063bab9a8b3a863a8b0a890a860a898a7a387a0b6ba84b184a874987481747183a873) = box10569_1_gram6_run0 :=
  box10569_1_gram6_run0_eq

def box10569_1_gram6 : Tree 12 := .close 22 0xb062b291b9619260613063bab9a8b3a863a8b0a890a860a898a7a387a0b6ba84b184a874987481747183a873
private theorem box10569_1_gram6_checked : box10569_1_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box10569_1_gram6_run (by decide +kernel)

def box10569_1_gram4 : Tree 12 := .split 20 0x81bab184903181ba93a7b096b18487a386a0a380b0a860a8a0866320b17486bab7a4ba94b984b084 7 8 (107805045922477) box10569_1_gram5 box10569_1_gram6
private theorem box10569_1_gram4_checked : box10569_1_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box10569_1_gram4_run box10569_1_gram4_left_eq box10569_1_gram4_right_eq box10569_1_gram5_checked box10569_1_gram6_checked

private theorem box10569_1_gram7_run : box10569_1_gram3_right.bind (run row10569Orientation.signs 0 0x0) = box10569_1_gram3_right :=
  run_from_zero row10569Orientation.signs 0 box10569_1_gram3_right

private def box10569_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram3_right 0 0 7 8 (107839292526430) false).map Grid.toRows)
private def box10569_1_gram7_left : Option (Grid 12) := box10569_1_gram7_leftRows.map Grid.ofRows
private theorem box10569_1_gram7_left_eq : splitChild? row10569Orientation.signs box10569_1_gram3_right 0 0 7 8 (107839292526430) false = box10569_1_gram7_left := by decide +kernel

private def box10569_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram3_right 0 0 7 8 (107839292526430) true).map Grid.toRows)
private def box10569_1_gram7_right : Option (Grid 12) := box10569_1_gram7_rightRows.map Grid.ofRows
private theorem box10569_1_gram7_right_eq : splitChild? row10569Orientation.signs box10569_1_gram3_right 0 0 7 8 (107839292526430) true = box10569_1_gram7_right := by decide +kernel

private def box10569_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram7_left.bind (run row10569Orientation.signs 21 0xa098a0b690b6b0a6b09690a4ba94b984b08490849874a0818041403143a960a898a793a7a387a8748174))).map Grid.toRows)
private def box10569_1_gram8_run0 : Option (Grid 12) := box10569_1_gram8_run0Rows.map Grid.ofRows
private theorem box10569_1_gram8_run0_eq : (box10569_1_gram7_left.bind (run row10569Orientation.signs 21 0xa098a0b690b6b0a6b09690a4ba94b984b08490849874a0818041403143a960a898a793a7a387a8748174)) = box10569_1_gram8_run0 := by decide +kernel

private theorem box10569_1_gram8_run : box10569_1_gram7_left.bind (run row10569Orientation.signs 21 0xa098a0b690b6b0a6b09690a4ba94b984b08490849874a0818041403143a960a898a793a7a387a8748174) = box10569_1_gram8_run0 :=
  box10569_1_gram8_run0_eq

def box10569_1_gram8 : Tree 12 := .close 21 0xa098a0b690b6b0a6b09690a4ba94b984b08490849874a0818041403143a960a898a793a7a387a8748174
private theorem box10569_1_gram8_checked : box10569_1_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box10569_1_gram8_run (by decide +kernel)

private def box10569_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram7_right.bind (run row10569Orientation.signs 32 0xb09660b490a4b084804190314031b480431040b893a7a3974387b09690a4b984b08480737043a04190314031431093a860a898a793a7a397439791a470a4a874a174817487a37183a041403143a9b9a893a893a7a387a874a174817487a37183a387a87498748174a873))).map Grid.toRows)
private def box10569_1_gram9_run0 : Option (Grid 12) := box10569_1_gram9_run0Rows.map Grid.ofRows
private theorem box10569_1_gram9_run0_eq : (box10569_1_gram7_right.bind (run row10569Orientation.signs 32 0xb09660b490a4b084804190314031b480431040b893a7a3974387b09690a4b984b08480737043a04190314031431093a860a898a793a7a397439791a470a4a874a174817487a37183a041403143a9b9a893a893a7a387a874a174817487a37183a387a87498748174a873)) = box10569_1_gram9_run0 := by decide +kernel

private def box10569_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram9_run0.bind (run row10569Orientation.signs 21 0xb09660b490a4b084804190314031b480431040b893a7a3974387b09690a4b984b08480737043a0419031))).map Grid.toRows)
private def box10569_1_gram9_run32 : Option (Grid 12) := box10569_1_gram9_run32Rows.map Grid.ofRows
private theorem box10569_1_gram9_run32_eq : (box10569_1_gram9_run0.bind (run row10569Orientation.signs 21 0xb09660b490a4b084804190314031b480431040b893a7a3974387b09690a4b984b08480737043a0419031)) = box10569_1_gram9_run32 := by decide +kernel

private theorem box10569_1_gram9_run : box10569_1_gram7_right.bind (run row10569Orientation.signs 53 0xb09660b490a4b084804190314031b480431040b893a7a3974387b09690a4b984b08480737043a04190314031431093a860a898a793a7a397439791a470a4a874a174817487a37183a041403143a9b9a893a893a7a387a874a174817487a37183a387a87498748174a873) = box10569_1_gram9_run32 :=
  run_from_eq row10569Orientation.signs 32 21 0xb09660b490a4b084804190314031b480431040b893a7a3974387b09690a4b984b08480737043a04190314031431093a860a898a793a7a397439791a470a4a874a174817487a37183a041403143a9b9a893a893a7a387a874a174817487a37183a387a87498748174a873 box10569_1_gram9_run0_eq (box10569_1_gram9_run32_eq)

def box10569_1_gram9 : Tree 12 := .close 53 0xb09660b490a4b084804190314031b480431040b893a7a3974387b09690a4b984b08480737043a04190314031431093a860a898a793a7a397439791a470a4a874a174817487a37183a041403143a9b9a893a893a7a387a874a174817487a37183a387a87498748174a873
private theorem box10569_1_gram9_checked : box10569_1_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box10569_1_gram9_run (by decide +kernel)

def box10569_1_gram7 : Tree 12 := .split 0 0x0 7 8 (107839292526430) box10569_1_gram8 box10569_1_gram9
private theorem box10569_1_gram7_checked : box10569_1_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_1_gram7_run box10569_1_gram7_left_eq box10569_1_gram7_right_eq box10569_1_gram8_checked box10569_1_gram9_checked

def box10569_1_gram3 : Tree 12 := .split 3 0x87a3a3878174 4 11 (-157065249771695) box10569_1_gram4 box10569_1_gram7
private theorem box10569_1_gram3_checked : box10569_1_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_1_gram3_run box10569_1_gram3_left_eq box10569_1_gram3_right_eq box10569_1_gram4_checked box10569_1_gram7_checked

def box10569_1_gram1 : Tree 12 := .split 15 0x431090a44031438043104031431040314380431040314380431040314380 7 8 (78598373560194) box10569_1_gram2 box10569_1_gram3
private theorem box10569_1_gram1_checked : box10569_1_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_1_gram1_run box10569_1_gram1_left_eq box10569_1_gram1_right_eq box10569_1_gram2_checked box10569_1_gram3_checked

private def box10569_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram0_right.bind (run row10569Orientation.signs 14 0x43104031438043104031431040314380431040314380431040314380))).map Grid.toRows)
private def box10569_1_gram10_run0 : Option (Grid 12) := box10569_1_gram10_run0Rows.map Grid.ofRows
private theorem box10569_1_gram10_run0_eq : (box10569_1_gram0_right.bind (run row10569Orientation.signs 14 0x43104031438043104031431040314380431040314380431040314380)) = box10569_1_gram10_run0 := by decide +kernel

private theorem box10569_1_gram10_run : box10569_1_gram0_right.bind (run row10569Orientation.signs 14 0x43104031438043104031431040314380431040314380431040314380) = box10569_1_gram10_run0 :=
  box10569_1_gram10_run0_eq

private def box10569_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram10_run0 0 0 7 8 (78598373560194) false).map Grid.toRows)
private def box10569_1_gram10_left : Option (Grid 12) := box10569_1_gram10_leftRows.map Grid.ofRows
private theorem box10569_1_gram10_left_eq : splitChild? row10569Orientation.signs box10569_1_gram10_run0 0 0 7 8 (78598373560194) false = box10569_1_gram10_left := by decide +kernel

private def box10569_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram10_run0 0 0 7 8 (78598373560194) true).map Grid.toRows)
private def box10569_1_gram10_right : Option (Grid 12) := box10569_1_gram10_rightRows.map Grid.ofRows
private theorem box10569_1_gram10_right_eq : splitChild? row10569Orientation.signs box10569_1_gram10_run0 0 0 7 8 (78598373560194) true = box10569_1_gram10_right := by decide +kernel

private def box10569_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram10_left.bind (run row10569Orientation.signs 6 0x874343818731718481748173))).map Grid.toRows)
private def box10569_1_gram11_run0 : Option (Grid 12) := box10569_1_gram11_run0Rows.map Grid.ofRows
private theorem box10569_1_gram11_run0_eq : (box10569_1_gram10_left.bind (run row10569Orientation.signs 6 0x874343818731718481748173)) = box10569_1_gram11_run0 := by decide +kernel

private theorem box10569_1_gram11_run : box10569_1_gram10_left.bind (run row10569Orientation.signs 6 0x874343818731718481748173) = box10569_1_gram11_run0 :=
  box10569_1_gram11_run0_eq

def box10569_1_gram11 : Tree 12 := .close 6 0x874343818731718481748173
private theorem box10569_1_gram11_checked : box10569_1_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box10569_1_gram11_run (by decide +kernel)

private def box10569_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram10_right.bind (run row10569Orientation.signs 3 0x87a3a38787a3))).map Grid.toRows)
private def box10569_1_gram12_run0 : Option (Grid 12) := box10569_1_gram12_run0Rows.map Grid.ofRows
private theorem box10569_1_gram12_run0_eq : (box10569_1_gram10_right.bind (run row10569Orientation.signs 3 0x87a3a38787a3)) = box10569_1_gram12_run0 := by decide +kernel

private theorem box10569_1_gram12_run : box10569_1_gram10_right.bind (run row10569Orientation.signs 3 0x87a3a38787a3) = box10569_1_gram12_run0 :=
  box10569_1_gram12_run0_eq

private def box10569_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram12_run0 0 0 4 11 (-62142239410325) false).map Grid.toRows)
private def box10569_1_gram12_left : Option (Grid 12) := box10569_1_gram12_leftRows.map Grid.ofRows
private theorem box10569_1_gram12_left_eq : splitChild? row10569Orientation.signs box10569_1_gram12_run0 0 0 4 11 (-62142239410325) false = box10569_1_gram12_left := by decide +kernel

private def box10569_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram12_run0 0 0 4 11 (-62142239410325) true).map Grid.toRows)
private def box10569_1_gram12_right : Option (Grid 12) := box10569_1_gram12_rightRows.map Grid.ofRows
private theorem box10569_1_gram12_right_eq : splitChild? row10569Orientation.signs box10569_1_gram12_run0 0 0 4 11 (-62142239410325) true = box10569_1_gram12_right := by decide +kernel

private theorem box10569_1_gram13_run : box10569_1_gram12_left.bind (run row10569Orientation.signs 0 0x0) = box10569_1_gram12_left :=
  run_from_zero row10569Orientation.signs 0 box10569_1_gram12_left

private def box10569_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram12_left 0 0 7 8 (107839292526430) false).map Grid.toRows)
private def box10569_1_gram13_left : Option (Grid 12) := box10569_1_gram13_leftRows.map Grid.ofRows
private theorem box10569_1_gram13_left_eq : splitChild? row10569Orientation.signs box10569_1_gram12_left 0 0 7 8 (107839292526430) false = box10569_1_gram13_left := by decide +kernel

private def box10569_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram12_left 0 0 7 8 (107839292526430) true).map Grid.toRows)
private def box10569_1_gram13_right : Option (Grid 12) := box10569_1_gram13_rightRows.map Grid.ofRows
private theorem box10569_1_gram13_right_eq : splitChild? row10569Orientation.signs box10569_1_gram12_left 0 0 7 8 (107839292526430) true = box10569_1_gram13_right := by decide +kernel

private def box10569_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram13_left.bind (run row10569Orientation.signs 4 0x3041438743818174))).map Grid.toRows)
private def box10569_1_gram14_run0 : Option (Grid 12) := box10569_1_gram14_run0Rows.map Grid.ofRows
private theorem box10569_1_gram14_run0_eq : (box10569_1_gram13_left.bind (run row10569Orientation.signs 4 0x3041438743818174)) = box10569_1_gram14_run0 := by decide +kernel

private theorem box10569_1_gram14_run : box10569_1_gram13_left.bind (run row10569Orientation.signs 4 0x3041438743818174) = box10569_1_gram14_run0 :=
  box10569_1_gram14_run0_eq

def box10569_1_gram14 : Tree 12 := .close 4 0x3041438743818174
private theorem box10569_1_gram14_checked : box10569_1_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box10569_1_gram14_run (by decide +kernel)

private def box10569_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram13_right.bind (run row10569Orientation.signs 22 0x304143a993a7a39793744310438740314310439787a3403143a993a893a7a387a87487a3a387a8749874a873))).map Grid.toRows)
private def box10569_1_gram15_run0 : Option (Grid 12) := box10569_1_gram15_run0Rows.map Grid.ofRows
private theorem box10569_1_gram15_run0_eq : (box10569_1_gram13_right.bind (run row10569Orientation.signs 22 0x304143a993a7a39793744310438740314310439787a3403143a993a893a7a387a87487a3a387a8749874a873)) = box10569_1_gram15_run0 := by decide +kernel

private theorem box10569_1_gram15_run : box10569_1_gram13_right.bind (run row10569Orientation.signs 22 0x304143a993a7a39793744310438740314310439787a3403143a993a893a7a387a87487a3a387a8749874a873) = box10569_1_gram15_run0 :=
  box10569_1_gram15_run0_eq

def box10569_1_gram15 : Tree 12 := .close 22 0x304143a993a7a39793744310438740314310439787a3403143a993a893a7a387a87487a3a387a8749874a873
private theorem box10569_1_gram15_checked : box10569_1_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box10569_1_gram15_run (by decide +kernel)

def box10569_1_gram13 : Tree 12 := .split 0 0x0 7 8 (107839292526430) box10569_1_gram14 box10569_1_gram15
private theorem box10569_1_gram13_checked : box10569_1_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box10569_1_gram13_run box10569_1_gram13_left_eq box10569_1_gram13_right_eq box10569_1_gram14_checked box10569_1_gram15_checked

private def box10569_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram12_right.bind (run row10569Orientation.signs 2 0xba8598b4))).map Grid.toRows)
private def box10569_1_gram16_run0 : Option (Grid 12) := box10569_1_gram16_run0Rows.map Grid.ofRows
private theorem box10569_1_gram16_run0_eq : (box10569_1_gram12_right.bind (run row10569Orientation.signs 2 0xba8598b4)) = box10569_1_gram16_run0 := by decide +kernel

private theorem box10569_1_gram16_run : box10569_1_gram12_right.bind (run row10569Orientation.signs 2 0xba8598b4) = box10569_1_gram16_run0 :=
  box10569_1_gram16_run0_eq

private def box10569_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram16_run0 0 0 7 8 (107839292526430) false).map Grid.toRows)
private def box10569_1_gram16_left : Option (Grid 12) := box10569_1_gram16_leftRows.map Grid.ofRows
private theorem box10569_1_gram16_left_eq : splitChild? row10569Orientation.signs box10569_1_gram16_run0 0 0 7 8 (107839292526430) false = box10569_1_gram16_left := by decide +kernel

private def box10569_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_1_gram16_run0 0 0 7 8 (107839292526430) true).map Grid.toRows)
private def box10569_1_gram16_right : Option (Grid 12) := box10569_1_gram16_rightRows.map Grid.ofRows
private theorem box10569_1_gram16_right_eq : splitChild? row10569Orientation.signs box10569_1_gram16_run0 0 0 7 8 (107839292526430) true = box10569_1_gram16_right := by decide +kernel

private def box10569_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram16_left.bind (run row10569Orientation.signs 4 0x3041438743818174))).map Grid.toRows)
private def box10569_1_gram17_run0 : Option (Grid 12) := box10569_1_gram17_run0Rows.map Grid.ofRows
private theorem box10569_1_gram17_run0_eq : (box10569_1_gram16_left.bind (run row10569Orientation.signs 4 0x3041438743818174)) = box10569_1_gram17_run0 := by decide +kernel

private theorem box10569_1_gram17_run : box10569_1_gram16_left.bind (run row10569Orientation.signs 4 0x3041438743818174) = box10569_1_gram17_run0 :=
  box10569_1_gram17_run0_eq

def box10569_1_gram17 : Tree 12 := .close 4 0x3041438743818174
private theorem box10569_1_gram17_checked : box10569_1_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box10569_1_gram17_run (by decide +kernel)

private def box10569_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_1_gram16_right.bind (run row10569Orientation.signs 19 0xa0855062a04185b965a860a8a874a17487a3718386ba85baa387ba94b984a87498748174a873))).map Grid.toRows)
private def box10569_1_gram18_run0 : Option (Grid 12) := box10569_1_gram18_run0Rows.map Grid.ofRows
private theorem box10569_1_gram18_run0_eq : (box10569_1_gram16_right.bind (run row10569Orientation.signs 19 0xa0855062a04185b965a860a8a874a17487a3718386ba85baa387ba94b984a87498748174a873)) = box10569_1_gram18_run0 := by decide +kernel

private theorem box10569_1_gram18_run : box10569_1_gram16_right.bind (run row10569Orientation.signs 19 0xa0855062a04185b965a860a8a874a17487a3718386ba85baa387ba94b984a87498748174a873) = box10569_1_gram18_run0 :=
  box10569_1_gram18_run0_eq

def box10569_1_gram18 : Tree 12 := .close 19 0xa0855062a04185b965a860a8a874a17487a3718386ba85baa387ba94b984a87498748174a873
private theorem box10569_1_gram18_checked : box10569_1_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box10569_1_gram18_run (by decide +kernel)

def box10569_1_gram16 : Tree 12 := .split 2 0xba8598b4 7 8 (107839292526430) box10569_1_gram17 box10569_1_gram18
private theorem box10569_1_gram16_checked : box10569_1_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box10569_1_gram16_run box10569_1_gram16_left_eq box10569_1_gram16_right_eq box10569_1_gram17_checked box10569_1_gram18_checked

def box10569_1_gram12 : Tree 12 := .split 3 0x87a3a38787a3 4 11 (-62142239410325) box10569_1_gram13 box10569_1_gram16
private theorem box10569_1_gram12_checked : box10569_1_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box10569_1_gram12_run box10569_1_gram12_left_eq box10569_1_gram12_right_eq box10569_1_gram13_checked box10569_1_gram16_checked

def box10569_1_gram10 : Tree 12 := .split 14 0x43104031438043104031431040314380431040314380431040314380 7 8 (78598373560194) box10569_1_gram11 box10569_1_gram12
private theorem box10569_1_gram10_checked : box10569_1_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_1_gram10_run box10569_1_gram10_left_eq box10569_1_gram10_right_eq box10569_1_gram11_checked box10569_1_gram12_checked

def box10569_1_gram0 : Tree 12 := .split 10 0xb0a62130321060a8a041213091a4a174a197a083 4 11 (-109603744591010) box10569_1_gram1 box10569_1_gram10
private theorem box10569_1_gram0_checked : box10569_1_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_1_start = true :=
  Tree.checkToFrom_split_eq box10569_1_gram0_run box10569_1_gram0_left_eq box10569_1_gram0_right_eq box10569_1_gram1_checked box10569_1_gram10_checked

def box10569_1 : CoherenceTree 12 := .box box10569_1_gram0

theorem box10569_1_checked : box10569_1.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box10569_1_gram0)
    box10569_1_start_eq box10569_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
